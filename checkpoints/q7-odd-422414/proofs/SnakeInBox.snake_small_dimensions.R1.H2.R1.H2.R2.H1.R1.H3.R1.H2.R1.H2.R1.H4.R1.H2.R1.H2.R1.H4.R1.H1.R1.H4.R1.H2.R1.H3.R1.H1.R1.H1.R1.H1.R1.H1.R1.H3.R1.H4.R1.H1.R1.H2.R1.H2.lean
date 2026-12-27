import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2457737 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119856968712216) (lf 90119) (lf 90119)) (lf 8707709976289488486540) (lf 5436432455) (lf 16443662547)) (node (node (lf 11745222791) (lf 16644423800) (lf 11745222791) (lf 11745222791)) (lf 16443220149) (lf 14832803989) (lf 139104060407996)) (node (node (lf 32437539397643) (lf 15435874405) (lf 32437539397643) (lf 32437539397643)) (lf 1548349) (lf 121510733455517) (lf 3506497)) (node (lf 1876137) (lf 1876169) (lf 58830516477995) (lf 3342701))) (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (lf 62125695639569) (lf 7583965261) (lf 112434528969722038816768052)) (node (node (lf 5570256915) (lf 12482797626) (lf 5570256915) (lf 5570256915)) (lf 35737953558581) (lf 5973401673) (lf 3358987)) (node (node (lf 14698111115) (lf 138553901154406) (lf 14698111115) (lf 14698111115)) (lf 68723570745373) (lf 106994141370980030466244642) (lf 3391821)) (node (lf 1384489) (lf 117661167575174) (lf 62129722712141) (lf 3375481))) (node (node (node (lf 92919001325703) (lf 12885426211) (lf 92919001325703) (lf 92919001325703)) (lf 132504104607913) (lf 63228026216531) (lf 1892567)) (node (node (lf 954848893111279762) (lf 126456722931776) (lf 954848893111279762) (lf 954848893111279762)) (lf 106115288703129) (lf 1117012018962530456) (lf 3260709)) (node (lf 1269911) (lf 139100905971869) (lf 57731273482279) (lf 3211609)) (node (lf 8560118009301034123400) (lf 14027399305) (lf 139104127639725) (lf 3441023))) (node (node (node (lf 11476885643) (lf 16643981347) (lf 11476885643) (lf 11476885643)) (lf 1089973376486105250) (lf 1089990970819895442) (lf 2072701)) (node (node (lf 14429642887) (lf 14362124374) (lf 14429642887) (lf 14429642887)) (lf 33539064422427) (lf 120960977551514) (lf 3359031)) (node (lf 352291) (lf 106115557171377) (lf 66527500754985) (lf 3309923)) (node (lf 8633913991695816810658) (lf 1679437) (lf 132507057660081) (lf 15369109520)))) (node (node (node (node (lf 1138823) (lf 128653061865496) (lf 1138823) (lf 1138823)) (lf 96218744414351) (lf 183623811121166) (lf 16309313715)) (node (node (lf 26939175854089) (lf 548918) (lf 26939175854089) (lf 26939175854089)) (lf 31339772796967) (lf 48934106587159) (lf 3187075)) (node (node (lf 10404368996933625331722) (lf 16107044965) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 68723839311931) (lf 139103053652125) (lf 3195205)) (node (lf 1026919682631073954) (lf 125358554317000) (lf 1630361895557480490) (lf 3457393))) (node (node (node (lf 10134610055) (lf 126454307012636) (lf 10134610055) (lf 10134610055)) (lf 106114751783085) (lf 7583965201) (lf 139104664576213)) (node (node (lf 14161191059) (lf 15369453626) (lf 14161191059) (lf 14161191059)) (lf 35737953558553) (lf 8120901717) (lf 3490065)) (node (node (lf 8043618171440365453450) (lf 138554169589866) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 106115557187757) (lf 1089999767986790562) (lf 3440975)) (node (lf 7046766631) (lf 5973286983) (lf 59930564993069) (lf 3506553))) (node (node (node (lf 1138699) (lf 14630469667) (lf 1138699) (lf 1138699)) (lf 8855301943827363070096) (lf 102157552558725185994768402) (lf 66528305946681)) (node (node (lf 47830433718291) (lf 136352327729216) (lf 47830433718291) (lf 47830433718291)) (lf 136902151184553) (lf 51133398212635) (lf 3211559)) (node (lf 1286297) (lf 9298023808193998979228) (lf 1612345848116297766) (lf 3473755)) (node (lf 10994520700901422022666) (lf 8560262142083443769480) (lf 9298226494919463764140) (lf 83572547584016))) (node (node (node (lf 15944059559947) (lf 1425462) (lf 15944059559947) (lf 15944059559947)) (lf 4094074931) (lf 7852433491) (lf 68726792364093)) (node (node (lf 48932092846103) (lf 131955757547606) (lf 48932092846103) (lf 48932092846103)) (lf 11584834534455804051482) (lf 6241869909) (lf 3211577)) (node (lf 1400995) (lf 106115490054320) (lf 62129453998121) (lf 3424615)) (node (lf 3288703019) (lf 5167996941) (lf 132506990543024) (lf 133050571571216)))) (node (node (node (node (lf 1335435) (lf 138548666662936) (lf 1335435) (lf 1335435)) (lf 96768768655502) (lf 7583965261) (lf 68727597867123)) (node (node (lf 10035389090457605734408) (lf 1876022) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 34638307680295) (lf 1540279456911474710) (lf 3285391)) (node (node (lf 12550643867) (lf 16643981413) (lf 12550643867) (lf 12550643867)) (lf 68723570860077) (lf 193520221225040) (lf 3342661)) (node (lf 56628540137479) (lf 56629748359175) (lf 129207851638955) (lf 3391859))) (node (node (node (lf 13355901063) (lf 136349911810076) (lf 13355901063) (lf 13355901063)) (lf 132503030849705) (lf 131955422757008) (lf 9298276040563618513076)) (node (node (lf 12013756563) (lf 133053390143546) (lf 12013756563) (lf 12013756563)) (lf 66524279136281) (lf 8120901657) (lf 3522841)) (node (node (lf 51131384569869) (lf 136355683172466) (lf 51131384569869) (lf 51131384569869)) (lf 139100906021045) (lf 893029) (lf 3277139)) (node (lf 11879653543) (lf 7047159881) (lf 68726792233005) (lf 3375485))) (node (node (node (lf 5033287691) (lf 15435874339) (lf 5033287691) (lf 5033287691)) (lf 32439284424723) (lf 120410819158163) (lf 1693419988130136120)) (node (node (lf 47832446984211) (lf 1876035) (lf 47832446984211) (lf 47832446984211)) (lf 1116998273120764072) (lf 1558296054712582170) (lf 3244331)) (node (lf 1581209) (lf 1432179870104240182) (lf 15638257831) (lf 3375457)) (node (lf 129204361732267) (lf 7181393995) (lf 62129722695729) (lf 11678122000))) (node (node (node (lf 918828892453707914) (lf 14362722390) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852236853) (lf 102762974726248130400632852) (lf 1711436585126035516)) (node (node (lf 10330573028832560971784) (lf 14630559834) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 103916399648923) (lf 68725718605853) (lf 3277117)) (node (lf 434217) (lf 811075) (lf 136905372803303) (lf 3309929)) (node (lf 7315267629) (lf 100344827939109294114947084) (lf 64329148555315) (lf 10200834072)))) (node (node (node (node (lf 1006706695) (lf 10469425180) (lf 1006706695) (lf 1006706695)) (lf 62126769446957) (lf 5436416017) (lf 68727329415221)) (node (node (lf 5570207763) (lf 16241279030) (lf 5570207763) (lf 5570207763)) (lf 11437233557518980268054) (lf 14564384919) (lf 3449251)) (node (node (lf 120409073885339) (lf 128658296356966) (lf 120409073885339) (lf 120409073885339)) (lf 35738221912093) (lf 193520221225040) (lf 3457353)) (node (lf 127005338443943) (lf 98531217821732469624815622) (lf 129758144315562) (lf 3277173))) (node (node (node (lf 13745036271623) (lf 442403) (lf 13745036271623) (lf 13745036271623)) (lf 106114751766673) (lf 63227757764691) (lf 2040039)) (node (node (lf 15944596496403) (lf 117660629778496) (lf 15944596496403) (lf 15944596496403)) (lf 66524816023593) (lf 119311441666201) (lf 3522845)) (node (lf 10478164998020038606860) (lf 106115557138589) (lf 1941733) (lf 3408215)) (node (lf 11879653513) (lf 15638012103) (lf 139104396091627) (lf 3506557))) (node (node (node (lf 80396297311661228071944203) (lf 16107044899) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 92487031319405306755432466) (lf 133605361344659) (lf 16712016089)) (node (node (lf 118207768879251) (lf 16241279043) (lf 118207768879251) (lf 118207768879251)) (lf 1531963) (lf 121510733373595) (lf 3211569)) (node (lf 12953297041) (lf 1441187619047702584) (lf 66528037642343) (lf 3490145)) (node (lf 129205167055019) (lf 129207314784459) (lf 1657386792527921200) (lf 9664225296))) (node (node (node (lf 1215980696489771014) (lf 15436464230) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 16443154611) (lf 14295916693) (lf 139104127525053)) (node (node (lf 7969822186296669536392) (lf 131956025983066) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366643826858) (lf 6241755165) (lf 3350935)) (node (lf 1417379) (lf 827469) (lf 9150634525732254580904) (lf 3457387)) (node (lf 15906218155) (lf 14832771277) (lf 1666395641519816754) (lf 102264782405656))))) (node (node (node (node (node (lf 286727) (lf 10201374744) (lf 286727) (lf 286727)) (lf 97318524510375) (lf 5033746447) (lf 16443662515)) (node (node (lf 783705509597364358) (lf 16912859260) (lf 783705509597364358) (lf 783705509597364358)) (lf 16443154581) (lf 16443416725) (lf 1139544861982818492)) (node (node (lf 50029725442059) (lf 15436914790) (lf 50029725442059) (lf 50029725442059)) (lf 35738222026805) (lf 139103053766861) (lf 3522881)) (node (lf 1482925) (lf 1745101) (lf 1630362445917470794) (lf 3285391))) (node (node (node (lf 4764917767) (lf 119857237147676) (lf 4764917767) (lf 4764917767)) (lf 62126769446929) (lf 5436448785) (lf 112434676543674628493180980)) (node (node (lf 5570453523) (lf 117660227125306) (lf 5570453523) (lf 5570453523)) (lf 31339772813337) (lf 8120901719) (lf 3211535)) (node (node (lf 14698373275) (lf 131957099724906) (lf 14698373275) (lf 14698373275)) (lf 95507501207548606221221916) (lf 133606435250403) (lf 3457357)) (node (lf 3288670247) (lf 126457260597382) (lf 62129722712109) (lf 3408249))) (node (node (node (lf 110512261243017) (lf 12886237248) (lf 110512261243017) (lf 110512261243017)) (lf 132503030800529) (lf 50033618214931) (lf 136355684073686)) (node (node (lf 954862087519248530) (lf 128655746220096) (lf 954862087519248530) (lf 954862087519248530)) (lf 136902151184565) (lf 1117012018962432152) (lf 3309861)) (node (lf 1269903) (lf 139100905906333) (lf 57731273252903) (lf 3359067)) (node (lf 1400875) (lf 15638143177) (lf 139104396091597) (lf 3473791))) (node (node (node (lf 13624369291) (lf 16644333688) (lf 13624369291) (lf 13624369291)) (lf 1089970077883973778) (lf 1744981) (lf 68727329366109)) (node (node (lf 963853893275631750) (lf 15369683030) (lf 963853893275631750) (lf 963853893275631750)) (lf 34638576115739) (lf 990912328639266970) (lf 3424567)) (node (lf 417827) (lf 12953559225) (lf 57731273269289) (lf 3342691)) (node (lf 8633859947400709554314) (lf 5436448843) (lf 132506789224625) (lf 126453501706256)))) (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 792729753094504590) (lf 183623408467982) (lf 16309182643)) (node (node (lf 26939175837705) (lf 14362001462) (lf 26939175837705) (lf 26939175837705)) (lf 31339772796951) (lf 48934106488855) (lf 3195139)) (node (node (lf 10404369013426299748362) (lf 16108003440) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 33539064504349) (lf 995415378645057692) (lf 3227973)) (node (lf 1368103) (lf 1630279) (lf 130307900334283) (lf 3482023))) (node (node (node (lf 11208351879) (lf 128653330300956) (lf 11208351879) (lf 11208351879)) (lf 97318524526737) (lf 132505178579089) (lf 139104664576181)) (node (node (lf 10403111059) (lf 126456320278586) (lf 10403111059) (lf 10403111059)) (lf 66524816023607) (lf 5973385241) (lf 3522833)) (node (node (lf 1286173) (lf 133057014022256) (lf 1286173) (lf 1286173)) (lf 106115557187741) (lf 1876069) (lf 3457359)) (node (lf 3825606697) (lf 7047028807) (lf 68727060930637) (lf 3539321))) (node (node (node (lf 5033271307) (lf 14631067738) (lf 5033271307) (lf 5033271307)) (lf 1466419) (lf 102158438020455122562727954) (lf 66527500640313)) (node (node (lf 30238247673863) (lf 138551351017536) (lf 30238247673863) (lf 30238247673863)) (lf 136902151184537) (lf 50033349713947) (lf 3260711)) (node (lf 1286289) (lf 4362592315) (lf 1612345848116068390) (lf 3490139)) (node (lf 10994736881380184383522) (lf 1663051) (lf 9298240007367613317292) (lf 85771570872336))) (node (node (node (lf 24740957921293) (lf 12483674170) (lf 24740957921293) (lf 24740957921293)) (lf 4094107701) (lf 6241853525) (lf 1711436585663037532)) (node (node (lf 10330573011789929414664) (lf 133055269191766) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11584834534455803985946) (lf 6241869901) (lf 3359035)) (node (lf 1466531) (lf 581699) (lf 108807456308923179341512744) (lf 3457383)) (node (lf 4094009387) (lf 6241787981) (lf 132506722107568) (lf 136349106503696)))) (node (node (node (node (lf 1335443) (lf 10469269532) (lf 1335443) (lf 1335443)) (lf 96218677297294) (lf 5436448785) (lf 66528306159701)) (node (node (lf 14026940559) (lf 15435874358) (lf 14026940559) (lf 14026940559)) (lf 34638307581975) (lf 1540279456911376406) (lf 3293443)) (node (node (lf 14698127515) (lf 16644874360) (lf 14698127515) (lf 14698127515)) (lf 68723570860061) (lf 23623073880) (lf 3211591)) (node (lf 10846928731713944436742) (lf 6912925767) (lf 129758144512202) (lf 3424627))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (lf 106114751783057) (lf 131955422724240) (lf 9150688575524852891828)) (node (node (lf 14161240211) (lf 136351925076026) (lf 14161240211) (lf 14161240211)) (lf 35737953542169) (lf 66526426767385) (lf 3162395)) (node (node (lf 10478020865789331144716) (lf 138554706460786) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 103916399599773) (lf 958565) (lf 3342675)) (node (lf 12416524455) (lf 7047028745) (lf 110016382146554406048989228) (lf 3391869))) (node (node (node (lf 2885902347) (lf 15436374118) (lf 2885902347) (lf 2885902347)) (lf 63225878470707) (lf 133605361377491) (lf 1693419987324829752)) (node (node (lf 47832446984199) (lf 15435874371) (lf 47832446984199) (lf 47832446984199)) (lf 1116998273120764056) (lf 1558295504352788506) (lf 3260715)) (node (lf 1581201) (lf 1581121) (lf 15504007335) (lf 3408225)) (node (lf 102815948431499) (lf 6107521035) (lf 62129722499121) (lf 9664118800))) (node (node (node (lf 1171471) (lf 14631157850) (lf 1171471) (lf 1171471)) (lf 7852171285) (lf 14564368595) (lf 139104664527069)) (node (node (lf 12416393367) (lf 15369715802) (lf 12416393367) (lf 12416393367)) (lf 103916399583387) (lf 8389369941) (lf 3326269)) (node (lf 434221) (lf 630857) (lf 132506789404841) (lf 3342697)) (node (lf 7315365933) (lf 14027432139) (lf 64329148424243) (lf 10939990040)))) (node (node (node (node (lf 1543626759) (lf 102265050841116) (lf 1543626759) (lf 1543626759)) (lf 62125695672337) (lf 925777) (lf 68727597867093)) (node (node (lf 1812127763) (lf 16643981366) (lf 1812127763) (lf 1812127763)) (lf 11437260579666835849238) (lf 972895731106496662) (lf 3482023)) (node (node (lf 12550627475) (lf 131956831289446) (lf 12550627475) (lf 12550627475)) (lf 68723839311917) (lf 1859683) (lf 3162443)) (node (lf 127005338427527) (lf 118210990497927) (lf 129207784521898) (lf 3309941))) (node (node (node (lf 22541666230281) (lf 1335350) (lf 22541666230281) (lf 22541666230281)) (lf 132504104607917) (lf 63228026200147) (lf 2040023)) (node (node (lf 29139004497941) (lf 119859653066816) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023577) (lf 136903762026649) (lf 3178789)) (node (lf 10478164998020038557708) (lf 139101174472885) (lf 2007269) (lf 3424599)) (node (lf 15637815465) (lf 13490512009) (lf 132507057873101) (lf 3359103))) (node (node (node (lf 10403045515) (lf 16107462768) (lf 10403045515) (lf 10403045515)) (lf 102816485367955) (lf 1089990970954121427) (lf 16712016057)) (node (node (lf 10268893319) (lf 16643981379) (lf 10268893319) (lf 10268893319)) (lf 34638710399027) (lf 120960977617098) (lf 3162419)) (node (lf 12953264273) (lf 1441187619047702576) (lf 62129454243913) (lf 3514795)) (node (lf 129204361715851) (lf 129207314768011) (lf 1657386792527724592) (lf 117657408552976))) (node (node (node (lf 9731956871) (lf 15704899690) (lf 9731956871) (lf 9731956871)) (lf 12685090997) (lf 14832836821) (lf 139104597410012)) (node (node (lf 1269787) (lf 133055537627226) (lf 1269787) (lf 1269787)) (lf 103366643826842) (lf 8389369885) (lf 3375425)) (node (lf 1482915) (lf 11953940565911115726914) (lf 9150666052578913616040) (lf 3506539)) (node (lf 12685025453) (lf 15906513101) (lf 1666395641519685682) (lf 105563317338136))))) (node (node (node (node (node (lf 548871) (lf 15369175064) (lf 548871) (lf 548871)) (lf 97318524510351) (lf 183623811153990) (lf 134706483716275)) (node (node (lf 1187857) (lf 12482723894) (lf 1187857) (lf 1187857)) (lf 9002857885867424759956) (lf 1761367) (lf 3129406)) (node (node (lf 50031738724379) (lf 15704342629) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026797) (lf 139103053766813) (lf 3547567)) (node (lf 1876141) (lf 1876173) (lf 1630362445917470762) (lf 3375473))) (node (node (node (lf 4765048839) (lf 10469810204) (lf 4765048839) (lf 4765048839)) (lf 11215908654132547092496) (lf 7583965257) (lf 112434676557187076642734132)) (node (node (lf 10403094675) (lf 119859250413626) (lf 10403094675) (lf 10403094675)) (lf 66524279136309) (lf 5973401625) (lf 3375377)) (node (node (lf 120409073868947) (lf 133056611369066) (lf 120409073868947) (lf 120409073868947)) (lf 95509714816837451367415836) (lf 1053968771944571042) (lf 3359055)) (node (lf 3825541159) (lf 1646665) (lf 68726792478797) (lf 3424633))) (node (node (node (lf 900812294115631238) (lf 14362001443) (lf 900812294115631238) (lf 900812294115631238)) (lf 132504104607889) (lf 63227757748243) (lf 2039929)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 136901614280857) (lf 1794139) (lf 3326245)) (node (lf 1237135) (lf 7084401006900703232156) (lf 56631493189671) (lf 3391835)) (node (lf 58827831877675) (lf 14564270217) (lf 139104396091565) (lf 3506559))) (node (node (node (lf 13624500363) (lf 16912449571) (lf 13624500363) (lf 13624500363)) (lf 1482805) (lf 5973385299) (lf 68727329366077)) (node (node (lf 13745439023113) (lf 126458199326806) (lf 13745439023113) (lf 13745439023113)) (lf 32439015923739) (lf 120410617757850) (lf 3506487)) (node (lf 811043) (lf 12953559217) (lf 66528037642313) (lf 3359079)) (node (lf 8633913990596238000266) (lf 6241755211) (lf 132506990739664) (lf 128652524994576)))) (node (node (node (node (lf 1335431) (lf 133051108442136) (lf 1335431) (lf 1335431)) (lf 96768768688294) (lf 1712209) (lf 1099011914909499570)) (node (node (lf 10035389073414974177288) (lf 14630469686) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 34638441930775) (lf 47834326425623) (lf 3227907)) (node (node (lf 10537361555) (lf 16241279077) (lf 10537361555) (lf 10537361555)) (lf 68723570860085) (lf 1135028616360984732) (lf 3260741)) (node (lf 30239321546759) (lf 5839069255) (lf 130307900334251) (lf 3506545))) (node (node (node (lf 13355835527) (lf 131951865233436) (lf 13355835527) (lf 13355835527)) (lf 132503030849709) (lf 132505178546321) (lf 139104933028053)) (node (node (lf 12013723795) (lf 128655343566906) (lf 12013723795) (lf 12013723795)) (lf 31339772715033) (lf 8120901705) (lf 3277079)) (node (node (lf 33537051025429) (lf 136355548954736) (lf 33537051025429) (lf 33537051025429)) (lf 139101174472891) (lf 827491) (lf 3490127)) (node (lf 7046832169) (lf 5973352521) (lf 68727060930605) (lf 3187075))) (node (node (node (lf 1812062219) (lf 1876003) (lf 1812062219) (lf 1812062219)) (lf 32439284441139) (lf 120410953392339) (lf 1693419988130267224)) (node (node (lf 47830433718279) (lf 14362001475) (lf 47830433718279) (lf 47830433718279)) (lf 136901614182553) (lf 1558296054712647754) (lf 3309863)) (node (lf 1581213) (lf 4362592311) (lf 1612345298024710182) (lf 3244381)) (node (lf 10994736873683535806474) (lf 6107537483) (lf 1974385) (lf 9663963152))) (node (node (node (lf 42333143965709) (lf 12886327360) (lf 42333143965709) (lf 42333143965709)) (lf 7852204085) (lf 7852466261) (lf 1711436585663037500)) (node (node (lf 10330573028832560988180) (lf 136353804124246) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 11584834533905444192282) (lf 8389369947) (lf 3391803)) (node (lf 1859747) (lf 614467) (lf 108807751456828358694338600) (lf 3506535)) (node (lf 7315234859) (lf 7315529805) (lf 1990771) (lf 138548129792016)))) (node (node (node (node (lf 89070240874630) (lf 10940022812) (lf 89070240874630) (lf 89070240874630)) (lf 1450033) (lf 663625) (lf 66528306159669)) (node (node (lf 7674638247921714299016) (lf 15704342582) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11437260579666835947558) (lf 1540278906820018198) (lf 3326211)) (node (node (lf 102814874558611) (lf 16912449637) (lf 102814874558611) (lf 102814874558611)) (lf 35738221977629) (lf 23623073872) (lf 3375433)) (node (lf 10847144904496058220550) (lf 5839052807) (lf 129758144512170) (lf 3506547))) (node (node (node (lf 7305658333200028598407) (lf 1425443) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607919) (lf 1728595) (lf 9298262528114529304756)) (node (node (lf 14161436819) (lf 138550948364346) (lf 14161436819) (lf 14161436819)) (lf 66524816023605) (lf 103972048106303450790821912) (lf 3244315)) (node (node (lf 10478164980977407000588) (lf 138555109113976) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 139100906021037) (lf 1876195) (lf 3391829)) (node (lf 15637749927) (lf 99135754527527676485877768) (lf 110016824868412175078228012) (lf 3416479))) (node (node (node (lf 5033385995) (lf 15704342563) (lf 5033385995) (lf 5033385995)) (lf 63225610002451) (lf 120410953375891) (lf 16712114409)) (node (node (lf 10256632912558071889926) (lf 15704342595) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1116994424494424216) (lf 121510733439179) (lf 3309867)) (node (lf 10537345169) (lf 35738222010417) (lf 1044962122311188646) (lf 3440993)) (node (lf 129205167038635) (lf 7181262859) (lf 62129454063665) (lf 102264245534736))) (node (node (node (lf 1140973579) (lf 1425509) (lf 1140973579) (lf 1140973579)) (lf 12416622771) (lf 14832804051) (lf 139104664527037)) (node (node (lf 10268876937) (lf 126458467762266) (lf 10268876937) (lf 10268876937)) (lf 102816351084699) (lf 6241820701) (lf 3162431)) (node (lf 10773348927599370633250) (lf 696393) (lf 136905372803273) (lf 3359083)) (node (lf 11879686315) (lf 14832738507) (lf 63228563054643) (lf 11678187544)))) (node (node (node (node (lf 2617368583) (lf 105563585773596) (lf 2617368583) (lf 2617368583)) (lf 35737416572945) (lf 663569) (lf 68727597867061)) (node (node (lf 3422740499) (lf 16912449590) (lf 3422740499) (lf 3422740499)) (lf 11437260579116744491030) (lf 1777753) (lf 3547567)) (node (node (lf 14698111123) (lf 133056342933606) (lf 14698111123) (lf 14698111123)) (lf 68723839311901) (lf 63229100089443) (lf 3244363)) (node (lf 1035923583082487970) (lf 127007083520135) (lf 1941613) (lf 3342709))) (node (node (node (lf 40133852274697) (lf 12482723875) (lf 40133852274697) (lf 40133852274697)) (lf 132503030833297) (lf 50033483997203) (lf 1990887)) (node (node (lf 46731190542357) (lf 12885729344) (lf 46731190542357) (lf 46731190542357)) (lf 66524279021593) (lf 136903761928345) (lf 3195173)) (node (lf 14832345243) (lf 139101174472877) (lf 1892455) (lf 3490135)) (node (lf 15637881001) (lf 14564335817) (lf 132507057873069) (lf 3383707))) (node (node (node (lf 11476787339) (lf 16241279011) (lf 11476787339) (lf 11476787339)) (lf 133603213615283) (lf 981902380739747986) (lf 16711884985)) (node (node (lf 118207768879239) (lf 16912449603) (lf 118207768879239) (lf 118207768879239)) (lf 34638710399003) (lf 990912328639266970) (lf 3277107)) (node (lf 105563586494608) (lf 1441187619047669808) (lf 62129454243881) (lf 3539297)) (node (lf 129205167022219) (lf 119860459298954) (lf 1657386792259289136) (lf 119856431841296))) (node (node (node (lf 11745239183) (lf 16107552880) (lf 11745239183) (lf 11745239183)) (lf 16443187381) (lf 16443449557) (lf 139104597409980)) (node (node (lf 32437539397651) (lf 136354072559706) (lf 32437539397651) (lf 32437539397651)) (lf 103366643761306) (lf 105181121517887267174711324) (lf 3408193)) (node (lf 1417385) (lf 1679561) (lf 1925227) (lf 3244397)) (node (lf 15906250925) (lf 15906611405) (lf 1666395090623021106) (lf 10201096216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126454038577176) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524477583) (lf 183623811153934) (lf 134706483585203)) (node (node (lf 9346855575561) (lf 12885426230) (lf 9346855575561) (lf 9346855575561)) (lf 34638441930803) (lf 48934106587207) (lf 3162371)) (node (node (lf 10404224881745549475850) (lf 15705350250) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 35738222026781) (lf 139103053717661) (lf 3178821)) (node (lf 1876149) (lf 1876181) (lf 1630362445917274154) (lf 3441009))) (node (node (node (lf 11208302727) (lf 15369207836) (lf 11208302727) (lf 11208302727)) (lf 11216124826914660876304) (lf 5436416017) (lf 139104933028083)) (node (node (lf 12013707411) (lf 12483076154) (lf 12013707411) (lf 12013707411)) (lf 35737953558569) (lf 66526426882073) (lf 3457297)) (node (node (lf 120409073868939) (lf 136355146301546) (lf 120409073868939) (lf 120409073868939)) (lf 106115557187765) (lf 1089997568963535010) (lf 3408207)) (node (lf 2751782921) (lf 5436416071) (lf 68726792478765) (lf 3449251))) (node (node (node (lf 900812294652559497) (lf 14362632278) (lf 900812294652559497) (lf 900812294652559497)) (lf 8855234388183685070992) (lf 63228026183699) (lf 66528306077785)) (node (node (lf 30238247673875) (lf 133053792796736) (lf 30238247673875) (lf 30238247673875)) (lf 106115288604825) (lf 51133398278219) (lf 3162407)) (node (lf 10335993998) (lf 9298010295745849426076) (lf 1612345848116297798) (lf 3440987)) (node (lf 58827831861259) (lf 15638012041) (lf 8855504637150434525356) (lf 3539327))) (node (node (node (lf 7453250302387237781643) (lf 16912769148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3825639475) (lf 6241820755) (lf 68727329235005)) (node (node (lf 48929945346057) (lf 128657222615126) (lf 48929945346057) (lf 48929945346057)) (lf 11584834534455804051498) (lf 1810525) (lf 3522871)) (node (lf 1368227) (lf 12953526449) (lf 66528037642281) (lf 3408231)) (node (lf 1417261) (lf 7315497035) (lf 132506990739632) (lf 131951059927056)))) (node (node (node (node (lf 1204363) (lf 136349643374616) (lf 1204363) (lf 1204363)) (lf 96768768688270) (lf 663629) (lf 2007157)) (node (node (lf 10035389090457605750792) (lf 827446) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 31339772698647) (lf 1540279456911474758) (lf 3260675)) (node (node (lf 10537361547) (lf 16242221170) (lf 10537361547) (lf 10537361547)) (lf 33539064438813) (lf 6241853521) (lf 3293509)) (node (lf 56628540153895) (lf 6912811079) (lf 130307900137643) (lf 3359091))) (node (node (node (lf 11208417415) (lf 133051376877596) (lf 11208417415) (lf 11208417415)) (lf 106114751783081) (lf 114912656949392) (lf 139104933028021)) (node (node (lf 14161207443) (lf 131953878499386) (lf 14161207443) (lf 14161207443)) (lf 66524279136297) (lf 5973286937) (lf 3326231)) (node (node (lf 51131384569883) (lf 138554572243056) (lf 51131384569883) (lf 51131384569883)) (lf 103916399665309) (lf 860261) (lf 3162451)) (node (lf 7046897705) (lf 7047094345) (lf 62129722466349) (lf 3219847))) (node (node (node (lf 2885804043) (lf 1876131) (lf 2885804043) (lf 2885804043)) (lf 63225610018867) (lf 133605361361107) (lf 1693419988130267192)) (node (node (lf 47832447000599) (lf 14630469699) (lf 47832447000599) (lf 47832447000599)) (lf 864792845361676440) (lf 1558296054712647706) (lf 3162411)) (node (lf 1253521) (lf 4228341815) (lf 128108608643239) (lf 3318163)) (node (lf 102816082665643) (lf 7181279307) (lf 62129722695761) (lf 10939924496))) (node (node (node (lf 918820095555379338) (lf 1425475) (lf 918820095555379338) (lf 918820095555379338)) (lf 4094074901) (lf 7852499029) (lf 1711436585662906428)) (node (node (lf 10330573028832560988168) (lf 138552827412566) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 103916399648939) (lf 6241869853) (lf 3522875)) (node (lf 335907) (lf 680003) (lf 108807751488355205353373736) (lf 3211625)) (node (lf 4094042157) (lf 7315628109) (lf 64329148555347) (lf 85772107743256)))) (node (node (node (node (lf 1105927) (lf 11678220316) (lf 1105927) (lf 1105927)) (lf 35737416605713) (lf 7583965257) (lf 68727329415253)) (node (node (lf 1204243) (lf 16107044918) (lf 1204243) (lf 1204243)) (lf 11437260579666835947542) (lf 14564384967) (lf 3350935)) (node (node (lf 102814874558603) (lf 16913309820) (lf 102814874558603) (lf 102814874558603)) (lf 68723839311925) (lf 23623041104) (lf 3424585)) (node (lf 96218610196615) (lf 6912794631) (lf 1062978719843958954) (lf 3178869))) (node (node (node (lf 1122313) (lf 1425571) (lf 1122313) (lf 1122313)) (lf 132503030849681) (lf 50033618231379) (lf 2040051)) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524279119897) (lf 119311441764505) (lf 3277083)) (node (lf 10478164998020038606868) (lf 139100906021021) (lf 1908965) (lf 3359063)) (node (lf 12416589993) (lf 14027399367) (lf 110016824881924623227781164) (lf 3441021))) (node (node (node (lf 5033517067) (lf 15704809578) (lf 5033517067) (lf 5033517067)) (lf 92484965266054652776169490) (lf 133605092909203) (lf 16712114361)) (node (node (lf 10268893331) (lf 16107044931) (lf 10268893331) (lf 10268893331)) (lf 1116998273120665752) (lf 121510733439131) (lf 3326251)) (node (lf 12953297049) (lf 11806208975238779568176) (lf 1908841) (lf 3473761)) (node (lf 102816082649227) (lf 99740291233316286277107722) (lf 1657386792527921232) (lf 105562780467216))) (node (node (node (lf 1140973575) (lf 1876142) (lf 1140973575) (lf 1140973575)) (lf 12685058227) (lf 16443416787) (lf 139104664395965)) (node (node (lf 12416393365) (lf 128657491050586) (lf 12416393365) (lf 12416393365)) (lf 846779546229620890) (lf 8389369933) (lf 3277119)) (node (lf 1384611) (lf 696397) (lf 136905372803241) (lf 3391851)) (node (lf 12684992683) (lf 15906480331) (lf 1666395641519816786) (lf 10200989720)))) (node (node (node (node (lf 4764852231) (lf 10469531676) (lf 4764852231) (lf 4764852231)) (lf 62126769446953) (lf 7583965201) (lf 68727329169461)) (node (node (lf 5570224147) (lf 105565599039546) (lf 5570224147) (lf 5570224147)) (lf 1515577) (lf 5973401685) (lf 3383707)) (node (node (lf 12550627467) (lf 136354877866086) (lf 12550627467) (lf 12550627467)) (lf 68723570810909) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 1035920284480454790) (lf 126458200129735) (lf 68727060930667) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 12483584058) (lf 110510650499207) (lf 110510650499207)) (lf 106114751733905) (lf 63227623530515) (lf 1990871)) (node (node (lf 99516071190675) (lf 15369502784) (lf 99516071190675) (lf 99516071190675)) (lf 94300641436780481642561560) (lf 1117012018962530504) (lf 3227941)) (node (lf 14832607389) (lf 139101174472861) (lf 57731273482311) (lf 3539287)) (node (lf 15637749897) (lf 15638077641) (lf 139104127639757) (lf 3408255))) (node (node (node (lf 13624270987) (lf 16241680498) (lf 13624270987) (lf 13624270987)) (lf 133603213598867) (lf 1089988771796639890) (lf 1121530463204868280)) (node (node (lf 14429642899) (lf 119861129461846) (lf 14429642899) (lf 14429642899)) (lf 33539064487979) (lf 120960977617050) (lf 3309875)) (node (lf 319523) (lf 1441187618913452080) (lf 66527500755017) (lf 3162467)) (node (lf 6862972516324592599178) (lf 128656552321162) (lf 132507057856689) (lf 9664503824))) (node (node (node (lf 11745222795) (lf 16241770610) (lf 11745222795) (lf 11745222795)) (lf 12685058197) (lf 16443482325) (lf 139104597278908)) (node (node (lf 50029725442067) (lf 138553095848026) (lf 50029725442067) (lf 50029725442067)) (lf 102816283967642) (lf 139103053766869) (lf 3440961)) (node (lf 1482921) (lf 1745097) (lf 59930564976683) (lf 3309933)) (node (lf 15906349229) (lf 14832738445) (lf 16443662563) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b249bc5310b69 0x101249cc7d10446 0xef41c4493b8836 0x24fe3de8764927b) (w 0x1bea4a0c4b1100d 0x12c440549438f7a 0x1a743814945925a 0x25064a0891e8e07)) (q (w 0x1bfc4a3c7a70f49 0x12e625c83888dff 0x1d524a4c34d10d1 0x25363d2894b8f4e) (w 0x2546328894f8a2e 0x1a124a9c5590c99 0x1eea4aac69f0f76 0x1a143a889578f7a))) (q (q (w 0x1baa4adc51712b3 0x10a43f146eb8f7a 0x1d3c361495d9236 0x257e1bd81750e1e) (w 0x15344b0c69b0ed5 0x255e4ab87a092c7 0x259e4a989658d0a 0x24f24b4c7a10c9d)) (q (w 0x1ef43c2496b87e6 0x1df24b7c7bb12db 0xdec2da870b0f3e 0x1aa63ad86a88b6b) (w 0x20b23bec1d90425 0x1a124b8c8f909de 0x1a743e349738f8a 0xc1c41649758d0a)))) (q (q (q (w 0x25e6214851692ef 0x25ee1a5834d1109 0x1ffc27781491041 0x145425184b111be) (w 0x192c2ee497d8a2e 0x1e141ae851712ff 0x524c0c6fb0ea2 0x1b6a4c1c16b04be)) (q (w 0xaac14a46db8f5a 0x261e1848356930b 0x26262f583fb0bcd 0x1d962eb896d0ec9) (w 0x16624c5c3b70745 0x19f24c6c20f00be 0x17924c7c1f703f2 0x15c42f349918b72))) (q (q (w 0x26562dc85929327 0x265e465832b1169 0x227a4ccc2c10311 0x265e4cb833f066e) (w 0x266e3d987b50ea5 0x524cec8470029 0x21a441d899f80fe 0x219c4cf88829343)) (q (w 0x268e34f87b0933f 0x1d624d2c34b06b5 0x26a638089a78eb6 0x1e2c39549ab8a2a) (w 0x1cb63ad872c935b 0x1bf24d7c6990dc5 0xd6c4d8c7b30f6a 0x1d0e3de87429367))))) (q (q (q (q (w 0x1ed437649b58ea2 0x212e42580148ddb 0x524dbc9ab06b5 0x210c00a49b990ce) (w 0x20fe41f80149377 0x1b9a4dec7c10d09 0xb1c4cc497592ea 0x12de25b84b89333)) (q (w 0x5225cc84f0029 0x1b82427c11d0242 0x1bfc32846e18f7a 0x14e429d867a937f) (w 0x270e3d3873a9383 0x1e844e2c7bd0e6d 0x18cc1fd867a938f 0x20ec00a49c98712))) (q (q (w 0x272e3c587c29077 0x23b24e6c9c30e51 0x273e45c888b0556 0x226a4e8c5030711) (w 0x1d424e9c88b0946 0x1ed43d949d5938a 0x1ba43d786bc93af 0x8bc0c446e982ea)) (q (w 0x238c4238871064e 0x26624ecc1fb1146 0xca4196891710ce 0x96434886dc93b7) (w 0x211c0c442598d82 0x1c1c1bd469191c6 0x5a40b582f88dbb 0x14e429d867c908f)))) (q (q (q (w 0x211e423899913bb 0x219e48b88670311 0x266616082c7108e 0x1a5e0ba86970d89) (w 0x51a362c32d05f5 0x46c42549df8246 0x8324f0c123023e 0x1fc0a349e383b2)) (q (w 0x524f3c11f13cb 0x16624f4c11f0236 0x8d41b449eb83b2 0x27be4cd851893db) (w 0x1c924d1c9a30e49 0x27ce3a889f18f7a 0x1ed43a249f58812 0x23d24fbc7390e8b))) (q (q (w 0x20ca4fcc91d0882 0x1eea4fdc309060e 0x250e342835b1286 0xc1c41449fd863a) (w 0xc1c45849ff9156 0x11044634a01905e 0xc744414a039176 0x20dc00a4a05902e)) (q (w 0x262e4c585ea940f 0x17a42f383bf0af1 0x1f163ad87c49413 0xf0e1de83c30bd5) (w 0x220234dc69b0f11 0x16623c4c8710946 0x1942505c1f703fe 0x1ef43ba4a0d8c22)))))) (q (q (q (q (q (w 0xb5c0bf82d2941f 0x5f40c182d485a7 0x1e4e3d3879285af 0x179a508c7bd0f1d) (w 0xfec2e44a138b3a 0x6040de85eb0bce 0x285e0a48348942b 0xb4250cc27b0691)) (q (w 0xf7a50dc17d0306 0x287626f84e507ea 0xd620cec1b30339 0x14624d8c66f1362) (w 0x54416a4a1f929a 0x288e3d086529443 0x1e9433786990f6d 0x38406f80148f6f))) (q (q (w 0x1fa431f87da944b 0x172629c85c8944f 0x28a6320863f1239 0x28a4472863d11d5) (w 0x9d413d82fa9457 0x28be4eb87a2945b 0x1aec518c7ad0d0d 0x1942519c175000e)) (q (w 0x12c43284a358c26 0x1e463da8790946f 0x1e3e34f878f0bf1 0x23b251cc1510ffd) (w 0x239251dc91f0c82 0x28ee51d86390c76 0x28f649382ab1185 0x18dc51fc63b11d5)))) (q (q (q (w 0x24c431f88ec9483 0x18fc44c4a439482 0x1a1c0034a459116 0x3c07146878d12) (w 0x1dd42c246898012 0x1a240a3469f8d3e 0x8440fa81e48eeb 0x11d42864a478426)) (q (w 0x59c0b482129493 0x203a523ca471497 0xda2526c2a90556 0x5f40bf8241068e) (w 0x21a4155886c949f 0x294e09184de94a3 0x19ba34ec69d0ddd 0xac451b46ef8c22))) (q (q (w 0x287e2588a1f14ab 0x149a52bc0c5028d 0x19aa52cc16d0a6a 0x18c2cd4a5b89f6) (w 0xefc2174a5d80c2 0x166a52fc5e70bd2 0xd72530c05d00be 0x25343294a638556)) (q (w 0x299e2dc859494cb 0x19ea4b6c96d0e49 0x7641074a698c1e 0x183c180867e94d7) (w 0xf140dc804694db 0x19ea1e2c497006a 0x18ec44544978b72 0x17f2538c89b14df))))) (q (q (q (q (w 0x18dc2934a7384a6 0x13fc4e84a758c72 0x29de42784e493a3 0x263a53cc45509c9) (w 0x18ca53dc1830c66 0x36424d447d88fa 0x167453444b7896e 0x29ec0f14a698bee)) (q (w 0x29f6307867e94f7 0x1de253fc12509bd 0x7f410747798f16 0x7ec1074a8183f2) (w 0x2a043408a8383ee 0x2a160d8820e9503 0x84c0d8802f033d 0x1841094a87841e))) (q (q (w 0x292c41b4a89948e 0x94c1744a8b802a 0x1dde3da8776951b 0x28e64e782b11471) (w 0x2a3e27f844f09b5 0x290a548c47708bd 0x1a02549ca3b0a3a 0x2a5e1808a958b3a)) (q (w 0xa5254cc69d05cd 0x179234cc6990dc6 0x11fc34046e38b3a 0x1cbe3d6872e9537) (w 0x155c2a34a9d8e0e 0x1c6e3d6871a953f 0x176a550c32d0cfd 0x167c3384aa3842a)))) (q (q (q (w 0x2a9e4e28784954b 0x232a554c2b11191 0x176a555c59d0d02 0x1e9c3b44aad8b3e) (w 0x2ac6189881c955f 0x51a559c51d0a99 0x6ec2bc4ab5823a 0x21b255bc5e50bd2)) (q (w 0x18e44644a47948e 0x2aee040886c9573 0x291e0908123148d 0x194255ec2fb113d) (w 0x14744614abf894e 0x210c5124ac19182 0x289653485829087 0x161a534c1db0425))) (q (q (w 0x1fcc00a4ac38ef2 0x1c51887068fe7 0xf401c8a3186f6 0x3b407780bd0172) (w 0x9341288a32958b 0x5de0bb801484a3 0x2b1e46f81051041 0x1e32292c5350a49)) (q (w 0x19fc4414ac98eb6 0x96612c81749597 0x2b3627283f509bd 0x255e34289570ca1) (w 0x25642894acf8c22 0x2b4e3a287be95a3 0x13b456ac685099a 0xec15e80ee95af))))))) (q (q (q (q (q (q (w 0x18fc320852695b3 0xf341e98a308a4f 0x2b760ff867a95b7 0x137c26d806307bd) (w 0x2b7e18e835880c7 0xbea4dfc9bf06b1 0x9042f34ae18246 0x2b964f9851095c7)) (q (w 0x160a573c41b080e 0x15c42f54ae98b3e 0x124c4ea851695d7 0x110c21b8a3095db) (w 0x2bc62ab85ea95df 0xaec1ae8653042a 0xe241fd859695e7 0xbe22cbc3bd12d6))) (q (q (w 0x194a4b5c2790502 0x15644a7c4b1129e 0x2a16542821295eb 0x133c57bc9b50a25) (w 0x2bee2df859295f3 0xa5a564cac90eb1 0x27cc2024afd92ea 0x1a12580c51715ff)) (q (w 0x16e44414b038f86 0x2c1e06787f4960b 0x144a582cb0510f9 0x175a4a5c73b1296) (w 0x105428b4b098836 0x2c3625885129617 0x2c3e28b841b10f9 0x1ef444187510b72)))) (q (q (q (w 0x1a1456887bb09da 0x1d8429085469623 0x1a143e2873c9627 0x2c563df86848f8b) (w 0x205a58bc4fb15a1 0x13b42778883066e 0x2b42565c4ed1596 0x139c5654b1989da)) (q (w 0x1ecc3da87be9597 0x19ac58ec6851637 0x1c46388837a963f 0x1ecc3da87530a25) (w 0x2c8e276866b1643 0x2c9630786291106 0x145c276841b1609 0xa4c2494b058a26))) (q (q (w 0x1db439b82938a9a 0x1d643a8875b0f7a 0x2ca628d859a964f 0x151c34289cb0ed5) (w 0x2ca23b5c87d0ab2 0x103428a49cb83f2 0x1d963b285469653 0x2c42595c14d10d9)) (q (w 0x106c3b24b2d9292 0x1d6c39e47658ab2 0x1a1458d86708e7b 0x21ac0ee89829637) (w 0x18342cd8b11069e 0x27a417f4b2f90d2 0x1634588834f10d6 0x2c944348b2f0c12))))) (q (q (q (q (w 0x27a62ce88370f12 0xbb4592c69d0f8d 0x18dc4f442ed8d0a 0x20dc53b88730c7e) (w 0x183c2ce8b2293d3 0x1e2443986291106 0x2b7a53bc6370c7e 0x294440b875d0e06)) (q (w 0x5440a4851310da 0x2cbe196886a9647 0x260c435834f1631 0x2cce0a8886c9663) (w 0x2c440a3894901c6 0x2cc40078a5d00be 0x21cc31f88690b16 0x2cc62c58a770c1a))) (q (q (w 0xf2c1c9841b1601 0x16e443e863f10e2 0x27a443c8b311106 0x1b9e38286e69663) (w 0x2cd606782b115f9 0x2cc259bcaf310d9 0x2cc631b863f0f12 0x2c6a427c837109d)) (q (w 0x260c435834f0626 0x140423f88170c1a 0x213c26f4b3989ce 0x2c43064b399672) (w 0x220c27f862909be 0x2cc41ed80151672 0x20dc4f4858b10d2 0xe4c3b249e98b3a)))) (q (q (q (w 0xc4c174476590fa 0x1ec452d88169663 0x1a143dd87bd0226 0x1674091886b069e) (w 0x11fc53b84df1106 0x29de434860f0c52 0x2ce62eb8ac90a21 0x77c5658b3b8836)) (q (w 0x156428d859b03f2 0x167441b887d0eca 0x21b2565c00910f2 0x2cfe0a88b3d9292) (w 0x10bc2f54b239646 0x9041b48153037a 0xbbc0c48b2d10da 0x18242cd81df04ba))) (q (q (w 0x1e240048877106e 0x21cc2de863f0c6e 0x2c445938b04965b 0xe4c596860d0a36) (w 0x1e24565886910f2 0x21c431b888114ee 0x21cc1c189e90c7e 0x2c460a688169597)) (q (w 0x241c183dd1595 0x1d9c1494acb93d2 0x272c2e542938e72 0x21e42ce88770eca) (w 0x166c17a81de8e73 0xbe443547658c12 0x19c24e5c3010626 0x2c9e3ac875b0f72)))))) (q (q (q (q (q (w 0x1ed43df82930d09 0x272c1c986710f66 0x1d94306851b0b1a 0x205c3c487390b7a) (w 0x2a3c27385011106 0x167441b84e509b6 0x21a400488790706 0x18dc440863f10e2)) (q (w 0xa4e56589e914ee 0x106c49d896d0bad 0x22042ce887d0ab2 0x18fc43883930c6e) (w 0x33c4a584928a03 0x137c2738b230fea 0x1f4239cc8690246 0x10143b2c41d029e))) (q (q (w 0x1fd43e1878b0e56 0x21ac1a78b350d0a 0x21c443487890e72 0x9041b447399102) (w 0x1ce639c88828f67 0x92c1c985010b72 0xa4c1e5858b0c1a 0x18dc4388a771596)) (q (w 0xa4e31e88790c7e 0x156427687891675 0x18dc26d888110e6 0xfdc2ce88790c7e) (w 0x220c2dd887d07fa 0x21dc14983890b7e 0x26d428a42938c7a 0x175c553848e8a03)))) (q (q (q (w 0x2c122dfc41b0726 0x123c39b87bd0ea2 0x48c43547bf8726 0x25be4b7868492db) (w 0xdec3af87ad0e0d 0x272e2ac85468e0f 0x27a63aa89c30921 0x16fa385c70b06f5)) (q (w 0x1564438859d0f12 0x10d443c888110fa 0x18dc31f863d0526 0x21e43c487be8b7f) (w 0xe24227887310e2 0x18fc31b85bf0b76 0x21dc14984350c7a 0x113e1a7896c8527))) (q (q (w 0x2c4a2dfca0510d9 0x2bbc349855b0e9e 0xf4c221801b000e 0x24ec204848f0926) (w 0x1ef43b687250e6e 0x14443ac87510eb6 0x14423dfc41b0726 0x29de249896d93aa)) (q (w 0x16d2387c70f06f5 0x25343264a8f83e2 0x15340d4856e954f 0x27cc28a4acb8a8e) (w 0x10dc56d4b05880e 0x123c2af80210886 0x1cdc2a3854d080a 0x1d6c3de876d0e4a))))) (q (q (q (q (w 0x144453b87590ea2 0x2a741bd44438726 0x145a3acc44b0e6f 0xd6c436476d93ea) (w 0x1d2e3ad874a93eb 0x1a123adc12709c9 0x2b9449d4a9d964a 0x1dae3b588789627)) (q (w 0x19ea591c34f10d5 0x1941ee4b2589fe 0xba2596c5950b26 0x1bfc1ac4a9d953a) (w 0x157c20787589677 0x123c2a38405013e 0x1cec3b4872b0926 0x1f043e187a70f16))) (q (q (w 0x19ec441472b8726 0x1d6627384ed0e77 0x21d441a886f0886 0x1f064ac85148ed3) (w 0x1f0e3428ad3099d 0x106c569c51b0ed1 0x77a5a0c4c5165a 0x1834032898f05de)) (q (w 0x2d0e33e85950b26 0x21e41498b4110f9 0x1e241c1888110e2 0x2cb25a0c63f0c6e) (w 0xbea569c4c515a6 0x1fd25a2c1110656 0x10345694b4782a2 0x2adc43c88710706)))) (q (q (q (w 0x18fc3c48b4110ee 0x2b4e14986371102 0x139c1c9841b1625 0x2c4e27284df0796) (w 0xe4c31b876b1101 0x2d0643c863f10e2 0x2d0c1e5824b0e71 0x2d0428d85930c1a)) (q (w 0x2c4c22788370726 0x21c431b878910fa 0xa4c43488790c7e 0x2bfa39ccad310e6) (w 0xf2c27385110726 0x20de22784e509be 0x1d4426d84e70a21 0x1eec39587bd0796))) (q (q (w 0x21d4437851b0d0a 0x20dc23188810bda 0x21c431b878910e6 0x2c02231c8690c7e) (w 0x1e2423185930796 0x18fc43883930c6e 0x1ce455b840d10f2 0x18dc149887715a6)) (q (w 0x21bc3ac87be88c7 0x21c42be8875106a 0x1cae43c887d07c2 0x113c28d83930ed5) (w 0x21cc1ec8acd0b26 0x1cae43888790e56 0x136c28d876910e5 0x10341f983f90b26)))))))) (q (q (q (q (q (q (q (w 0xe243c4872b156e 0xa4c2f6887708c6 0x18fc438886910f2 0x1012231c6371102) (w 0xe4c49d472b8726 0x1e943d387290e73 0x1d661e5860f12a6 0x1d4440b84fb0a21)) (q (w 0x101439287bd0226 0xf2c1ee839309be 0xe24314847f1106 0x21f455b840d07e6) (w 0x164c03287890eb2 0x21dc23185ff0b2a 0x220443888790526 0x18f4149c63f0c6e))) (q (q (w 0x1c962b885e488c7 0x26fa227c44f10d1 0x5b429247598576 0x18ce29d86328a4b) (w 0x14a231ac53b0c69 0x5ac131452982da 0x77e0b481de84c7 0x7920f0c16903c1)) (q (w 0x5a40f141e582d2 0x67e0b3819e83c7 0x982318c53b0c61 0x14e42e3426182d6) (w 0x15ee29b857a8b8f 0x15e22e5c5390b95 0x59c0ce45798a6e 0x11f629d847c833b)))) (q (q (q (w 0x149a3b4c16d14e9 0x5840e6452782da 0x72e0b081ca839b 0x188a2b5c52f0ad5) (w 0xdac1cc46238a66 0xf5e1b683d68733 0x15ba2b6c52f0ad9 0x14cc312456f8a5e)) (q (w 0x188629986208c4b 0x64a12bc16304ad 0x14c42db419382be 0x16ce29885b28b6f) (w 0x1122225c36f0895 0x5840e4444986de 0x6560af81948393 0x148228fc1650a3d))) (q (q (w 0x1fc534452182ca 0x1e961a589868ed7 0x26623ddc34d1309 0x28e447647bf93b6) (w 0x26165258a86906f 0x2b6a1e2c4990789 0xdbc577449986da 0x26660b48a7a930f)) (q (w 0x110a4dfc9c11391 0x1a4c00344438946 0x1a5634a80068d27 0x1a345c68b000d) (w 0x1a3c003468d8d1a 0x1663508058800f 0x5d2347c6bb02e9 0x1afc0ba46a18d7a))))) (q (q (q (q (w 0x1af636081748d77 0xd420bac6c302e9 0x1bd41a846bf8dee 0x1b06384837a86a3) (w 0xed21bdc70d06f5 0x1c5c1da46c38e32 0xed638a83b48deb 0xfc237bc72307e1)) (q (w 0x1cd423843f18e42 0x1a163e3868488e3 0x11c21f8c7b507e1 0x1e9c37a44718f6a) (w 0x1a9e3c586a68deb 0x1bda361c78b0d85 0x1ef402c46f78f16 0x1aae38286aa80b3))) (q (q (w 0x1ae2358c7050d61 0x1eb43af46b98e0a 0x1ace3d686b28e0b 0x1b3a363c7ad0d8d) (w 0x1eb41a846cf8f5a 0x1a2e3d7868a86a3 0x1b02350c7af0d41 0x1e7c34646c18f5e)) (q (w 0x1aee3cf86ba8d1b 0x1b2a384c79f0e15 0x1e0c36946cb8f06 0x1e3c180068da7) (w 0xdea35ec7830d79 0x1d3c349437b8f06 0x1c2e3a7870e8d27 0x1b5a357c6f90d5d)))) (q (q (q (w 0x1be437946d78df2 0x1a5637c86948de7 0x520b3c1670029 0x5b400a417b82f6) (w 0x5a60b4801482db 0x520b5c16b0029 0x214c00a417982f2 0x1c3642f80148df3)) (q (w 0x52387c85b0029 0x218c00a4715902a 0x1c6642b80148e2f 0x62200ac7cf0029) (w 0x440c4400d801a 0x4e00981888023 0x14820c4c3710a3d 0x14b40c4451f86e2))) (q (q (w 0x147e296851e8313 0x211a290c5350a51 0xf443954529865a 0x1c8e3a287268e43) (w 0x2cc2395c34f10d1 0x340b54735820a 0xc1c1ac474f8022 0x1e0e3a28b148ebf)) (q (w 0x17a23c5c3d115a9 0xeb44af479f87fa 0x157c2b0895e8f4f 0x1ebe03081e28f5b) (w 0xbfc17d81f703c5 0x1bea3dac00f0166 0x25bc2ed47bd92aa 0x19444e384908f8f)))))) (q (q (q (q (q (w 0x19fc0ff85c68f9f 0x211e08882fa902b 0x175a429c31b0d2d 0x1a543b1485792de) (w 0x217e02e81e290b7 0x2692431c7bd06b9 0x1bfc32949c98df6 0x179410a855706ba)) (q (w 0x3450349db8bd2 0x4a251cc0110026 0x7144af41298016 0x29a619686809497) (w 0x10223e3c59f0f8d 0x126253ac077072e 0x1c8c2664a7b888e 0x1f3e06787ce950f))) (q (q (w 0xbf417c811b04c5 0xb0c1648a3895a7 0x1ef41ac4ad590ee 0x2b6e2ce85e88f7b) (w 0x27f44eb82150ce2 0x1cac4354aef962a 0x1cd42f984ce8e57 0x167455147358cde)) (q (w 0x2bfe23b867e9547 0x13c418e89b30cdd 0x7e42e549b38c22 0x2cc606784909627) (w 0x1f3a5a0c02b02cd 0x1edc32847cf8562 0x2d0e06788688f6f 0x2cb23b8c70b0ee1)))) (q (q (q (w 0x190443c4b498b72 0x16cc385877e9697 0x1a843b7856a969b 0x216e42d8188969f) (w 0x281a5a8c12309c1 0x220a25bc4b701ba 0x16ac4af4b538c22 0x275c3364b558b5a)) (q (w 0x2d662cf85d696af 0x18b440ac8150cf5 0x2d76316867a96b7 0x179a5afc2f303bd) (w 0xc244a14b618b7a 0x13c4082873496c7 0x183c308873a8e6b 0x2d9614086808e77))) (q (q (w 0xbea5b3c2810c65 0x2d9c3404b698496 0xfd42c94b678cf6 0x2db61ca8a3096d7) (w 0x7ec51cc8771471 0x1334200851096df 0x270c3a289a7091e 0x2dc64de8b1512e6)) (q (w 0x15aa1ccc01f0731 0x255c5b9c64d035e 0x2dc62208b7096eb 0x141e28385090711) (w 0x28e2284c6970f01 0x2ada11ec243047a 0x6ac3274b77881a 0x19aa5bcc5670bba))))) (q (q (q (q (w 0x24e44c04b7b8b3e 0x1fd40ab815510da 0x145c27784b1102e 0x68c0ba49398a2a) (w 0x25544d3893896fb 0x24e6440841b12e6 0x19ac33781f30b65 0x1d963b285148b67)) (q (w 0x269c2588b7f8fea 0x1b8a5c0c88112e6 0x2e0456846e38aae 0x5240a885be9703) (w 0x2e0e0a488168b7f 0x220425887f509de 0x2cdc3fa4b859702 0x10743e8815502b2))) (q (q (w 0x25cc4d38517081a 0x26f438189471102 0x2e0427788170d0a 0x24e65c2893910fa) (w 0x21fa291c5231659 0xedc2f24b378c7e 0xefc2f34b818772 0xe642024b858bd2)) (q (w 0x9142f54399880e 0x194c1368622970f 0x18f443c4b898c9a 0x18a5c6c87f1717) (w 0x64a5c7c5b90b86 0x194c0d38019051e 0x157c37a84090a96 0x21d4365837b082a)))) (q (q (q (w 0x664a38aaf10de 0x1c2c0ba831b1655 0x19b40d7855f04d6 0x112c3088acf0c9a) (w 0x13dc40b80190e62 0x16745c7888309f6 0x21cc41a886f10ea 0x2c544eb894709ce)) (q (w 0x119c21a89730e5a 0x270c2478493013e 0x10120d3c393137a 0x10ba365c3eb07ca) (w 0xe0c2f285e7047a 0x19342ab8b6706fe 0x1a0433d860f0502 0x1dc34a423d9102))) (q (q (w 0x102420287d100a2 0x21bc2f2840d085a 0x64c2a64b2b906a 0x14f443b8b76971f) (w 0x14400d869496ef 0x2dda5c8c409080a 0x123c04f8b911656 0x21c41c987890926)) (q (w 0x157c388886f106a 0x220c308864d0aae 0x1cc422585ed047a 0x27c0d386cb0032) (w 0x1cb4247849308ce 0x26f44b989c3128e 0x220443788750726 0x1e2443884e71272))))))) (q (q (q (q (q (q (w 0x6bc31189568033 0x1e6c5c4856b02e2 0x251c360870b0ede 0xae40ba4171937a) (w 0xd6c1ae82650632 0x914121886d1472 0x69e41a8875042a 0x7a417385f10b09)) (q (w 0x21b41ad82b9044e 0xc04198833b10d6 0x194c51c860f0cfe 0x17ac2ab85730c9a) (w 0x1b643a684fd034e 0x21d436087090e16 0x1f442e684e710de 0xa2c43441a78cc2))) (q (q (w 0x28d4121c5fb0922 0x2e340d3861308ce 0x21e42e285b910f6 0x270c342869d0e06) (w 0x1ddc4de89470f26 0x69e206859d162a 0x123c249809f0895 0x18445b98ace89fb)) (q (w 0x13cc360876f171a 0x103c20e81a71106 0x22044378875082a 0x17343c488711272) (w 0x69e4de89470032 0x27c2258b910e65 0x145a2b5c48f0926 0x25cc4d38789034e)))) (q (q (q (w 0x1d361fb83de834f 0x2cae20a838d0ad5 0x1934436866706b5 0x17a42ab8215048a) (w 0x103420e87d10bca 0x26f44a386850e06 0x26f44a38b74848b 0x5c4122851696e7)) (q (w 0x2cac4d385cd10ea 0x26f44e189730e5a 0x145a0b8c86f106a 0x25cc4d3817107d6) (w 0x1b043b78b7282e3 0x13dc3088b0b048b 0x5c42f6823d1106 0x24e4440886f10ea))) (q (q (w 0x17343c4887109ce 0x269c4de89470032 0x8f20b8c1a712e6 0x5c427988830c7a) (w 0x139c4de8947034e 0x6600c88790f12 0x137a0b8c3db09c1 0xa2c12b41a78226)) (q (w 0x2cae12988688517 0x256a5b9c435034d 0x6443e8b758836 0x28c22440198f12) (w 0x164a051c5f90bee 0xd6a5bbc5bb07b2 0x5d418d866d03e2 0x5644364b93856a))))) (q (q (q (q (w 0x21d420e87d11726 0x2e4e27d8817106a 0x1024202805107ad 0x28c29f851d00a3) (w 0x1b7438e872f1726 0x15842af87090e16 0x21d456786110c9a 0x1e4c342870310de)) (q (w 0x2c544eb89bd128e 0x13cc27b89730e5a 0x139c22981a687af 0x9120d3c4fb102e) (w 0x21d420a841b07ae 0x184427984f710de 0x22040d3887f0a2e 0x64242893910e6))) (q (q (w 0xd20d3c973134e 0x38403d839b007e 0x1f442a6818b109e 0x138428b841d0802) (w 0x21e428e85830796 0x18c22683890c82 0x16742dc85c310f6 0x642738877047a)) (q (w 0x1ddc4de8947155e 0x220c4b989a7162a 0x17b449c8873034e 0x1ee20d8516807f) (w 0x25cc4d3803f161d 0x294201fc019166e 0x14429f864f02ae 0x1c742878b4b0a3a)))) (q (q (q (w 0x12a443788750e12 0x13dc25887f5095a 0x28c27d88170c22 0x25cc3c989470e5a) (w 0x184436e872f137a 0x1214437887509ee 0x620d3c4a9095a 0xfbc547423d9696)) (q (w 0x9162ac85d70bba 0x7dc1ed8b5f09bd 0x1a042c9859508ee 0x21f42dc849716ce) (w 0x21bc43a857d048a 0x296444184e71102 0x714597439b8a7a 0x16141ac817510da))) (q (q (w 0x15242ce8301031e 0x191c324873b0cfe 0x1cbc051860f0c2a 0x21bc43a870b0dba) (w 0x160a1ebc51d106a 0x21a2384c3ef07ca 0x1c0c242888107ae 0x26f43c98aaf0d0a)) (q (w 0x1c2443d8b150eee 0x8f41cd887b0a3a 0x2c5458187770d36 0x139c2f681a71106) (w 0x12b449c88730032 0x220401f850f0952 0x6600c863f10fe 0x2b4201fc6970ee5)))))) (q (q (q (q (q (w 0x2c8433741a78032 0xe6e4d48512847b 0x1dfc2d943d786b2 0x103c28a45b38e16) (w 0x21bc43a857d0b66 0x18442e684a9095a 0x169439b80a28b67 0x19ac2d9887b0a3a)) (q (w 0x25cc3c989d7134e 0x190443c89bd162a 0x21bc43a887f0c22 0x18fc25484a3095a) (w 0x69c49c87890032 0x7dc0ef45b39102 0x1c7626f868105e6 0x27445c084b70935))) (q (q (w 0x2d9a25bc8770e3a 0xf6c25b844d09aa 0x29642c9859507b2 0x160a25bc5b90c82) (w 0x1c7634783cf0b52 0x16242d4804f0391 0x103c1e784070b06 0x94c39886d306f6)) (q (w 0x21bc43a85f90146 0x1b4e38e86dc8b53 0x281c12a80490d0d 0x31406c80dd15fa) (w 0x2d9a38ec83510de 0x160c17f859d09ae 0x21ac02483d51332 0x92c12a82530d0e)))) (q (q (q (w 0x126c21a844d0bfa 0xe5c0c786d30e3a 0x18542a385490716 0x21a42d486470c92) (w 0x1cb432088790a3a 0x25cc55787930eee 0x12dc43d89bd162a 0x21bc43a887710fe)) (q (w 0x128c256849d106a 0x12c43fa87890952 0x24e44398881034e 0x1e2431f85b31106) (w 0x18445bd41a7834e 0x106c00c87c0889b 0x18ca00cc1a710fa 0x1b340ca41a784f2))) (q (q (w 0x16a619682fc896f 0x16ce33f860705f5 0x98a303c9e90a25 0xbfc17e86d384ee) (w 0x45e08b82fc8e3b 0x1cc627080b308bd 0x1ed239bc393091d 0x75417e473b816a)) (q (w 0x10d42fd477f8652 0x213e2e18b668f6b 0x2cc49cc3df09c1 0x2666031845f001e) (w 0x27a64ab8a6d06b1 0x13ec2478b73102d 0xe4c4de8ad11386 0x205c27d8aee94a3))))) (q (q (q (q (w 0x5442df814910da 0x21e452884a50fea 0x16fe00c88830c72 0x14540a484fb102d) (w 0x25cc25289a70fea 0x103431c887914a2 0x16fe44180190b7e 0x129427d8b830fe9)) (q (w 0x25cc4d385170a2a 0x220c2df887d0836 0x269c2528b7e8b7f 0x2c4a547c97315a2) (w 0x2c3e2c9859b07fa 0x16fe2df84e7151d 0x2a3e35d86d10399 0x16fc438863b0031))) (q (q (w 0x2c4e31c80188b7f 0x2e14571821513e9 0x7dc1c48a390aea 0x18b4317830107b2) (w 0x125c34085930b2a 0x1b724fac8770b72 0xf9438dc0510e36 0x106c39c84a10726)) (q (w 0x18ec4384b2f88d6 0x145428b8b2f1697 0x1c0c4fa887d0836 0x25cc34289ad134e) (w 0x2c4c43c8a591606 0x15f4439886f10ea 0x15d44c849f58032 0x1454206841b10fa)))) (q (q (q (w 0x139c4e88973134e 0x6443b85bf13ea 0x198c2c145bf90e6 0x138405183cb13eb) (w 0x1b7452881130e5e 0x13ec279850f102e 0x1474439886f10ea 0x2c543bb89bd0f26)) (q (w 0x2bba051c40f082a 0x281640b8883140a 0x52c502815310d9 0x10743e880a3140b) (w 0x17da051c883081a 0x138421a83cb13ea 0x13ec40b811309be 0x106c051887c93eb))) (q (q (w 0x1ddc4d389f50a2a 0x26f458a89730f26 0x21cc58988790a3a 0x1452051c88310f6) (w 0x27d627d8313164e 0x1f4427d814b102d 0x10344418a05083a 0x10743e8841b10fa)) (q (w 0x16fc051887e940b 0x10d41e58a248147 0x17e2512c4df09c2 0x21ac59582e914da) (w 0x1ddc51280fb0246 0x26f458a87930dda 0x21fc58988790a3a 0x16fc051887310f6))))))))) (q (q (q (q (q (q (q (q (w 0x269c50285148147 0xd722dfc4e712e6 0x19cc10a865f053e 0x2e1c2f285eb10da) (w 0x127443e87d10aea 0x2b44206841b083a 0x269c00c84e70a2a 0x2744342870312e6)) (q (w 0x21cc43b80a30b7e 0x12f425d83888147 0x11ec1fc893c8977 0x16fe39884da897b) (w 0x2692398c30906b1 0xf6457d493d8612 0x18bc198867e940b 0x1a3c36781c894a3))) (q (q (w 0x25543a8876495df 0x13b45b884a50fea 0x2d2c441887f0146 0xa0431a47658032) (w 0x2e4406888688503 0x125428784a10e22 0x21d42208393091e 0x13a4275883510de)) (q (w 0x1cf439680191696 0x21e443f80a312e6 0x155c4c84afb9626 0x103420d854b10fa) (w 0x1c4424c8b910042 0x128424f809b079a 0x2dc426784cd092a 0x21bc43a84410726)))) (q (q (q (w 0x1d2c39e872d106a 0x28c4de8aaf12e6 0x18bc51c4b2b90fe 0x2d7e20d8514965f) (w 0x21e457d8b2b1695 0x1d9600c87651626 0x2d2a589cb430fe9 0x6457d878b0882)) (q (w 0x28c3b2887b10fe 0x1d9621d8a7a8147 0x26d628989b509a1 0x1f1453dc4410e6d) (w 0x2cae20685e895f7 0x2ce620d859f1671 0x136a5a1c63d0a49 0x1dea5b8c3fd07ee))) (q (q (w 0x106c5ac4b73934e 0x2dee18b835896b3 0x147a5bfc3931715 0x171433e47078e0e) (w 0x6431b80a29707 0x28e19483688033 0x1b6239ac3130e69 0x1f02113c2270d42)) (q (w 0x170433e4b87881a 0x2bde57b84cc9717 0xe22598c4a51661 0x2d741c44b5b96b6) (w 0x10a428a4b5d93a2 0x2e5605682fa9727 0x176a5cbc60f0cbd 0x25342894b999592))))) (q (q (q (q (w 0x2e761bf850a9737 0x1a5a5cfc2af16a9 0x15225d0c219043e 0xbe25d1c561031e) (w 0x17cc14b4ba5865a 0x2ea652a8868974f 0x2eae385879b0c41 0x2eb622c812509c9)) (q (w 0x118e25f847308c5 0xbfa239c57315c5 0x259432944bf84be 0x2ebe385879a92cb) (w 0x2ec62eb8ac90a2d 0x16225d9c4a30a2d 0x18ec4404bb5838e 0x2ee63d0864c976f))) (q (q (w 0x1594553caa70a2d 0xe40754bbb884a 0x213e1c1884e977b 0x171a5dfc2b50d2d) (w 0x17541ae4bc18706 0x251c37d85170ca6 0x25cc4de8955134e 0x2f1656485dc9787)) (q (w 0x12425e3c42912f2 0x11042474bc98882 0x2f364c182fa9797 0x2f3e30884410f9d) (w 0x27de26689f70929 0x19fa5e8c74309a1 0x2a1c3904bd38c5e 0x1cb43bd4a8787a2)))) (q (q (q (w 0x2f5e349879a97ab 0x8925ecc1fd0cf9 0x1b6420486c30112 0x18645aa86a1071e) (w 0x20d443788750c2e 0x1a6c2eb85dd03e2 0x13ec59385128113 0x28c1938a38844b)) (q (w 0x127453d8b4a8c2f 0x10e438d46c390fe 0x18ec4388393091e 0x18e443c855b0d86) (w 0x16ac24e886f10ea 0x106c43f88830b3e 0x1d444e289f10d87 0x1d5c34d85db0bba))) (q (q (w 0xda410a849d0a2e 0x1b6631b887d0836 0x2c9e2148b9912f1 0x185e00c86170e55) (w 0x185a5edc3270e55 0x185e00c8bdb16de 0x19c443c86c30111 0x27144eb866f0c72)) (q (w 0x1d5c3a984fb13e2 0x53428b88170ea2 0x68443f830106a6 0x220c24e841b0c2e) (w 0x13ec11e408990fa 0x8f6180814d102e 0x197436c86370111 0x186c190895e8113)))))) (q (q (q (q (q (w 0x19c421084250ace 0x275c2ed85d90cd6 0x144c3ab87530d36 0x205c51c84fb04ca) (w 0x1f4411f81590472 0x20d44378875164e 0x25345d44239842a 0x55c3e887f512f2)) (q (w 0x10e4121461782b2 0x21e45aa864110e2 0x254c328831f0ace 0x275c4a3866f0c9a) (w 0x1d4c3aa89c51422 0x205c27d85130ea2 0x21d43088bbb0c2e 0x1302121c83510de))) (q (q (w 0x18fc231837f02a2 0x167c43d824310fe 0x220424e83690472 0xe945cf86528473) (w 0x21e423188690ab2 0x167c43d863d0c7e 0x1d544eb89470ce2 0x13ec43f85130ea6)) (q (w 0x205c308861d0c36 0x8e4180814d047a 0x127441a886f10ea 0xa1c12b42399102) (w 0x6242fb85f9087e 0x1a5c34787630db6 0x8e443e425796aa 0x15643088b8c8473)))) (q (q (q (w 0x1d544a386530ca2 0x205c27d82878a26 0x8e414f849d029a 0x220c43e80891102) (w 0x187430d8b548113 0x159c2b282568473 0x254c190831f0626 0x113433586510c9a)) (q (w 0x1d4450886110cde 0x1d544a3875313ae 0x1844121866a84af 0x159c15e86528487) (w 0x2cc421c8b54857b 0x21c418f855b0aba 0x18ec337887f10f2 0x21a430786370c72))) (q (q (w 0x20d443788750cbe 0x1d4c4eb8751138a 0x53440b81510fea 0x10a42ee8557164e) (w 0x1d5c34d81530fa2 0x10fe1b482150a26 0x220412185591719 0x1f4421485dd087e)) (q (w 0x21f41b4821502a6 0x1d4c4eb87570d36 0x22644180890a26 0x21c42c983cb0e71) (w 0x18e431d876910f2 0x1d444f8887d10ee 0x41426742438a26 0x194c1588868887f))))) (q (q (q (q (w 0x1fd415e82390aca 0x21ec121888102a2 0x8f4338859d0b3e 0x275c4a380890602) (w 0x21d428987530eaa 0x220c43e883510de 0x8e62528b4a8113 0x2d1a11ec1510fea)) (q (w 0x22411e88810962 0x8f627d8b108113 0xa4a044c8830112 0x1bc57c837d086a) (w 0x80413188730c72 0x3ec227811f0236 0x21ec3bf81d505f2 0xd8c1b3859d0b3e))) (q (q (w 0x54c1618ad50e56 0x17cc14c406f829a 0x33c53b8b310a86 0x18ec43f887910e2) (w 0x19ac2eb86370c72 0xb2c3fa829f00de 0x1d444e2875d0dce 0x1d4c4eb87570d36)) (q (w 0x54c3e884290a2a 0x1fd411c801910d2 0xa1c43e406f8596 0x1bc440829f1106) (w 0x8f4441808910fa 0x8f403742019106 0x1fd410084b11102 0x220c43e808902a2)))) (q (q (q (w 0xbc057816680df 0x227419b88188113 0x1f4a100c4ed09de 0x20ea11cc8190296) (w 0xaec44d410d821a 0x90e0ec82fe847b 0x2d52143c3130ce1 0x432149c5650ace)) (q (w 0x75c434410d821e 0x113e0ee82fe821f 0x1f4c277814b1031 0x12c415d83d688c7) (w 0x185e15a8b7a87af 0xace18182b306b1 0xbfa32ec12309c9 0x2722361c2fd04ee))) (q (q (w 0x20ea36cc955060e 0x1b6e44880130022 0x17da4a6c6411125 0x10743e945f78c22) (w 0x2c4611a820c9393 0x1b6a5a3c4ef15f1 0x154410646db801a 0x2dbe320888a9697)) (q (w 0x83a5bdc07d0421 0x8dc1074b8d80fa 0x2ea60ec82fc973f 0x51a5ddc22d041d) (w 0x84a5edc11d01ae 0x76c5eeca85033e 0x2f8613b867e97bf 0x136a5f1c11d09bd))))))) (q (q (q (q (q (q (w 0x83226dc4e10166 0x8dc1084be583ca 0x2fa608882fc97cf 0x19ac28c859d1655) (w 0x1e8c3d489d7134e 0x13940ec83de8a33 0x190a3d1c2ff159a 0x288a5f5c5250c1a)) (q (w 0x97417c4a23938a 0x47c08d883a97db 0x16541fb83dc97df 0x27cc2034bf18b36) (w 0x13041bf84c297e7 0x130e5d78b888983 0xbea36dc8910db5 0x19044e94b8984be))) (q (q (w 0x12945384baf8c72 0x7f43404bf58962 0x6d40cf4bf783f6 0x2fee0cc820c97f3) (w 0x2ff619483270db5 0x2ffe17e80b105f1 0x2ada600c1fb0bd1 0x1f44e44c0387fa)) (q (w 0x1da42ca4c0590d2 0x7dc0ff8a1b180f 0x180423b86329813 0x302e4e884de8c03) (w 0x27be21489ef1549 0x98a606c59d0b09 0x16742ed4c0f84f2 0x5f41168a089823)))) (q (q (q (w 0x17ac4c4842e9827 0xfcc2174989846a 0x2ad606f8ab4982b 0x5aa60bc2770691) (w 0x169c3364c19815a 0x30760eb871c9837 0x307e0b481670425 0x212a610c23502b9)) (q (w 0x2692611c0e101be 0xc9c1314c25860e 0x142a613c2fd05fe 0x30a633f867d07fa) (w 0x1522615c2530bf5 0x1e442fd4c2d8aae 0x30c61298294985f 0x30ce1b8852d1465))) (q (q (w 0x1d9a61ac23b0145 0x19dc14047678eee 0x30de0ff85ca8cef 0x139261cc4291255) (w 0x2bc0a34c3b88be 0x11d42704c3d823a 0x19b23adc75b08be 0x11d422f4a2f945e)) (q (w 0x310622c899c987f 0xdfc27f8aff1815 0x146628c865089ff 0x1eda57fc6110962) (w 0x2bc23dbc6110962 0xc341734c43881a 0x2ffa622c34f049a 0x14742c24c478386))))) (q (q (q (q (w 0x312e28e88f69893 0x1a6034806b1465 0x28ce07f80b9026d 0x1792626c51d0bf1) (w 0xfdc2cd4c4f8aea 0xe7c01a4c518b2a 0x314e20f85dc873f 0x22ea5d8c41b1761)) (q (w 0x2fcc28b4c559632 0x13ec2894bf38836 0x31662de859498af 0xbf262dc41b080d) (w 0x30de6288595186e 0x2a661848a990d09 0x1406277850109a1 0x7260e486930da9))) (q (q (w 0x31763f48233118d 0x243c008800d0e19 0x8bc114800c98bf 0x340b4820c98c3) (w 0x4400681670022 0x44006883e98c7 0x48c17f4c659152 0x31a61a7883e98cf)) (q (w 0x20ea635c07f1342 0xd3c4464c6998d2 0x1c8c2034c6d914a 0x1fc107472389a2) (w 0x16c5a04c6f83ae 0x5a202dc20f041a 0x31c617e8b4183ae 0x16a639c11f05f9)))) (q (q (q (w 0x4c6314c7597fe 0x31d663a82fc98c7 0x11d42304c77839e 0x11fc3194c7989ae) (w 0x193a63dc6810cfa 0x4c4dd4a2f945e 0x73c0eb800d18fb 0x4463e4c7f917e)) (q (w 0x16a63ec8bf001a 0x2044dd4c81845a 0x17ac1fd85c89907 0x286c50b43fb8bce) (w 0x285e0a8827b0cc2 0x83250dc0811505 0x7dc0fd8a1b033e 0x285c1668b3d18fa))) (q (q (w 0x26ea50bc15104f6 0x84c03f808117fe 0xd3c44f8b3d18fe 0x186c5184c85910e) (w 0x193c1e783d5071e 0x251c62d840914ea 0x2c243c2878713e2 0x186e20e859f0ab2)) (q (w 0x25c30d83fb1189 0x20403e81690fae 0x83410881d700e6 0x210445e88b7053e) (w 0x227c59e857d0cc2 0x6dc0be8887069e 0x54416688c9037a 0x321e08d81468c37)))))) (q (q (q (q (q (w 0x186c4604c8981ae 0x53c124461b82a2 0xf4420e85009917 0x44445d881d191b) (w 0x8dc3eb80fb0246 0x321410881831916 0xd3c44f8a170c36 0x51c0a88b3d110e)) (q (w 0x84c0eb817b01b6 0x227c50b861b190a 0x54459e8887069e 0x1fc040817a9917) (w 0x321459e8c8b191f 0x322e0a88a170c36 0x9d4645811b05f5 0xd3c44f861b190a))) (q (q (w 0x186e50b8151110e 0x21b450bc07f1905 0x1f5c64688ba9907 0x53c07d8123103a) (w 0x36c04081470292 0x221c0cf834f113e 0x186c0d98151167a 0x32160828c8c8c37)) (q (w 0x26ea5cdcb9b0ca1 0x2c12645c11b023e 0x1f43eb8c91883a 0x322c17e8a8300e6) (w 0x66c1a7889f18fe 0xb1459e888718fa 0x2af2649c1b302a2 0xb441a7827504f6)))) (q (q (q (w 0x9d41684abd910e 0x322c44f4c958366 0x2cf4443819b069e 0x326605a84e4992f) (w 0xf2c1e888bb05fe 0x14543a889f1080e 0x1cc1048a17083a 0x20743eb814709f6)) (q (w 0x5240a780f3113e 0x325c59e8887069e 0x2c1230dc1510c36 0x22ea64bc41d07a2) (w 0x15f407d8c8d148e 0x20740a787d7028e 0x73c50c4a478292 0x285c05a82ff05f6))) (q (q (w 0x28660a884e5167a 0x227a64dc34f110d 0x22ec1e58c9b1432 0x1cc0a18c97080e) (w 0x14543a889f1148e 0x20743eb84fb083a 0x5440a4814f01e6 0x22e230dc61b0cc2)) (q (w 0x18fc50cc8c10726 0x27ac44f4a478c7a 0x1bbc33583130b3a 0xf2c52388c70c22) (w 0x27c44eb84070812 0x107428a87510ea6 0x230c0a4881d09f6 0x1f43eb80730c36))))) (q (q (q (q (w 0x67a64ec1511666 0x8341e584fb1926 0xccc0fd8a0b103a 0xd3c0e8889f17fe) (w 0xb14166888718fa 0x20450b8c9d1192 0x54430d88c31666 0x2a0c17e889e9927)) (q (w 0x221c63e834f03a2 0x32760a882c5059a 0x227a649cc93028d 0x327e0ec8c9b9936) (w 0x227a650c1510426 0xb441a7827b05f2 0x6cc5998203110e 0x327a651c151192a))) (q (q (w 0x7f46034c9f82a2 0x22fc65182c518fa 0x32840d98c9f041e 0x2ccc0a8861b1186) (w 0x2af2599cc930286 0x6cc6458c07993a 0x285c1a78ca1113e 0x36c06b8b3d110e)) (q (w 0x54430d88c31666 0x6cc0a88c068c37 0x189c1314b339942 0x7f4603c2f90cfa) (w 0x324e1628c7d066a 0xb4464ec27b05f1 0x2ccc08d8c93192a 0x232c443834f113e)))) (q (q (q (w 0x327c10781510c36 0x832599cca10366 0x31f4649c1b70366 0x7645ff827b066a) (w 0x285c443834f113e 0x54430d88cb1666 0x5d2599c15110da 0x325a64ac70b0442)) (q (w 0x3ec6464c9f80e6 0x230c13a827b05f6 0x221c1a7889f1666 0x52440e814f0fae) (w 0x6dc63f4ca182a2 0x2b4a651c2130422 0x31f463f8ca5866a 0x3284653cca30366))) (q (q (w 0x20743eb84ef193e 0x2ccc4618149029e 0x221c1a7889f167a 0x32860a8861b1196) (w 0x265c40e84ef193d 0x322c4c187d705f6 0x2cf4040807f00fa 0x32a6443834f113e)) (q (w 0xcd43138bd9041d 0x6cc63e82d118fe 0x11d422e4ca39946 0x53c64687d688bb) (w 0x2af407d8111103a 0x32a4651817f058a 0x2ccc46188bb1942 0x221c1a7889f167a)))))))) (q (q (q (q (q (q (q (w 0x2af60a8861b1196 0x9d412f8a171945 0x116407b80b69943 0x9ec6518a1701ae) (w 0x232c59e8ca105f6 0x227c55e81230c36 0x32860a88887069e 0xe2c1c985551181)) (q (w 0x145c3a889f10812 0x107422a88b90946 0x232407b82ef016e 0x6cc06b87d7041a) (w 0x1f40db82cd037a 0x329c63e8073142e 0x186c465827b066a 0x227c55e8123167a))) (q (q (w 0x32842908887069e 0x287207bc1511666 0x75c13a8263016a 0x328407b82fd05f6) (w 0xd3c44f8abd0246 0x2ccc0a88b3d110e 0x186e54d863281ef 0x304a54dc4ef192d)) (q (w 0x17042ca4abd8b8a 0x2a0c17e4b3383a2 0x13844394a83839e 0x2fea650c4e709de) (w 0xd7c36d8a59042a 0x28b41808c0917e2 0x76438182fd097e 0x327c28a88950eba)))) (q (q (q (w 0x54414f84c509de 0x1fc448834b110a 0x252404089a1180a 0x1552604c0f7069a) (w 0x148436d8893037a 0x7640e782090726 0x2d422a82ff1116 0xe2c1e584e5175a)) (q (w 0x28b40398409080e 0x73c16686da975b 0x2d422a82ff13a6 0x145428b84e709be) (w 0x28b45d689f10ea2 0x1f4c4d08c09111a 0x53c0408c051032 0x22144a481470292))) (q (q (w 0x3cc07b834b069a 0x2eb613a8c9c81e7 0x764604cc8d1129 0x25240a787d301f6) (w 0x48c44681111032 0xd34079834b110a 0x2eb44424c9d81ee 0x327407b834d0696)) (q (w 0x6dc0d9820a993f 0x1674603889c8417 0xd7c2ed8301063a 0x1d743ab87030d36) (w 0x225c11184290a2a 0x82c36d82d11902 0x1f4c2778c9d193e 0x2044468819029e))))) (q (q (q (q (w 0x2fbc091811b0222 0x54414f8949110a 0x3cc07b834d0696 0x3de30d863081e7) (w 0xb4627684ef1065 0x1f5440d8c8d1149 0x47c090835f915a 0x4741af461b81f6)) (q (w 0x27821afc0fb0236 0x1c6438a883f191a 0x3ec30d835f002a 0x10dc2af870686bf) (w 0x133c2a5854d0882 0x1c9c3948745155e 0xe4c3918409079a 0x20c425887ee8c37))) (q (q (w 0x23f425888008c63 0x1c8e646887a8e0f 0x1db24a4c41f15e9 0x252443e4c07883a) (w 0x22043fa87d110f2 0x25ee4bd8c9a9903 0x31aa34fc69f0ea1 0xd3c36d4c6b8102)) (q (w 0x325c3e94c6598ca 0x325c3ea4c9b912a 0x326e64d834f115a 0x4c36d834f1151) (w 0x327e2dc85e6993b 0x67a651c081041d 0x328c10681b30c82 0xd3c434897b06ce)))) (q (q (q (w 0xc4c27d87b69947 0x167462488948f6f 0x194c2ab85e7193e 0x1d443aa8a0f128e) (w 0x31243db889c9893 0x252444b841d0a2e 0x70c3208a451126 0x20643e984b11946)) (q (w 0x226c0a6836702a6 0x3cc14f834f0fee 0x1ede31d897b090a 0x83404081b3033d) (w 0x327c45a4c49841e 0x295432986110aae 0x107428b8755128e 0x12c4591807f03ca))) (q (q (w 0x13ec30885189947 0x5342dc881b116a 0x67c504800903ca 0x312465182110366) (w 0x22c44558949115e 0x25ec14f863f0c82 0x221459188a905ae 0x1fe431d88b30962)) (q (w 0x2b1228cc0f30f6e 0x19044554c498196 0x146411a88af1292 0x2214591897b053e) (w 0x1edc3fc863b1166 0xf44202451981e6 0x328e1e884069647 0x1464653c1530fa9)))))) (q (q (q (q (q (w 0x5228cc97b0f6e 0x1ede040807d00fe 0x541a681531375 0x9ec17b4ca99076) (w 0x83c1b382cf04ea 0x50465481d70416 0x1edc28c80f301c2 0xb3e31d82d28417)) (q (w 0xf445e842f781e6 0x12c42898bd18ea2 0x7643f2863b0fd6 0x4443e584ef01f6) (w 0x1f2410781230fba 0x3cc17b836702a6 0x14643db820b028e 0x144c5b985888417))) (q (q (w 0x1f725b9c4ef07a2 0x12c428e8b73143a 0xbec3f587e3016a 0x1f9431d8641144e) (w 0x1f2c17e81c303b2 0xd343eb814d06c6 0x51c03e87c90fa6 0x82c007811b01be)) (q (w 0x82e28c848501e6 0x384513c081028d 0x5a422a8a1c96e7 0x7640eb812316e6) (w 0xbec1b182ce9953 0x23ec54d882e9957 0x23e45098584995b 0x23f43a88949141e)))) (q (q (q (w 0xa7c64b85151002 0x126a509c41d01e6 0x301c33f838b08fa 0x23f427d84b111fe) (w 0x139c31d88231002 0x16245ea840688fb 0x1074509847d07a2 0x1474039863b01e6)) (q (w 0x20a223ec073195a 0x1cc23e88f51536 0x1264203447d8c82 0x184c1c7839713e2) (w 0x145c50f8c070ea2 0x23dc20e84ef0962 0x24644938809124a 0x215448288951056))) (q (q (w 0x190416a81bd08fa 0x70c10580f30c76 0x1cc28c8ca903b2 0x32ac1778983040a) (w 0x51c04b80f3145a 0x75c5b9816901be 0x184450f447d8a32 0x32b627d841d1427)) (q (w 0x5a423e80b51955 0x2dcc28c81d701e6 0xb0c164800c88fb 0x32ac4a488fc9957) (w 0x23cc40088f511f2 0x24fc2a64cab853e 0x14545a385ef0ea2 0x107427784b1143e))))) (q (q (q (q (w 0x23dc48c8925124e 0x2c02657c82b1012 0xf4420e8c8d0c62 0x16143b3854c9963) (w 0x23ec504851d0b3a 0x1d9e07988f51956 0x1d9a34fc59d0d3d 0x1d9e0798caf1962)) (q (w 0x1274657c41d0a2d 0x269c26984350936 0x12c43294cb18e96 0xa7c28e853f101a) (w 0x3234414453f81e6 0x1dec2c48a930a7e 0x12141e88cb10f52 0x145a29fc6410c7e))) (q (q (w 0x12c4504851d0d3e 0x32ac47d88fd083a 0x3cc29f880111ea 0x14fe320863b0c7e) (w 0xe3c280876515f1 0x249c20e84ef0962 0x202447b8919124a 0x14fc42a89051056)) (q (w 0x18ec31f801701e6 0x3024446453f8c82 0x61c29f87671032 0x62c0d9803305aa) (w 0x18fc31d86410422 0x73c0e1820b01e6 0x5a428c8ca903b2 0x50408d82f706ce)))) (q (q (q (w 0x75c23e80fb0286 0x534167420b8a32 0x2682105c0f30416 0xb3e0408a17069a) (w 0x31d223ec14305f9 0x82c17b836706c6 0x32c343420b8a32 0x48c17e453f8d1e)) (q (w 0x21cc39188168d3f 0x98c17d47238fa2 0x306404181468ecf 0x1d9e51687668ef7) (w 0x1940b44a1788a6 0x21cc50b84e50d3e 0x285e105851913c2 0x22040378aff10fd))) (q (q (w 0x3cc14f87f51106 0xd9c105863f15ff 0xd8c50b82d10c76 0x188a50bc2f7029a) (w 0x9cc05c803917ae 0x3b40778a5506ee 0x1d543588947158a 0x328425885130eba)) (q (w 0x21a43e888171102 0x21d443788350fea 0x1942f68147018a 0x198417e876700ba) (w 0x281c024811f142e 0x82c28c80f3053e 0xd8c0a9814d0c76 0x327c640404985ee))))))) (q (q (q (q (q (q (w 0xb5432081e3037a 0xa7c51682fd05ae 0x2bfa139c00f01e6 0x2e2440b888309f6) (w 0x1464024811b04e6 0xd9c0a6863b0416 0x12617b836302a6 0x251c3288611166d)) (q (w 0x13ec25885130eaa 0x1fd440b88831102 0x18ec10580f3053e 0x23fa139c2f7029a) (w 0xb46168882309f6 0x183c33e85b90e45 0x320425884ef1736 0xa7c3fa88171102))) (q (q (w 0x21cc3b380fb01e6 0x18ec105863f0c82 0xbdc1b18153029a 0x146413980490016) (w 0x48c31f87668417 0xd8c024800b0416 0x2f3a024c2f70a32 0x2dfc576420b894e)) (q (w 0x32043c485eb081a 0x18f40de80f3053e 0x2b43b3863705aa 0xd9c062887105f6) (w 0x9ce0798a2d167a 0x129417bc94b1791 0x9ca28cc7f510fe 0x12459e81530282)))) (q (q (q (w 0x1245bf887084e7 0x21cc28c84930e47 0x12942898751138a 0x21c407987f5019e) (w 0x2c3bd45198092 0xbec02e87230ece 0x1464091869f028e 0x33c249827302a6)) (q (w 0x12942898751138a 0x1fd459e804910e2 0x2d4548427381e6 0x137c33f82fb0b66) (w 0x13ec43988830246 0x205c13984e709de 0x21a40248b3d029a 0x10244f883b484e7))) (q (q (w 0xed620c803d0abe 0x1e3420483ab0bb9 0x23c35286a913e2 0x261a28cc41f007a) (w 0x171a2afc3d3079a 0x19f40ec86a587fa 0x7645f846a98cfe 0x31f41a686da8e47)) (q (w 0x252e0ec859a8f13 0x2faa503c0810425 0x14842aa4a178c7a 0xd3445d4a918c7a) (w 0xd3444e4aff911a 0xd343eb4b379196 0x107c4624b7f8fa6 0x18340ec8b42979f))))) (q (q (q (q (w 0x2d0e5c480b317fe 0x1a9633e86a50cfd 0x135c22e4bd784fa 0x135e306863f08bb) (w 0xa6014802f0421 0x141c1fc89d10a15 0x74462c4c0988fe 0x9ac1f587a698b3)) (q (w 0x19ac2eb81ef0356 0x10ca3d3c5d90cda 0x10ba218c43106fa 0x1740f244338706) (w 0x5f46498c818422 0x1012650c1b70366 0xa2a4e6c48f139a 0xda2145c267013a))) (q (q (w 0x2d9424b4cab865a 0x30243404b658b72 0x1cb42034c098cfa 0x32ce1e88cb192e6) (w 0x19f265ac073041d 0x32aa65bc62f0662 0x16e433e4cb98592 0x32f6317867a9977)) (q (w 0xe2265fc3d109a1 0x167c42b442d885a 0x1f3e25387ce90af 0x257a660c4e70d01) (w 0x218a661c03d0076 0x258c5814cc58552 0x129c3fc49638a3a 0x2fd43fb4cc79166)))) (q (q (q (w 0x226c25387f69993 0x33261a78cc89997 0x203a1dfc3bf0af5 0x1ffa2bdc4a3094a) (w 0x17a45e74ccd8962 0x15ec66688ec979f 0x333e1e889288af7 0x2032668c4a51011)) (q (w 0xcf41b44cd3894a 0x1741064cd58452 0xb640a8897a99af 0x76c4c64cc99992) (w 0x335e66b8210931b 0x33660dd81b50421 0x51a66dc57707f5 0x321e6438167023e))) (q (q (w 0x306266ec39315d9 0x337e17d82fd03ae 0x3386445834d1171 0x2a562738a950bb5) (w 0xc1c4db4ce38f0a 0x35c06d883a936f 0x1da629a876899cb 0x19da293c5350a4d)) (q (w 0x2cc63c467788fe 0x33362518ccc98f3 0x1d3a314c6291649 0x61455e474f8026) (w 0xb3e1678b3c957b 0xaca592cc9d18c9 0x59461942b38696 0x2eae2998baa9867)))))) (q (q (q (q (w 0x13fa0e4c1610391 0x5f466d44ff870e 0x2d562988b5498cb 0x2d8a149c52f0525) (w 0xd2c54c4b638696 0x1eb629787ac8697 0x33121dac38f0769 0x97c5a14a99869a)) (q (w 0x304e0c28c129687 0xed260ec00f1839 0x182452c43b58966 0xb5c05144b38aa6) (w 0x69e30181a6993b 0x261c35683b501a9 0x131c30d8021000e 0x22341e983cd07a2))) (q (q (w 0x20e444480fb023a 0x124c04b834f111e 0x102439489c3091e 0x25f21daccc90726) (w 0x18fc1e583b509ca 0x27c43a886371136 0x1ca44e1848f086a 0x18f444983930812)) (q (w 0xd3c5228cc91132 0x186e6648516876b 0x11045a346ad8ea2 0x10de21b849899b7) (w 0x339e03b83950811 0x18f44498563171d 0x1d8437a8ce98a3e 0x1a4c01e838d0d92)))) (q (w 0xf4c44c84370d16 0x41457c84d10882 0x22246648c8509de 0x24fc3a1888f1072) (w 0x53440c81510fee 0x1f4c673861b0eaa 0xd3c16c897b02a6 0x10de04b86ad13e2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,1425470),(20,96768768532615),(31,13318999609771288756258),(36,14429921343),(40,100957481266341228285886534),(44,124824321182498850242396171),(45,792729753094414482),(49,1053963273782313164),(52,16616688715103144019930474951534026758),(55,138554572808366),(61,23623245912),(68,116009685147786),(81,869297544769175725),(121,12416393279),(123,9150688575525389566132),(134,86322065752118),(135,102815813951542),(139,846779545692643467),(148,8043618171440365387911),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(184,1058466873409224843),(186,14905419600110310195234),(187,92918531571846),(188,95117554827398),(189,99515601338502),(196,194620672491619),(201,1324087979945549830),(202,1324114368224616454),(206,126456253759655),(207,126455112851590),(211,136355885252787),(228,19949416044135956002979846),(229,1342130966965354539),(230,1342130966025822218),(239,837765199746654346),(240,1053944579064430763),(241,1053937981860438154),(242,1053944578930204810),(256,851283140152090678),(261,37783396492986990186651673),(274,563009332955283485),(275,277328793864097631546246447120),(284,3624108048),(286,1116928445541433369),(289,1058448728716075162),(290,4103505916690493054526937070523963172245274690),(296,16616688732438838669006218255830958086),(299,3936251688831021646868733900778557884997058589),(300,2312442300355490579888528234397714),(304,133053390684339),(305,133052988022930),(313,846779546699415615),(320,1135041812513849533),(323,14020088505352482938909),(325,1378133375638200343),(329,2535600816102142132265419658395682),(345,1441187618846318617),(350,13872496541112807530521),(359,105562915332159),(360,138553096110173),(361,136352328261784),(363,136351858401432),(374,279255615845777434),(379,4243165518152600313878),(421,562985691509047338),(424,1751935443647545398),(431,8633778873259755880506),(445,14794739153262386675778),(460,100957333674372041076719688),(461,21542699096),(463,569517102982069618609310728327),(474,363988828887577674155978530830),(479,1117024664621293736),(481,132505715417264),(482,537330963343554408828233695367),(491,4464526432741718720537),(504,126034501605920164077453324),(509,9298244509318241452204),(534,8892357580805304320145),(536,16107839632),(537,117112015749264),(539,5423752633070823923771),(543,12765561280206010277917),(545,20106662772053658633991146711001088034),(548,12470404365078758055954),(549,12470512453668838203410),(550,114852565094406983399596124),(551,1058448728715903115),(558,995413179554291858),(561,51133398040592),(568,126034796753829742013726740),(569,1085497268072095913),(574,103366643761295),(587,1139544862318485724),(588,247615514018863101733507317766),(601,15235178663),(603,1819510327235371014),(604,125903880405126),(605,1121521666105114777),(606,125359158403281),(607,1094477525197996179),(608,136354006220952),(609,511805285337479959051515661745160391819330),(619,73753441132047226266411154),(621,120960977551507),(638,846853145309220565352855535686),(639,1139531116543705242),(640,409871551522119706),(643,1139536064882999453),(644,13466573562360965169186),(652,4169292949821113638926),(655,194621209395299),(656,16242262243),(657,8966180598543021719756),(658,15705358563),(659,1859799),(660,9334921798841869369497),(671,136123914015001898205888760669593382567946),(687,247615514129579596624601300998),(693,465561775529085388878530137027915274534946),(694,13282196222757367775272),(695,13282196226605859799080),(700,1117020816129196200),(701,136353804386393),(715,71032804635589902595661994),(724,1139516821147566234),(729,76473524199153047258488986),(730,2515288693821595292415957181939756),(731,13429788193594314162220),(735,8929215044004330766538),(739,1080994218401956012),(740,1135037413930401964),(741,1135039063399170220),(763,13651153631026661310546),(768,136355885244596),(771,414379550068850710),(779,11806479223652350410805),(781,193519415713851),(784,13724918087124272185396),(785,13724936101522781667380),(786,13724936103172250435636),(788,1139544312226996437),(792,1116978479696125980),(793,1117027414004367540),(794,1135041812513849524),(814,120410617757883),(827,134706416558269),(834,3539006),(835,14351864145614343323654),(836,117657945956491),(837,14499438098204019736582),(838,14647012050793696149510),(839,14315123789751604543522),(840,963869287847886934),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,15532437764030356406310),(845,3481969),(846,3547451),(847,120409141239978),(848,14499591230488700059682),(850,9335151511563211866284),(851,3481873),(852,626471413208682846405227020459),(853,3547409),(854,226504764547131),(855,3350807),(856,3547417),(857,3186971),(860,3547421),(861,14647165183078376472610),(862,14794739135668052885538),(863,1801475039548620854),(864,14499591248083033849922),(865,102816485294234),(866,1139516821147631770),(867,3186983),(869,183624683593798),(871,3186987),(873,133053592002706),(875,3350827),(876,292768064599359517),(877,98967590600758),(878,14315123807345938333762),(880,3383607),(881,132505110683753),(883,3547447),(884,11548112178695171801122),(885,3383611),(886,3416379),(887,14020088512500852293692),(889,3350845),(890,127243279833567804797796360),(891,128452353245149422426865676),(892,1035908187906162790),(895,3088705),(897,3547457),(898,3187043),(899,1117012564556595289),(900,1630361895557636173),(901,14942313105852063088706),(902,1089951383434608754),(903,1080944184179867760),(904,15052993570294320398402),(906,702641815480746012),(907,1116972981198831736),(908,1053922586415644778),(909,55497419007053436558229601451265015874),(910,1089973925570625682),(912,12322906983029065572432),(913,8670987648018593210506),(914,1121528814205984976),(917,12483674175),(918,3514703),(919,3187027),(920,11806479192865823481912),(922,7708172398800109287980992372891677),(923,1540287703315832914),(924,1504264404861640778),(925,1053958323832209555),(926,3514711),(929,3383643),(930,3416411),(933,3514715),(934,130307833028746),(935,1026919683100868776),(940,36574286084320138648584217),(941,599229175598864247485581377675),(943,11806208975238712459293),(946,284756435538809090376894529542),(947,8929070911222122234002),(948,2040035),(949,129204361674891),(950,48383880904718),(952,13318999627365622546498),(954,963854992854335627),(955,3416427),(956,3481963),(957,6604718089395242090630),(958,1058448728514674830),(959,1058452027854921882),(961,2842686),(964,864790096045735999),(965,481935743771099198),(967,1860050425496748082),(968,3416435),(969,3449203),(975,1085489020191482032),(977,66196437098682903925309578),(978,11806479192865622130736),(979,34714767393885933500583382057903757640672481845282),(982,2454431560583041301546289728946210),(983,1053937981860438171),(985,1085473625686343849),(986,1666447868389384242),(987,96217066496016),(989,11437526296992653131814),(990,35738289143864),(991,7121285487298574753916),(992,6174670910),(993,414381199000584218),(994,2809918),(995,4612194984014522073136),(999,4464634531228745654297),(1017,684627416971264024),(1034,9335151511563212128460),(1051,1117010361103884343),(1053,80273610948662),(1055,837749804301860922),(1057,968379483135492160),(1059,103366643826845),(1061,981864992377716826),(1063,9335169527061703000269),(1065,1012672734756945604285477224482),(1067,4612194984016132833342),(1069,262474119589653374185372729350),(1071,1053937981860438159),(1073,35738289111088),(1075,1135006073687965820),(1179,13429788191944845393964),(1180,8634067138824306376842),(1181,183626025746502),(1182,1441220604597854256),(1183,3383655),(1184,1117019161626460249),(1185,35738289143856),(1186,1117024659184681049),(1187,3449209),(1188,4464621029224211488785),(1189,1058470170803527855),(1190,14429241398),(1191,544992734885642265),(1192,544999332492476472),(1193,13872496542763753201752),(1194,3383358),(1195,544999332492329016),(1196,2891838),(1197,5906235454),(1198,1080990364070625361),(1199,2028448957264014187371642338213922),(1200,3481959),(1201,4243233078742872473638),(1202,544992735422562360),(1203,4464634545523806371902),(1204,1855549574715605048),(1205,134702725243050),(1206,188572418900048),(1207,3022910),(1208,1080983767806247005),(1209,3506238),(1210,2547774),(1211,8855139778499468304443),(1212,193521630511121),(1213,12886425663),(1214,1585386929964130384),(1215,111225640025567413313937456),(1216,124523824041323385426788400),(1217,1094477525801844870),(1218,1035924132972388494),(1219,2028466291749516060052333485178886),(1220,8892375588605670056080),(1221,8892375605098747134086),(1222,1062978716488294539),(1223,139104596893867),(1224,1139543212648366288),(1225,1121528814205984944),(1226,1139543212648317130),(1227,851266649557827642),(1228,73148646153823890047664332),(1229,3121505),(1230,963850593868234838),(1231,1134987380043858044),(1232,80273946492982),(1233,3121487),(1234,1441187618913476656),(1235,3514721),(1236,2892097),(1237,21542699088),(1238,3481935),(1239,3449143),(1240,37783211921949166332772408),(1241,309521584070549411514892550173),(1242,414381199403335706),(1243,27808245622956329145860125),(1244,1134987379708313724),(1245,864771402066083904),(1246,3440702),(1247,626472622208433566263493066932),(1248,16980418780),(1249,3449175),(1250,3383639),(1251,3088727),(1252,9664340022),(1253,13208413754460270772294),(1254,3247018815225808371782),(1255,1117010368217661497),(1256,1139536064883155144),(1257,136353803870262),(1258,2892119),(1259,3416445),(1260,7896075762191498395706),(1261,596758433233301074223645048888),(1262,16980418748),(1263,120409073827982),(1264,102814740168794),(1265,1058448728581857446),(1266,96217603424395),(1267,102816082477195),(1268,792358097817846377600728416312),(1269,1062978718233223343),(1270,1085473625686343855),(1271,37783101309053563637825553),(1272,3383631),(1273,2892111),(1274,563009332418404381),(1275,27808651550416138681237526),(1276,8929260079443331440723),(1277,1134992872366907451),(1278,562985691710357533),(1279,8486340029205837258813),(1280,8929061886975671803965),(1281,8929206021953145167936),(1282,1139539913509396685),(1283,96218677297287),(1284,74962293209726508034556072),(1285,129206173802669),(1286,13872514559911175847992),(1287,3383659),(1288,3383667),(1289,37783396492987539472703513),(1290,76171219020309195453202601),(1291,74962403921718345767469234),(1292,1035945574924869696),(1293,103915594293383),(1294,1053962723422060682),(1295,4464634533977390506009),(1296,1116998822876577960),(1297,1544801199621603384),(1298,7505387898412236316570225952514146),(1299,96217603424391),(1300,14429339750),(1301,7651246166),(1302,102816753819802),(1303,37783396497499936803749944),(1304,2028448957264014187361744988487686),(1305,85837127803408787347546131),(1306,13872496542212319518776),(1307,1693419988129873945),(1308,98967724851368),(1309,8053899350),(1310,9150639008432972570679),(1311,136905438937174),(1312,16711041110),(1313,8053997654),(1314,7651115062),(1315,133603548258368),(1316,1135028616293875868),(1317,145657470096019569166547312004427082432546),(1318,1116976274834137143),(1319,76171218835662161023672476),(1320,1139547609687875765),(1321,120960977617083),(1322,1693419988129865753),(1323,10335928343),(1324,16242229475),(1325,1711436585663037469),(1326,129207784136843),(1327,1085497266260017296),(1328,129207784038539),(1329,11806461178467313967152),(1330,1589837195895308344),(1331,1139543212648317098),(1332,1139540462862344379),(1333,1058448728581857422),(1334,139102985822269),(1335,16710811702),(1336,8053768246),(1337,13651108582383788974135),(1338,1504258905759424519),(1339,3394597274163891191830),(1340,986406529451376787),(1341,12618090917005437370455),(1342,139102986403957),(1343,990912328639144083),(1344,1139531663749259406),(1345,842269349196808334),(1346,96218677321870),(1347,32342566118351713927315536),(1348,8633913992245169840270),(1349,80273879416966),(1350,94904919870141509616984090),(1351,262473513392650549699564290058),(1352,1053969871657287846),(1353,65977879126102),(1354,111230510303786039700488240),(1355,139102985756733),(1356,35737819283481),(1357,481935189854003214),(1358,279256166205636634),(1359,1612416766616289350),(1360,1139544860908855483),(1361,1657454966879428688),(1362,14020088508102268911676),(1363,544999333566283856),(1364,9150449786876590481433),(1365,8117432186923073249344),(1366,13577366650333239574576),(1367,3449191),(1368,7084252354570109820987),(1369,13208386729563971436582),(1370,120410952851598),(1371,74962293209726508034818248),(1372,127006478893120),(1373,105562713940032),(1374,9335169526511208620205),(1375,13872496542762007986201),(1376,8634112159971199967296),(1377,1914089222441615402),(1378,3122240455364105195389349438561857214248787978),(1379,8043744272225300602907),(1380,3023201),(1381,7302553858654636807934968194465862),(1382,120410617782426),(1383,4612231017210124419128),(1384,6174736446),(1385,1089974476467503274),(1386,1121502422503899308),(1387,562999986703908926),(1388,84629271881429188815798289),(1389,132505111232621),(1390,1139544860908822701),(1391,11806479192865823457309),(1392,120409141239986),(1393,1085497268139204777),(1394,184174372388944),(1395,508957341333929998),(1396,13356005721448725102666),(1397,1121528813870252208),(1398,396364601333694486),(1399,247605539200120032794440384522),(1400,132505111232617),(1401,7626978365443625745080110658600985),(1402,4464621029225822355481),(1403,414381199403401290),(1404,414381199403401242),(1405,4243215057748501389374),(1406,279253966913945622),(1407,119859653066815),(1408,48383880937542),(1409,3473470),(1410,50582904193038),(1411,783709903885099031),(1412,202317723697256),(1413,23623041097),(1414,193522167414809),(1415,9298240006267967611082),(1416,1085473624813813926),(1417,95667712876567),(1418,3407934),(1419,68725382823965),(1420,68725584363582),(1421,563009333223735356),(1422,3121214),(1423,563013732344234046),(1424,25569230936),(1425,1504261105521393734),(1426,837768498281513023),(1427,508966137426739217),(1428,23624032348),(1429,132506990280785),(1430,1062978719844090060),(1431,9335174032306101125288),(1432,1540278906819895321),(1433,1139539913509036205),(1434,4464503913093844582425),(1435,138551351017535),(1436,4612194984016132931672),(1437,1697892797807820856),(1438,12886327359),(1439,11678195775),(1440,842269349062525062),(1441,9003105586046356021395),(1442,106115422896285),(1443,409875950105501722),(1444,9335137998015014060236),(1445,1049465718582927530),(1446,2271899778577775247328590166507564),(1447,2271889873848535090615370251567138),(1448,120960977551547),(1449,1135002771730112627),(1450,2535581007851665260734022372622370),(1451,1878069771875745852),(1452,1657393389933256808),(1453,626472924366164552817562976456),(1454,76473745632148873740386504),(1455,23623245916),(1456,1085496718383251629),(1457,68723839295536),(1458,1139543212648267957),(1459,9335169527061367455956),(1460,103366643630131),(1461,1062978719844114637),(1462,16617114724943864953791974275622780938),(1463,15502852150),(1464,130306826453197),(1465,118209245298823),(1466,7584022590),(1467,1085496717980950733),(1468,113652604392412726822567977),(1469,96768768655505),(1470,122105197364106410166902818),(1471,105562780459024),(1472,132506990485703),(1473,1139544862318100653),(1474,132506990485680),(1475,14026506302),(1476,1094478076094660755),(1477,1139544861915447469),(1478,96768768688273),(1479,886453927976544622506294968326),(1480,1012735900393173226457181380626),(1481,193521630543889),(1482,846779544618852499),(1483,1121523865061097589),(1484,1589832798117167152),(1485,544999332760977464),(1486,995415378108162204),(1487,1085463728873414798),(1488,123616834470152191827386402),(1489,13208413748962376736809),(1490,1139516821147631786),(1491,767558189680284468151704805398),(1492,1058449279075868826),(1493,297140974714950986839901093940),(1494,102816753819818),(1495,15502876726),(1496,62129655578712),(1497,193522167373904),(1498,13355924648406880313355),(1499,14429831288),(1500,1855549574715605080),(1501,1085463729074946190),(1502,84628054112583101765001223),(1503,1012671525831125987456742391842),(1504,1080994218402029740),(1505,4464621020978478563384),(1506,1589832797848731696),(1507,508963938403483665),(1508,12618090910408166268950),(1509,12618090910408166268998),(1510,8965964399367460831366),(1511,71334298067585675395858449),(1512,1589829498508632090),(1513,1139547609687883957),(1514,2974031),(1515,76473413581726355199271084),(1516,1139544858761240749),(1517,120406792102030),(1518,1035924132972314758),(1519,8671005638774582501510),(1520,1139544860908757171),(1521,120960977617043),(1522,70729023428980979902234762),(1523,1085463728604979342),(1524,103366643761309),(1525,74962403881183750097879218),(1526,1094478076094881962),(1527,102814740168758),(1528,1058470171877130378),(1529,62128313155598),(1530,5973131289),(1531,139102986313901),(1532,128108541042822),(1533,1040428282691272873),(1534,869298644482064438),(1535,103366643761299),(1536,1085497266528559277),(1537,614091105752709613889171071176),(1538,9597231158),(1539,48383209381902),(1540,9335115476167445512380),(1541,9335079442422691332250),(1542,1630433364417462314),(1543,134706416214162),(1544,1657454962584191024),(1545,9150670557827942441133),(1546,114912589840528),(1547,9298023808193931870364),(1548,98416425255046),(1549,14020088509751536091181),(1550,1089973925906169995),(1551,788210208669253766),(1552,8892127876879786115216),(1553,981902926401323098),(1554,1441187618846277661),(1555,8929093429219252453522),(1556,9335151499467107565724),(1557,13651113095329265180727),(1558,1612416766616289318),(1559,1878064824006098994),(1560,93695994050526330485137446),(1561,29922832695026112912244742),(1562,1085473625619234989),(1563,76171182131347188388020378),(1564,1090003058870067217),(1565,73148092724476231900414098),(1566,120410684416142),(1567,1089992620221554834),(1568,73450324179379335143145558),(1569,132502963167313),(1570,11585118260682304167978),(1571,103366643572779),(1572,25577393810342749760629556947743772732714110763015),(1573,8634058074443668545626),(1574,13651113095330943262770),(1575,1121528814205796553),(1576,129207784546474),(1577,1657386792259026961),(1578,8043645175991202480190),(1579,193522435817501),(1580,1085496717980590253),(1581,183626025746446),(1582,8929021365024385925136),(1583,8929034874177625145458),(1584,8412584591307564245127),(1585,8412526042313250930856),(1586,9298280541963685331113),(1587,120409074057386),(1588,837749804301860927),(1589,837765747757408319),(1590,119859250413631),(1591,102816149790859),(1592,6936818041062713081990),(1593,103366643761291),(1594,846779546095444138),(1595,846779546095444141),(1596,133055739748507),(1597,9335169527061367193780),(1598,864790096045736000),(1599,58035339234529919429312576),(1600,70729023428980979902275750),(1601,105562915332160),(1602,481935191867367441),(1603,842264949606695046),(1604,102814606057614),(1605,864793943195304000),(1606,481935189854076945),(1607,99517547561103),(1608,50582501072910),(1609,101716571013289),(1610,153824246902122092289668271055942927532049),(1611,481935743770566670),(1612,986399381082292371),(1613,70729023284820156657164302),(1614,9150454358104169881752),(1615,1139543212648366256),(1616,1053944579802652841),(1617,1504261105521393678),(1618,9335142475223274987690),(1619,106115354804240),(1620,986406528444915883),(1621,1139516821147680944),(1622,37783396492967195084791825),(1623,23623041041),(1624,43985431674894),(1625,481935193276923918),(1626,96768768688143),(1627,1139547610761617589),(1628,9335174003719671251113),(1629,1139544862318485692),(1630,1139547610761887925),(1631,1558304301117038618),(1632,139104060145757),(1633,16617053857904990317674203731435069449),(1634,292768064330924057),(1635,9150422813659485626426),(1636,5973205051),(1637,1116976276444995638),(1638,117657945710681),(1639,1135035757280059467),(1640,1053925882802675799),(1641,1089954680358510679),(1642,1139516820946280621),(1643,96768768655499),(1644,128104850071694),(1645,4243161012903637917722),(1646,463919145969909782),(1647,6936818041062713122950),(1648,117660629778495),(1649,124528694319546960622256176),(1650,84122774093878),(1651,1504250109666402311),(1652,487343173733227458997909272437457986961414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457737,get4 s2457737 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457737 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x301c576807314ad 0x7cc137868e99d7 0x225a676c139026a 0x19f42d7836514be) (w 0x183c30a889d02ea 0xb8c16e85f90dde 0x1b437b859d19da 0x226c21c8ad90dba)) (q (w 0x62456686391132 0x20e4444857d0c7a 0x5443fb8a11111e 0x53440c81530fa6) (w 0x1d7435c86b10eae 0x25ec30d875313ae 0x1d841a7889305b2 0x332435689c50922))) (q (q (w 0xb8e27384de85bb 0x1a4c0628a1d05ba 0x100c61e81470d0e 0x20e4444807300ea) (w 0x3c35689f119ce 0x33ac1c9838d012e 0x1f4c21b8c6d023a 0xb641a7897b02a6)) (q (w 0x10d427242dd9992 0x184c44d44038796 0x2f42388639076a 0x5443fb8cc909ea) (w 0x53440c81530fa6 0xb644bd861b0ea6 0x1ab44f88407069e 0x4ec16d85fc876b)))) (q (q (q (w 0x23431e80e51132 0xf3c1f283e90312 0x1a1c34987610dba 0x284444788391112) (w 0x54c3e981510fee 0x1ae4355814d1032 0xb644bd861b0eba 0x27c4203834f1126)) (q (w 0x139c09a42db8d5a 0x12c04680e509b6 0x12441da82db00aa 0xb7420383cb0806) (w 0x33ac1c683931126 0x25c21b8c6d023a 0x5443fb89c51992 0x1ae4355814d1032))) (q (q (w 0x1f4c673861b0eba 0xd3c16c897b02a6 0x226a025c6ad13e2 0x99431c8069057a) (w 0x8d46308091112e 0xd41088037042a 0x224c0908c690336 0x3241c58393028e)) (q (w 0x3324248848f018a 0x223c41c88891122 0x20640a887f7138a 0x251c3ae86ab029a) (w 0x1f4c673861b0eaa 0x1ab44f8897b02a6 0xd3c434804b18d6 0xe741e4408d85b2))))) (q (q (q (q (w 0x24434089d1006e 0xaf41498069113a 0x130421c859d0aae 0x22642ed85dd1136) (w 0x225c21882650c72 0x8d41b28c610c7a 0x33240cd8211042a 0x20e4444889110d2)) (q (w 0x1f4c0a887f7111e 0xd3c0a6881902a6 0x1d5c34d875d0d56 0x25ec30d8755128e) (w 0x225a16dc2d9090a 0x2442c982210b72 0x39444e8a590d1e 0x27d42f6826f061e))) (q (q (w 0xfa42258139026a 0x1441bb86cb07ce 0x5443fb888f0afa 0x53440c81530fa6) (w 0x186c3ae86b90d56 0xf2c26282d912f6 0x2e44399871f080a 0x222441c86ad13e2)) (q (w 0x6bc2a540e5869e 0xc2c34780f1034a 0x4d409b806b010e 0xf3c36e84f5017a) (w 0x1d434380e5112a 0xe4c6038aed080a 0x48463482db1126 0x20e44448cc901f6)))) (q (q (q (w 0x5443fb893f111e 0x1ae4358814d1032 0x1f4c673861b0eba 0x1ab44f8897b02a6) (w 0x21a416c804b18d6 0x224a035c08d069e 0x51c1c980e305b6 0x544664806b19d6)) (q (w 0x54c3e98ce7090a 0x31ac35689f112f6 0xb641a788690096 0x18f4449406b811a) (w 0x111424988990726 0x3324046806b0192 0x5443fb86ad138a 0x1ae1a782d912f6))) (q (q (w 0x41457c855f09a1 0x3324035888d09de 0x20643a1888f1072 0x54c3e98ce7029a) (w 0x27c41a782d912f6 0x33a444c406b8d5a 0x24fc4e28c851796 0x1d5437a814d1032)) (q (w 0x2e443b1803d0c36 0x301c03a868b0d92 0x27c40a987d319ce 0x32441c88890d5a) (w 0x3324035838d15da 0xb644bd81510fee 0x14745c74087869e 0x31a416d88930ac6)))))) (q (q (q (q (q (w 0x15ac0288ceb0242 0x1c7c364808718da 0x1d40648b910d16 0x301c576848f0dea) (w 0xdcc1ba803d071a 0x339c0258c6b00d6 0x20e444488691992 0x1ab449f89c513e2)) (q (w 0x54c3e981510fee 0x25ec30d8755069e 0x262444b404b85b2 0xe3c37a85570ab6) (w 0x332401e894d074a 0x1f4c0a887f710d2 0x25ec30d875502a6 0xd3c025888b05b2))) (q (q (w 0x13e40f9895e807b 0x2e409a813309ea 0x12c5b7405181fa 0x1564538406b869e) (w 0x225c2ee806b1126 0x1a6c4348215046a 0x12c4bd861b0eae 0x30ca035c2d9069e)) (q (w 0x1524203805100ea 0x1c2c0c983e700da 0x86c34781750d8e 0x29d46298bb10c26) (w 0xaf42ac8953056e 0x190444d88931292 0x22246648a6f148a 0x24fc4f8888f1072)))) (q (q (q (w 0x1f4c0a887f70d5a 0x1ae40a6881902a6 0x251c3ab869b0eba 0xb644bd861b0eaa) (w 0xf41a7804b1116 0xfe44df8346807b 0x2e142f4817f0706 0x1465048c1314be)) (q (w 0x70c043c143041d 0x14746368585144a 0x19e42dc8895190a 0x1442ce89f5113a) (w 0x29bc52286411126 0x284450788910c7e 0x20640a987d30d5a 0x1240358369029a))) (q (q (w 0xb644bd804b1116 0xd3c434803d112e 0x12e28e8548807b 0xda2028c0090251) (w 0x54c4e4406b85ae 0xf41a782d912f6 0x23620e87ec807b 0x792072c41d0f95)) (q (w 0x24fc2a5412983f2 0x4d621a84dc8267 0x4a61068cd70251 0x84209bc37d0b91) (w 0x4ca0c9c0730316 0x14e459641338aae 0x179a10dc535070a 0x2482137c5370a72))))) (q (q (q (q (w 0x4dc2bc42b78726 0xaf60628aec826f 0x145c03d841d0fcd 0xb76030805a85b7) (w 0xe4c2ac8a230925 0xd3e20d8cdc868f 0xdd649085591269 0x22e078808b0275)) (q (w 0x77a1bbc0750d25 0x77e2ca859300ca 0x19f21cec077011d 0xfc2b6436186c2) (w 0xed627789b4874b 0xf262ca8c510b95 0xfa648e85591261 0x44201c013183d))) (q (q (w 0x10c6114822f18c2 0x318400880130df1 0x1c5a21bc22f0452 0x244c00680110026) (w 0x11c634d8c108897 0x2bb2260c3d109a5 0x184447744dd8716 0xf442c4456391d6)) (q (w 0x16be20e8cdc8ad7 0x2e6a2e4c1d918e9 0x10744a7461b8962 0xca41938c628d5b) (w 0x1bd62e286808d93 0x1c7e2e280f71705 0x2e6a4a6cb2b12a1 0x245a4a7c4b109f6)))) (q (q (q (w 0x245e489890f0c22 0x1c5c4dc861118bd 0x245c00680110026 0x254e0ec8594922f) (w 0x34008801302d9 0x4c0b349898a6a 0x28e11480a2936b 0x26fe49786111255)) (q (w 0x15c0f5c1eb15dd 0x1af4378405782c2 0x27262ab865e8de3 0x288e23c84770509) (w 0x289644c86111135 0x29c6164822f06d1 0x193a595cccb1115 0x326417d4b6f8ab2))) (q (q (w 0x7a40e44b8f824a 0x42c00386b69823 0x1ade08c84e08217 0x2f5a609cba10e21) (w 0x111c3434bd78306 0x31a62538bc898c3 0x1a9463d8bc10c65 0x31ae21489509783)) (q (w 0x29843be4c858962 0x2f040fe8c7a9933 0xf240fe85949993 0x4de09b83fa9997) (w 0x1bba674c43505c5 0x266c3774ceb963a 0x8bc5fd499b8a26 0x33be092805a99db))))))) (q (q (q (q (q (q (w 0xa5a678c1d919d9 0xcc417d4cf384a6 0x4400987f299eb 0x1fce402800d100a) (w 0x1c6256ecadd0cfd 0x241c0098011001a 0x33e60e78bfe99ef 0x33ee009800d02d1)) (q (w 0x10ba67ec1970419 0x33fe2f385eb0b86 0x30ea395c72b0031 0x48c0f1800f00ca) (w 0x11ec285872b0d3e 0x18dc31d867f029a 0x16e42e185df0cbe 0xda411d89ed0cfa))) (q (q (w 0x8ec3d989ed165e 0x2c4451c47b386d2 0xcec19e816702d2 0x2cbe1b2826e9473) (w 0x1ecc19e833b001a 0x28e459780109877 0x30ec3d9833d0676 0x28e459780129473)) (q (w 0x28e63d9833b067a 0x197a597c67515c5 0x1dc42b74c3b8976 0x197c1e18cfe8ee3) (w 0x340628e88f499ff 0x9043d98b2f19fd 0x1ece0a98a390aee 0x59c0b48b1115a9)))) (q (q (q (w 0x17140088013001a 0x1ecc16482c30a72 0x28e41b085e69473 0xd863d9865b0cae) (w 0x83232bc32d0cf9 0x2f223d9c18b0386 0x25b606784a512da 0x1fe451cc4b115a1)) (q (w 0x28e651c880c95ab 0x2cbe38a84ef1095 0x83a618c03d1861 0x33fe004802b03ca) (w 0x6760d9819d033e 0x52681cca31129 0x3437c40158022 0x341648180110026))) (q (q (w 0x2c0a62fc01318bd 0xf454e4d07807a 0xba402981cc953b 0x5a20e6c03d05ce) (w 0x30aa06cc0d901ba 0xf4448c40dd8882 0x30ae20484070726 0x2e7a684c2ab10c5)) (q (w 0xe4c2044d0b80fa 0x343e0cb82109a1b 0xd62688c4f30e15 0xc5c42942bb8576) (w 0x214e0ff8c74862f 0x1e72689c1c30b0d 0x13cc3884d159742 0x34543104d1789ee))))) (q (q (q (q (w 0x12b45854d1584da 0x344627b8d109617 0x1a5a68cc0210329 0x16b4157c2af054a) (w 0x16d61f785b49a37 0x161268ec19b1339 0x13ec4104d1f8ef2 0x3486180832b154a)) (q (w 0xfea691c0811339 0x341a692c99303f2 0x1a42693c59f1a3e 0x273a694c231045a) (w 0x18e44e74d2b8c6e 0xc2401e87bc9a5b 0x34c601e89549a5f 0x34ac4518d2f1171))) (q (q (w 0x34d620e87c09a67 0x52469bc82109f6 0x83a69cc07d0fb6 0xd2c5b181c3042a) (w 0x23ac129803d1a72 0x228c69782a90ffe 0x34ce69988b91116 0x15fe338857f09a1)) (q (w 0x32060cc8c8117f5 0x256a69cc4fb0f81 0x15ec6354d3b8af6 0x5443ff82b118d7) (w 0x34fe27888de9a7b 0x54c0a68d370fb5 0x34ce69988a3007a 0x27b269bc3b70bd5)))) (q (q (q (w 0x327a6a0c27704ea 0x2e142834d438ae6 0x33026a2c5c50d02 0xf042f54cc18b3a) (w 0x2e1c2f543c1878e 0x10846094d4797f2 0x352e5c289d09a93 0x255a6a6c02b17f1)) (q (w 0x13bc21f4d4f8af6 0x35462348624887f 0x197a6a9c6c70d1d 0xb9a6aac2cd0aee) (w 0x183c3da47b38f66 0xaa43de47b589be 0x222c0a487ff1aaf 0x3566451803d1172))) (q (q (w 0xf46adc21510c5 0x357e3ff82a91abb 0x183c3138d4f11d9 0x23bc451803d0cfe) (w 0x183c24b4d4f9a66 0x107402a84069ac3 0x83403981c305da 0x1a3c0c586870422)) (q (w 0x31c065821d1862 0x2bf454c86e70e5a 0x52c3ed868512e6 0xf442288e1119a) (w 0x23ac6b1c2530552 0x1ffc1548d5f1a9e 0xc14180888b0292 0x228c45c8d590606)))))) (q (q (q (q (q (w 0x356669886fa9a9f 0x228c10a8d5f984a 0x35966a788211172 0x1ef2546c03d1519) (w 0xf46b3c637139e 0x228c6a78821060e 0x2a4c0e64d699172 0x10d434785fd0d9e)) (q (w 0xd6426f82ab0542 0x1a743c880fb158e 0x2a7410e82170e06 0x94c4a18685162a) (w 0x53c3ed8d6911d6 0x222c01e884511c2 0x228c6a78821060e 0x1ecc6184d6b9172))) (q (q (w 0x1bac6b488eb04a6 0xaa41ac86fb0dc2 0x222c01e8d6b0ffe 0x228c6a78821060e) (w 0x19fa3d9cd651172 0x3ec56387930f6a 0x1ed601e8a9d137a 0x290a6a7c6270cfd)) (q (w 0x1a741ac8a8d0556 0x2b1c28a875d0e06 0x17a45c2840d13a2 0x3596273803d11c6) (w 0x1454214814f0fb5 0xd643ff8701134e 0x22e447689cf07ae 0x35a60e18b8c87af)))) (q (q (q (w 0x1a7411182e70fb6 0x290412986851286 0xf45684d6b807a 0x18e40ce865e9adb) (w 0x4a46b6857b0aea 0x2e1433985b90b8a 0x238c28384e70786 0x5243ff82a91aba)) (q (w 0x23bc45c87b31116 0x2b420cec8a31a66 0x29026b7c03d0af6 0x35ac18183051ac6) (w 0x23a46b781490ffe 0x1ffc1548d5d033a 0x22e444588a30292 0x1f6a0cec7b309ce))) (q (q (w 0xf44db8237083a 0x67441087b309ce 0x357610a88b91146 0x26dc6ae841b11d1) (w 0x20843d984e7007a 0x85445c88a3033a 0x33fc2a88bf8936f 0x16e42e281290bd6)) (q (w 0x269c28a8d65081a 0xf5c1ac88e90e02 0x34cc477888b007a 0x208418387b309ce) (w 0x26dc45c88a3033a 0x33fc6a343d7939e 0x35942dc85c50252 0xf46b588e90c72))))) (q (q (q (q (w 0x139c69988ef1116 0x26dc45183070f66 0x67441088b907ae 0x19fc3078d3c833b) (w 0xf5e3ed833b11da 0x10a4273803d0f81 0x1a441eb88e90fb6 0x23a41198229045e)) (q (w 0x23bc44588a3046a 0x32821ebc19d1a66 0x19fa3d9c1bd193e 0x26de19d836904fa) (w 0x6d42f5840d1a75 0xf433d84970252 0x4a669988ef1146 0x4a430786751299))) (q (q (w 0x23b40a888370af6 0x6744db833d0d22 0x4a64458d3311de 0x83432181971881) (w 0x171c1ed858f17f6 0x137c300867b07ee 0x1a4407d8ac709c2 0x1d7434e8a8c8c03)) (q (w 0x15ec4a489791456 0x54441b87db0ffe 0x222c30088ed02a6 0x23a419e833f0602) (w 0xf5c4db88a30252 0x4a60ce8d3311de 0x1ecc4748a7d18d5 0x54441b87db05aa)))) (q (q (q (w 0x26dc094836902a6 0x67469988ef1116 0x228a094c3d711da 0x6740a8857b1ada) (w 0x2f4a094c12909ce 0x8bc11486910676 0x180627787c087af 0x64414e494d807a)) (q (w 0x1a545fd80cb11ca 0xb9c08080fd0386 0x1c444758253151a 0x12bc25584f90c6e) (w 0x256c3e086ed135e 0x23844668b15137a 0x1f6c214803d108a 0x20840a881530ffe))) (q (q (w 0xcec19e833f0d22 0x4061b088e90602 0x24219fc63911c9 0x13e4098830b192a) (w 0x39c35384af0956 0x2c0c4ad87c10f6a 0x211447088cd15fa 0x23a42148821007a)) (q (w 0x353c475825306c2 0x1f6c34887ff03ce 0x5340a8829f0586 0x4041b4815314e2) (w 0x67409483d71116 0x2464518d3311de 0x54c3ed84290f81 0x139c1b088e9007a)))))))) (q (q (q (q (q (q (q (w 0x23bc0ce81290122 0x15ba048c8a31a66 0x39e2a4854d0756 0x17a41e183fd0711) (w 0x4a628f85488203 0x17f2048c09110e1 0x624098c5f91aa2 0x1a3c34b87050f3a)) (q (w 0x62430a85f8833b 0x17a21e1c76102ea 0x11ec08043d78b72 0x183405984d68203) (w 0x1a9e11b85e889af 0x12d2382c5770d21 0x166225ac6c10e82 0x10b23a0c1f503fa))) (q (q (w 0x52c410442b8856 0x19f23dac7db085b 0x8c43d949b784f6 0x26de13e89b68f67) (w 0x2f9253ec51d0bf9 0x2e146044ac799ae 0x11b43114bd38bd2 0x16da311c64f0ca6)) (q (w 0xf9c2db45098a12 0x2c543bb858887cf 0x625f2c51d0b6f 0x31544654c41967a) (w 0x31ae155881898ab 0x17ea64ac1cf07f5 0x75c08b4ca18882 0x34ce20e8514822f)))) (q (q (q (w 0xbec17f81f70691 0x2b6e56d892c9a77 0x34f61b5836f0929 0x1cc0c582110031) (w 0x15dc2f54d47842a 0x357610e835c9aa3 0x1bc41924d63854e 0x1bc6276866e864b)) (q (w 0x264a6b2c49d01f1 0x2bb26b5c1ff03f6 0x35b61c684a1082a 0x1faa5cfcb9f1189) (w 0x35be69985130946 0x35c641880e51765 0x13ec49a808d1765 0x1126b7cd6f1ae2))) (q (q (w 0x106c3f343c7878e 0x95c5c94d71883a 0x12943fd4d7389f6 0x73c115820e9aeb) (w 0x293411e87f68457 0x293455487fa847b 0x33ee0088cfa9553 0x257a62fc90f18bd)) (q (w 0x35de250849f09f2 0x1f4a37ac3350de9 0x1d326bcc7eb0556 0x2c223a6c0650b1e) (w 0x30a6bdcb5f1592 0x2d7a061c0a50906 0x1f725e2c41b178a 0x24ba6bec7ed09da))))) (q (q (q (q (w 0x1c426bfc82d063a 0x3e26c0c4f909ea 0x1a5c6c040d981b2 0x14cc297864c9b07) (w 0x1d141f184d09b0b 0x361e2758b150f82 0x526c4c3171a2d 0x20ba00ac00d0026)) (q (w 0xebc5d54d8b89f6 0x363e136866c9b1b 0x1a8a6c8c2531539 0x1ad408346a38d16) (w 0x1a3605081078d1a 0x133a35ac51b0a99 0x194a268c4d10eca 0x15323b2c2ab0946))) (q (q (w 0x97417d4d938726 0x365e19786909b2b 0x112a635cc6b1061 0x1a5a6ccc6db0556) (w 0x4c3874d9b8542 0x257a6cec011001a 0x367e4788849119e 0x216448488d712bd)) (q (w 0x179c0ff83fa9b43 0x36964cb881c9b47 0x28c215fc6e9057d 0x13bc40e44398872) (w 0x369e0fa8cfa8dd3 0xcf438f4da98376 0x248c1b089269b57 0xcec4c44dad9252)))) (q (q (q (w 0xcec3524daf867a 0x60c1234db18306 0x8ec1b44db382fe 0x44006884a9b6b) (w 0x16e42394db78026 0x36764858d9c88e7 0x36da6dcc3931235 0x12c44594db791e6)) (q (w 0x1fac25887c89b77 0x36f62898515083a 0x526dfccfb1749 0x12c449a40158fc2) (w 0x36ec3fc4dc19022 0x370e27d88309b77 0x145c28984ed0119 0x24bc27d882c9b8b))) (q (q (w 0x36f42768dc09b8f 0x204425288ee9b93 0x370e6e189349b97 0x25126e2cdc91b89) (w 0x372628985150836 0x23ea6e6c4a5100d 0x23fc42488f904ae 0x95e46788fd1046)) (q (w 0x36aa261c46f0985 0x16e40ef48498306 0x35f43838cae83bf 0x1fa2467cdbd1b8a) (w 0x12ac3884dab883a 0x36d26e7c421084a 0x344da4db5867a 0x2f6435249b58022)))))) (q (q (q (q (q (w 0x2e2e19e8b8a97b3 0x2e2a6e8c55912c9 0x3de19e85c101ee 0x9045c5c57307f5) (w 0x10942614dd382fa 0x2b444b387a10842 0x130e2ac895512b6 0x3132123c1fd048d)) (q (w 0x26fe4958923137e 0x2c7a6eac4291559 0x2c3c2df4dd78b3e 0x3921ecc38307b2) (w 0x18c2587c08d09f6 0x23a26eccdc109f6 0x20b26edc80b094a 0x239a6eec7cb0852))) (q (q (w 0x12944514cd199a2 0x12944104ddf8ff2 0xa0c0614de18fde 0xa0e01e82e88187) (w 0xb9a174c03d05d5 0xf435f42e7807a 0xd4601e835085d7 0x2f5a21bc903086d)) (q (w 0xd84424427b84f6 0x3de0c180f68d7f 0x2822424c34d1ac5 0x14bc1d2490384de) (w 0x1c7e0c1871e874b 0x7aa504c16115dd 0x14c45a641eb82c2 0x16d629885b495df)))) (q (q (q (w 0xbb2284c5310a11 0xd3468442ed807a 0x9460b18250969b 0xd7a39ac03d0e69) (w 0x6146a2435f807a 0x95e478825697af 0x402679c03d19e5 0xd0c5eb410184de)) (q (w 0xf665bb83d88687 0x34325ebc41d080d 0x17c3ad4d09883a 0x4ee05d813a9a8b) (w 0x246a219c37f0865 0x24e24dfc92d137e 0x287422f84750706 0x23645e588cc9273))) (q (q (w 0x13bc3e54d6386d6 0x7e467d4de38fba 0x36fe3a78dbe9bcb 0x228a6a2c00f1a89) (w 0x13c440d4de7998e 0xc9c62f4de9914a 0xe4c47a4deb8652 0x37be2498bc91bdb)) (q (w 0x23326f8c41f1a19 0x41447a4d3d9a7a 0x128c4514df39052 0x4de09b89029147) (w 0x23ba1e0c3c10089 0x6d45634df58946 0x37e613487ac9bef 0x112a3d3cb550f4d))))) (q (q (q (q (w 0x23a26fdc6910946 0x22ca6fec92d0946 0x13bc47e48a39146 0x13bc5e88b5e9bff) (w 0x62c0254bd1820a 0x380e032820e9c03 0x3432702c1690791 0x2fc07c4e078836)) (q (w 0x215446a8b54817f 0x13b459086f09c13 0x2c8627782f68de3 0x382e17f8cf518fd) (w 0x1c52706c07d02b9 0x181a38ac11b0222 0x1394270843509ce 0x38462778b5e9c1f))) (q (q (w 0x384e0b5816905fd 0x22ea70ac6e91175 0x304a70bc8c30982 0x2a74212846504ce) (w 0x10fc1ac8ad11b0e 0x13bc36c8105129a 0x1d2c4aa86fb060e 0x1faa21fc03d12e6)) (q (w 0x363c1ac44658296 0x46c08f8716953b 0x58c0b285fc9827 0x30360e18c0c9b1f) (w 0x357253ec44114f9 0x5244084d5d8572 0x386e0a4880c9c33 0x27a64aa86fb13d1)))) (q (q (q (w 0x387653381f703bd 0x9bc6a5c6791a95 0x388620e87d49c3f 0x20725f0c27917c1) (w 0x1f72711c8cb09f6 0x14742b54e25883a 0x231c45d88c31c4f 0x10e622284389c53)) (q (w 0x1d6a715c1d705fd 0x17923adc00f024e 0xe8a716c5370a72 0x115453f43b98772) (w 0x3c405e87109c5f 0x38262cf8e089c63 0xbfa000c0011891 0x5e47024c499952))) (q (q (w 0xc7430889b09c0b 0x2d4e5a9887e9c67 0x5c2702c16d1c09 0xc7455241718242) (w 0x38de05d80ec9c6b 0x3b407780bb1985 0x23a471a88ee9987 0x30c271ac82111ce)) (q (w 0x75c5ee4e398316 0x38f631b8ad29c77 0x29aa71fc2230fa9 0x221a720c1d91996) (w 0x32fc47f4e439552 0xf43984e459252 0x391e0a587d48e63 0x32fa724c2370fad))))))) (q (q (q (q (q (q (w 0x38460c4e4b8f06 0x38fe0a58e3e9c9b 0x300a3cfc3f90f3d 0x1d043cf4c0387f2) (w 0x106c47c479f87ea 0x39461e88ae89c9f 0x394e7218afd110d 0x2e7272ac5b91709)) (q (w 0x5fc1a24b9d86fa 0x25de4bb88c49caf 0x1d3a72cc23d06b9 0x2e2a72dc25d039e) (w 0x45c5e64b8b82fa 0x13403b868c979b 0x1d0c20384cd197e 0x107428a875113e2))) (q (q (w 0x396c17d404d87a2 0x8c4687468d85fa 0x397620d89229cb7 0x260c08a816905f1) (w 0x397208ac117179a 0x45e205840907a2 0x2dca5e6c15705a9 0xc0463a4e5d8222)) (q (w 0x27aa72fc359042a 0x35ea730c3fd07ea 0x397c1ae4e638aae 0x1a945ec8c9c9cbf) (w 0x31dc2944c9d865a 0x14a619689ed046a 0x31d412e822f0e9d 0xcb44ee81d9174a)))) (q (q (q (w 0x383670681469ccb 0x104c03a8077130d 0xe4c1e887210816 0x1cc10780188827) (w 0x39a639e84929ccf 0x67a735c22d0031 0x318a736c20f0056 0x83a737c2c90586)) (q (w 0x239a6a6c20d1a9a 0x2bc2615c3d11856 0xb0c5694af1846a 0x39ba738ccab065a) (w 0x73c655832d13ba 0x73c3484e739ce2 0x32ac65c8e710586 0x12bc3884e7191de))) (q (q (w 0xfbc2ed44ab8956 0x10843a887850a2a 0x103c275851487df 0x1a5c18b8a9c89d7) (w 0x17146004a9d9a2e 0x39d60d783a49803 0x39de16382c118bd 0x2262227c11f089d)) (q (w 0x3c16e4e798556 0x39ee0ec8a8485bb 0x1db273ecc0f0cfd 0x52c417476d8836) (w 0x3a060f786969cff 0xd741ac81a3062d 0x1ba60a586e89d07 0x38a2742c41d0fad))))) (q (q (q (q (w 0x23243bb81c31a9e 0x444251872705fa 0x20744e68721066e 0x13b4277841d1196) (w 0x15f41e8803d113e 0x27362738393098a 0x1ba64e686e90fad 0x270c247814f1ae9)) (q (w 0xf4437484cd0e8e 0x1ba45438e850726 0x273606788868dd3 0x133c3a187511a65) (w 0x3ec45c88c70882 0x129466d4d4f9176 0x353c3eb814f0ff6 0x22ec45c80fb118e))) (q (q (w 0x157c4e68d6c9a9f 0x22ec2528af9076a 0x227c42088bd0246 0x35d600b80fb007a) (w 0x35d66ba814f0ff5 0x3a1e09280af1439 0x2afa744c4410dd1 0x1c8c46149c7938e)) (q (w 0x227c26284410dd2 0x18444654e8b807a 0x31a430889c69d1b 0x2cf474588c09d1f) (w 0x3a1a748c6391176 0x46c00782ff03b2 0xf444f8b3d015a 0x231c2908e909d27)))) (q (q (q (w 0x46c1218637001e 0x3a4601e889f167a 0x1e844e28a470925 0x121450b860f0ca2) (w 0x2c8440e4e959192 0x3a544638e8f132e 0x3a444648e43094e 0x2cf412188bb0ff6)) (q (w 0xbec01e889f0236 0x2b405780d71d26 0x31401e889f0236 0x82c55c88c0932f) (w 0x27da747c8c31d12 0x31fa4fbc3d1148e 0x3a54462825d0462 0x232472184a7068e))) (q (q (w 0x291e31b89850052 0x27dc21a863d1182 0x3142768e8f118e 0xf444f82cf110e) (w 0x36c3fd88bb1186 0x3a3e59e89971376 0x1fec16780c5148d 0x2cf44cb89bb01b6)) (q (w 0x18f4460803d113e 0x3144fb8435148f 0x2ae24fbc8bb1186 0x23043a389c318d2) (w 0x231c2208e89099a 0x36c3fd80c513ee 0x22ec4cb89bb07a2 0xcc473e47479186)))))) (q (q (q (q (q (w 0x155466c800d1c16 0x148474488c11506 0xb3c59e88bf118e 0x27de01e889f1186) (w 0x291c46084350dd1 0x139c4fb88c30c7a 0xc474788cb0e8e 0x50445d89bb005e)) (q (w 0x2a0c0084747932e 0xbfc12e89f7950a 0x227c0eb88bf148f 0x2cf43a38c1d007a) (w 0x227c0a08997059e 0xe0c22f4747807a 0x12947078a1d07be 0x36c3fd80c5090a))) (q (q (w 0x5043a38c1d1376 0x265c59e803d113e 0x1f5c11b88c498d3 0x1d4428b841d0836) (w 0x129459889c50052 0x36c3fd8b3d110e 0x1d1c0a08a1d086a 0x27da014c9971376)) (q (w 0x75c523474783ae 0x2cf445f8c690052 0x227c0a08997059e 0x9740084029807a) (w 0x2a1401781670da6 0x1df45d482431506 0xb3c0a0802903b2 0xf444f88bf167a)))) (q (q (q (w 0x6b40f54029932e 0x2aec0a341eb863e 0x2f542c249978052 0x38324fbc59f1be2) (w 0x196432d832f01f2 0x31941fd83c118fa 0x1cc46589f7118a 0x2a403e87d70102)) (q (w 0x287422c88c70a3a 0x51c1678b3d00fe 0x227c46180290246 0xfdc2f34659807a) (w 0x352c2bb8b511332 0x17f4148854c8cb7 0x1c9c3948791155e 0x382c32d88c51be2))) (q (q (w 0x231c28e86430cb2 0x287421a845108b2 0x70c0e782051186 0x22fc17f82fb0486) (w 0x1fc167888700e6 0x230459e807d0fae 0x48c0a384851432 0xa46014803d113e)) (q (w 0x4fc0ff8679182d 0x28740ec8ba90b2a 0x97c05a8a5914fe 0x51c03f82cf0522) (w 0x227c0918029167a 0xf2c6484291807a 0x29fc272865989ce 0xb3c0398243016a))))) (q (q (q (q (w 0x51c59e807d0fae 0xa401e889f0246 0x28d4518465b9176 0x251c011838d051a) (w 0xf541e78c071c1e 0x145464884a30eaa 0x22f427384d5083a 0x221c03988b71082)) (q (w 0x230c03e87d7012e 0x116431c88c9118e 0x196c167807f143a 0xf444f8123028e) (w 0x22ec1488b3d0052 0x19b44d18406851b 0x2314308841f0b3e 0xfcc5b385e91196))) (q (q (w 0x2d444cc83cb07ee 0xc0431c88c9051a 0xbfc17d88c7040a 0x287405a845108b2) (w 0x1f5c148865b1186 0x2cf4167807f00fa 0x22ec091814700e6 0xa4242803d113e)) (q (w 0x27c43a8897c851b 0xa342628485080e 0x196e1e58291883a 0x90c4d1c1430ef9) (w 0x17f41258b3d0aa6 0x27de2f6851b14b2 0x227c2cd81d91679 0xf444f89f7007a)))) (q (q (q (w 0x230c3c8828d0882 0x196c148828d07a2 0x1b7c14585fa8523 0x12643498a350c26) (w 0x25f2145c3d3007a 0x1d4c14684c5090a 0xa2a148c41d0522 0x28444a38bcb071a)) (q (w 0x144c3a88755138a 0x13bc07f80cd15ee 0x128c40e8b2119b6 0x22f40a7814b0ff6) (w 0xa3422088b71082 0x230c643876a819b 0x29647448e8b0012 0xa401e889f1182))) (q (q (w 0x321a32dc5ed051a 0x322c0a346df8336 0x25f6014803d113e 0x1de42768aab0b0d) (w 0x385c40e87491a9e 0x51c07d811105e6 0xa4242803d113e 0xa3422085ed098a)) (q (w 0x230c1e881c31186 0x196c36f877d0426 0x1f5c148807310da 0xa401e889f019a) (w 0x12146a74291851a 0x20742f6828d098a 0x13bc01e889f0222 0xf444f8111103a))))))))) (q (q (q (q (q (q (q (q (w 0x1fc74549f7851a 0xa344608a590cb6 0x21b431c865b8bda 0x1ad2148c2911192) (w 0x230c3a88723127e 0x1f5c20e8c8d0a2a 0x44440e84ef1aea 0x131401e889f01f6)) (q (w 0x28640a38009051a 0x62c36f8c871182 0xf444f8029090a 0x13b42778da48d6b) (w 0x18dc4634a47807a 0x18f44604aab8522 0x227c35a877c9577 0x50c25f46b5807a))) (q (q (w 0x2cf40ec86b5059e 0x325a35ac03d113e 0xb3c3eb8b89148e 0xf444f807300fa) (w 0xa340148147167a 0x231c35a88c317ab 0xed440e4c698522 0xf444f80fb0222)) (q (w 0x1ad446183d118d2 0xa3455588c90946 0x2afa148c291118e 0x139c64b43b58c22) (w 0x3343eb828d0522 0x282c33c8348819b 0x96c09f83dd13d6 0x398460e89bb1752)))) (q (q (q (w 0x1cc06688c30486 0xa34262899712fa 0x231c01e889f0522 0x231c32d8ab9167a) (w 0x196e5ea80cd967a 0x76425f82cf028d 0x2cf4066865b1186 0xa6014803d113e)) (q (w 0x26b439084190825 0x35d437487490fae 0xa3442088bd197e 0x322c07d829109ce) (w 0x230c0148111103a 0x2aec01e889f0d6a 0x3344fb88c6819b 0x16f461b40298052))) (q (q (w 0x210c45c40cd8b2a 0x9dc3a3428d8052 0x50407088bf19be 0xf444f8e4d028a) (w 0xa4601488b9167a 0x22ec39183d11185 0x29644f383cb09ca 0x97c59e80b50c82)) (q (w 0xa445c8147059e 0x104e01e889f0522 0x1c8c5238c471c51 0x1c9c52987771176) (w 0x104c648840709ce 0x107432088c114b2 0x1f412f80b50fae 0x279c0a38073059e))))) (q (q (q (q (w 0xa445c8291167a 0x2e7a167c03d113e 0x323428087d70836 0x50c07d8b3d07a2) (w 0x22ec088881d05ea 0xf444f82cf0246 0x1c8c259877c8827 0x2cf44f384131186)) (q (w 0xb3c0a181230522 0xbea148c03d113e 0x22dc420804d148e 0xa4459e82431186) (w 0x227c0a587d70256 0x2a6c3eb42cf807a 0x90c461807300fa 0x312445d82cf103a))) (q (q (w 0xa445c8291167a 0xa32167c03d113e 0x227c16781471c56 0xa361488b3d007a) (w 0x23240e186371c51 0x231458688c11a16 0x1de43a887fb0c82 0x1d243a1814f0836)) (q (w 0xf4465f87d70a02 0x3ec59e857d191a 0x207427780291172 0xa3409188bb0222) (w 0x1c8a148c03d113e 0x48c14888c30a4e 0x22e459e828d023e 0xa601e889f0052)))) (q (q (q (w 0x2eea146c4410f85 0x1034202429180e6 0x104e22084d2859f 0x6220cce4910d9) (w 0x30f422f45bd83b2 0xfd61fa83dc8cb7 0x46008800d0805 0x100e16682c519f5)) (q (w 0x83235acbad15a5 0x84c00c46e99cda 0x265e11b801892fb 0x1960f180650eb5) (w 0x390a3adc9cd0ff5 0x7b428449cd847a 0x27ae118801083db 0x7824fbc2170d2d))) (q (q (w 0x8b4620406580ca 0x133a505c5e903c3 0x110424a4a478882 0x2ae62dc8c089557) (w 0x164e2c983f31659 0x1a0255dc22d18ed 0x1714533879f03ee 0x2c363c989bc8f3f)) (q (w 0x8544a14b2d8bf2 0x2f560ec8e5e973f 0x176a4b7c96f0bb9 0x1a6c4bf4c478446) (w 0x12524bfcb0310c6 0x2c743364c698e7a 0x30ae615840698ef 0x1622617cc2f1629)))))) (q (q (q (q (q (w 0x22e2643c16102ca 0x2f5400c4c979286 0x153c5b0869099bf 0x764694820d17f6) (w 0x2b0e5618b028a9f 0x365a5b0c4ed0a25 0x15cc2f54d4f8666 0x78c42f87749aeb)) (q (w 0xca41148c7490bf 0xb41d04d97839e 0xc9c1948690805b 0x31de2cf8c769b4b) (w 0x382e0ff81fd0b91 0x98a6e7cdcf0a29 0x7e463d4e0d816a 0x27412c4e298d6a))) (q (q (w 0xd6414a829b04d2 0x87c10c87030dce 0x211447088630d0a 0x127403d409d85b2) (w 0x23ac695809c84b3 0x22e467080911116 0x34ae6708954813b 0x1ba2721c7690791)) (q (w 0x5f456981fb1a5a 0x17340ec8e430306 0x34b64e7809110e2 0x197c51d8a931859) (w 0x5d41d78d10985b 0xd5418d85db0bb2 0x30b43078dd70cda 0x239c2cf89bd155e)))) (q (q (q (w 0x233442288e11a5a 0xaac4e7829f19c2 0x22e444582a1054e 0x23bc69587b10f0a) (w 0x1d4412c809d0bda 0x258c19f42599a56 0x7c45d08781126e 0xec41d48b090bba)) (q (w 0x13e420d8517096a 0x233442288e109ea 0x1e1415082ab19c2 0x34ac3a882590cc2) (w 0x22e444582a9013a 0x34ac3a88b5f139e 0xaa43ff81491042 0x1a6212cc8b91116))) (q (q (w 0x87c19289bd04d2 0x1bec1ac835d03de 0x2114470812b12aa 0x1c2a18dc66105b2) (w 0x145426784250876 0x2c543a284ef1b0e 0xbec07d812311be 0x26f44d782950496)) (q (w 0x7bc18a821f02ea 0x1d441ac835d0602 0x233442288e10df6 0x27412c831b1042) (w 0x2444458ce11172 0x1ed204ecce112aa 0x1bec4318adf0446 0x96404e88ef12aa))))) (q (q (q (q (w 0x2b8204ecce11172 0x13bc47788df065a 0x20dc30d425989f6 0x9e4317825911da) (w 0x53441086a50c1e 0x2e4a12cc1510ffe 0x23bc27d8aad1592 0x2764114869104b2)) (q (w 0x173416c8215045e 0x10a40a6882111ce 0x38f212cc1530fb6 0x29c41618691039e) (w 0x1d4c4eb844d11da 0x21c41b484fb1726 0x183c642431b8122 0x23bc73888ed193a))) (q (q (w 0x17341b4829f0636 0x1ffc0a6882111ce 0x9640a987db02a2 0x24444588710bda) (w 0x1ee44d38b928637 0xcb44778d2109f6 0x20843ed831b067f 0x274048814d02a6)) (q (w 0x2bd4521444d91ce 0x10a419f8369053e 0x54c41087ff0fb6 0x222c12c814d02a2) (w 0x23ac31e88e511ce 0x113412cc09110e2 0x2764043444d813a 0xf24304824305f2)))) (q (q (q (w 0x7642e682d91cca 0x274438844d1b2e 0x33c452c40878122 0x7641968da50792) (w 0x323c3be461b9b2e 0x17341e48bff0aa6 0xf2452c8d9703b2 0x186c0ec8ad31b2e)) (q (w 0x1734438844d010e 0x84a3dac09d0122 0x2ffc08f81431a3a 0xfd23dcc1d91752) (w 0x29742cd893789b2 0x1ed45f087b914b2 0x186c5d482f915a6 0x27422681d9010e))) (q (q (w 0x21e04888710b9a 0x27643488bff191d 0x1df46cb820d045e 0x24443882d903b2) (w 0x23aa04ec0870316 0x96218dc09d0636 0x96604e831b0bda 0x9e45e08a7119f5)) (q (w 0x1f6a18dc1cf0d4a 0xcac4108153067e 0x274473809104b2 0x23bc27d8e34813b) (w 0x147409842599042 0x18dc31c88eb11ca 0x1e740a482590cc2 0xa841448ba10ffe))))))) (q (q (q (q (q (q (w 0xd6c4e782a90556 0x2114470830106b2 0x22e404385cd1116 0x1e4c3d886fb0afa) (w 0xcfe04e8ce1137a 0x1a94472860f1899 0x11362be817d0c72 0x145230dc6451525)) (q (w 0xa2427388630ba6 0x1a442ce844d0d02 0x2b4c0e181cf0b0a 0x21c43885cd1116) (w 0x1e4c58187791172 0x2740488ce1137a 0x18bc352444d91d6 0x186c22647b58306))) (q (q (w 0x18dc2e6857d0f6a 0x360421087c0889b 0xc540ba86970e16 0x87c10c84a9095a) (w 0x273c5a68bc306b2 0x233442288e111da 0x27445c8ce11116 0x186e6e78ad08843)) (q (w 0x1ee621284af0a2d 0x1d4437d844d0841 0x2e4a210c42d067e 0x1f6c1118429152a) (w 0x1d4404e88b90842 0x375219fc33f0f0a 0x1ee454e44218446 0x3a0c10f82190c36)))) (q (q (q (w 0x5243ff82a91532 0xcfc47782590b3e 0x222c466884511c2 0x22e467080870b9a) (w 0x1d4437d857d013a 0x27467089550f62 0x2b4c1808c9684b3 0x2746708a510c6e)) (q (w 0x2440ec820d042a 0x96447380870316 0x1da4665433f90e2 0x2440ec820d0b9a) (w 0x96447380870316 0x1364391442d90e2 0x166c64c86791752 0xcfc3b481d90b2a))) (q (q (w 0x62c0488871085a 0xcfe12c88e7010e 0x854216cb4d1115 0x21c0c581d9041a) (w 0x964473833f11da 0x244438809d1172 0xcc44b5867c810f 0x9660ec8a66813b)) (q (w 0x190a19fc9b718f5 0x2e3c49c444d8c8a 0x2a842178b9d0246 0x25442ab860f0bd6) (w 0x1f6c66686ad083a 0x14a43ff8153029a 0xcfc2e183df053e 0x75c12c864506d2))))) (q (q (q (q (w 0x14a611a832d18ea 0x21c474842d1172 0x14a4474442d8122 0x2d3a294c091010e) (w 0x2df43dd461b835a 0x161420785f10e16 0x19f4273859d0f82 0x193c254860f0cfe)) (q (w 0x994585861b12ca 0x14f4466884511c2 0x1a1437387a10ea2 0x7bc1808b030ef2) (w 0x186e4aa86fb06b2 0x8442aa83b70059 0xb62b981991aea 0x73c016861b0d21))) (q (q (w 0x255437d8e5f0386 0x96447388eb1116 0x854048808711d2 0x273c45c8ce1085a) (w 0x2f4a1dbc6450a52 0xc040e185850b3a 0x1bec3bc83591cbe 0x239428e89551606)) (q (w 0x338445c89cf076e 0x191421682150a52 0x96447388eb11c6 0xede048808711d2) (w 0x167465b87050bcd 0x10b60e181cf0b0a 0x19d4294cc3b0ffd 0x324c2f382a90b86)))) (q (q (q (w 0x31d43748d4d1cbe 0x244471888b085a 0x1de44aa86fb1172 0x23a41b08ce11606) (w 0x177c294442d810e 0x32dc14f82a90b86 0x854694835d0c5e 0x14744aa86fb085a)) (q (w 0x238c445809111ca 0xd8445c8ce111ce 0x23b431c808711d2 0x2444758259076e) (w 0x28ea1dbc08711d2 0x273c517442d8a7a 0x177c63a83011b4a 0x21c47480910aae))) (q (q (w 0x29fa294c59d0c8a 0xf7412180b309b2 0xac5308277133a 0x178453589e318ea) (w 0x7642ca8c510b36 0x297408c87228167 0xc0418e8ba91042 0xd7437e89d70cda)) (q (w 0x8d467088b9139e 0x16542ce8645042a 0x21c474809103b2 0x14a405985ea89b3) (w 0x165426c8bfb0d22 0x23a40488c5903b2 0x214c1fd40b3810e 0x2d3445c44d98bce)))))) (q (q (q (q (q (w 0x23a44458215046a 0x1bfc72f4529810e 0x338445c89cf0c9e 0x2fec26c8da50aae) (w 0x23a4048852918ea 0x16a2f0c645010e 0x2cc2f0461b8236 0x25544b445e191de)) (q (w 0x19d63228ce1139e 0x50c0a086df0421 0x19d46d28d4105f6 0x2e2c1fd86910aae) (w 0x2cc2f081cf0a52 0x23a4048842d0ac6 0x2ce1db88ef010e 0x73c1fd85570ce9))) (q (q (w 0x21c474809103b2 0x1136059844c885b 0x197c25d8a990ffd 0x16545d6896b0bbe) (w 0x34a410a88e318a2 0x19d614480e68bc3 0xa9c18b85f90ee6 0x218c4a189610f26)) (q (w 0x239c28e8b03137a 0x1bf6472884511c2 0x85437e81d90bc1 0x25ca37ec8ed11d2) (w 0xf2c65846ff8e5a 0x17ac039859b081a 0x1ba46a6820f18ca 0x1a4a382c08711d2)))) (q (q (q (w 0x169c12a817507aa 0x16142fc8025031e 0x1e4c2a382650a92 0x155c34889610ef2) (w 0x14745f28b03137a 0x73c47383fb18ca 0x1bf438281c303b2 0x21144708ce11172)) (q (w 0x244475888b119a 0xedc477808711d2 0x113447680b311ca 0x39bc6d28368804b) (w 0x238c0ec81cf18ca 0x275c52d4255846a 0xf2c41084070e4e 0x166c195859d081a))) (q (q (w 0x29c457185eb00e6 0x1ba46a6820f18ca 0x23b4012823504aa 0x21c4748091089a) (w 0x9605983b711de 0x166c04983bd1829 0x319416485eb0cbe 0x9543748d4d041e)) (q (w 0x21c4748091046a 0x198c5c385e88127 0x2c0c3bc85850b3a 0x70c0ec88e70a3a) (w 0x21c47480910e0a 0x23b40498ce111ca 0x95630788ef0c22 0x250c3bc86650b09))))) (q (q (q (q (w 0x764473851d1606 0x16121dec8e50386 0xa9c332858300ae 0x2c0c43189430ef2) (w 0xef42f088e70a3a 0x338445c8255042a 0x184430c88ed0126 0x2cc47280250c1e)) (q (w 0x222c47083b711de 0x21c474809105b2 0x14a4476402591d6 0x26c46778d3e80af) (w 0x22e44e788210486 0x36946a7827719c2 0x158c02b8c750602 0x18e4476817f11de))) (q (q (w 0x21c4748a590a9e 0x244012852103b2 0x15c2dc809c80af 0x148452c854f03b2) (w 0x21c4748091004a 0x177c61d402590e2 0x29443178cb707fa 0x183c5a18d2280af)) (q (w 0x23b42bd89510127 0x84466b85eb081a 0x6f4163829f06c2 0xcb412083690366) (w 0x244012869110e2 0x21c2059c08711d2 0x24419682559576 0x1172163c08711d2)))) (q (q (q (w 0x16e40f18a171686 0x33d432b8aa100c2 0x2cc12e862b174a 0x23a41b0832d058e) (w 0x1860488025010e 0x974346845d142d 0x2b0a059cb4302fe 0x20468741e387a2)) (q (w 0x34a463a81d7133a 0x2d0c2dc80b30d22 0x2ce471867f0cfa 0x237c09185b309c5) (w 0x170c33983df03c6 0x239c0eb81c30b3a 0x18ac6948c7503b2 0x2cc3158d2917a6))) (q (q (w 0x3384048802511c6 0x18dc04388e900c2 0x359c01240b3804a 0x3384163c8b90602) (w 0xbe2030c0b300c2 0x21c2059c2fb0f5e 0xcd412a406180c2 0x24404388e900c2)) (q (w 0x5442bd8c5680c3 0x15dc41089550ea2 0x1844778da50656 0xb1c048808711d2) (w 0x23b441b86ac84ab 0x5442bb87db0ffe 0x9546708da502a6 0x21c47480911116)))))))) (q (q (q (q (q (q (w 0x18f409b42558aae 0x6f473782c783b2 0x8d44f68abb18ea 0x23a44718ce110e2) (w 0x1840488025010e 0x299462b43b784aa 0x2aec1638c74877b 0x23a403080250032)) (q (w 0xedc12a8091010e 0x3364049842c858f 0x9463a89ed03ae 0x23b412a809100c2) (w 0xb1c0de808711d2 0x24e012863710e2 0x218a12ac6370049 0x6411a88b9139e))) (q (q (w 0xedc049821504aa 0x23b2049c08711d2 0x8d445c8637169a 0x9404388e91116) (w 0x1f0212ac871042a 0x325426c42c789da 0x90c6378982876f 0x834107802b0c36)) (q (w 0x18404983b703b2 0x95404388e9004a 0x27b2012c09110e2 0x13ec4cd40618582) (w 0xcbc631408793a6 0x280c70b40938666 0xb0622084c084ab 0x1c421fec88d112a)))) (q (q (q (w 0x24e2216c49f0942 0x2c004863b0c6e 0x117637f8720889b 0x130637d87a115e5) (w 0x136620b84110e21 0x114e22a845304c5 0x1df4121802f1831 0x124a271c869005f)) (q (w 0x144c3a889c50726 0x180c4498aa109ce 0x9425280c50c7a 0x1fdc19682fb1c9a) (w 0x35045ec452999ca 0x36ca2a7c18310be 0x19f42a7802f0b72 0x1d9c1318c0f1956))) (q (q (w 0x2b42d485291c9a 0x16a4087832d05f6 0x43e0a88153028a 0x7741258c4d1129) (w 0x1bbc18082fd05f6 0x2914449889b144a 0x1214320863f0c76 0x138c50e45298d12)) (q (w 0xbdc248888d086a 0x5140628e4d004a 0x1d4c4eb8529138a 0x2fd462b87511422) (w 0x53440c84fb0fee 0x22640a8810f113a 0x124c1c98892828b 0x226c537863909c7))))) (q (q (q (q (w 0x51417d83011336 0x1d444e284fb018a 0x5443fb8bf518ae 0x227444c814d1032) (w 0x138c5224145821e 0x27140a285ed0c7a 0x43c44e8c570ea2 0x2fd40a68819018a)) (q (w 0x20ea087c1510fee 0x18fc07080df183a 0x307431e8984828b 0x129428b44e383ae) (w 0x145c4ea8bc88a53 0x33641df454f894a 0xefe31c85550bc6 0x271a2b1c03d12b5))) (q (q (w 0x27345f584930c1e 0x943fb889b1656 0x16ce73489728b37 0x12cc10645e18726) (w 0x178e22c8a1c8967 0x145c590841d0471 0x25ca11ccbc913aa 0x32457b828b8516)) (q (w 0x54440c87f709de 0x20e4444888f029a 0xe541c682390882 0x8044bd83588ce7) (w 0x1334273867f0602 0x2afc44e84990c1e 0x273406483b5146a 0x110441c888f0fee)))) (q (q (q (w 0xa2a064c8871136 0x13bc57c8af701fe 0x19cc06481491032 0xe341ca86391136) (w 0x251c53d8bcb1126 0x1c0c4e287431422 0x1d743a88755134e 0x110441c8889111e)) (q (w 0x107423140c98472 0x32606485170a26 0x22543918a5d1839 0x10744a68a87110a) (w 0x53c40c87d309de 0x224c52c87f70292 0x11040648baf17ea 0x196a064c5ed098a))) (q (q (w 0x48c27284e108ea 0x343444283cb00e6 0x17b44f88d31080a 0x225211cc393090a) (w 0x35412180211566 0x2abc04b80b5092a 0x1ca404089a11386 0xf2c672840513be)) (q (w 0x294c5a88c1d086a 0xe4c3fb85ed0246 0x2b2c28e871a81ab 0x25cc1118aaf0e5a) (w 0x22144bd8c25137a 0x1b04357876f01aa 0x145427384f91b02 0x107411c86fb0ea2)))))) (q (q (q (q (q (w 0x53c40c88870fa6 0x1fdc1c9814902a2 0x127c25084a31126 0x22244478baf17ea) (w 0x196206ac0c9111a 0x277c27284df00e6 0x90c36980ad016a 0x2a9a056c1231752)) (q (w 0x1a542ab87110c26 0x8241e783d50aaa 0xbfc5eb838b071a 0x10d405a8073091e) (w 0x148450e8097187a 0x339c05688951272 0x34c44428123183a 0x17b441c8889111e))) (q (q (w 0x226c4e289f1090a 0x1d4411c88930c72 0x223420e80d50a2e 0x35643af40ad8192) (w 0x24e211cc819007a 0x277c60e802f1d0e 0x273411c402f8246 0x4840f24239910e)) (q (w 0x51c5408d0b07ae 0x139c44b8215081a 0x1b644ad80c5113a 0x178458b8ad116ea) (w 0x25ec11c86391126 0x221c40c802f110a 0x53c0a9807d0296 0x223406a80ad0fa6)))) (q (q (q (w 0xbe24285ed0192 0x1fdc44383070575 0x2b601e814f02a6 0x1d7c10b821d177d) (w 0x1fdc0a88887184a 0x256c28a8bf51b02 0x2c2c05687d3083a 0xf469886fb0ea2)) (q (w 0x2b641c8889111e 0x70c44b8d0b0fa5 0x1d442c48b5f191a 0x32fc3a487430ef2) (w 0x13bc44a83d10a3a 0x2214091888d0e46 0x29bc44d8527015a 0x3ec00486411126))) (q (q (w 0xbc01280e1028e 0x10744ad40c98102 0x25ec3e98bf501ab 0x4440a6814b0fee) (w 0x51c06488190292 0xbc012808101c2 0x19f428e8c0c8193 0x96419b889505fa)) (q (w 0x283c698889d110a 0x25443a8860f144a 0x252420e88970a2e 0x1fdc4e687d317ea) (w 0x5240a6814b021a 0x29bc44d85270bda 0xbc01286411126 0x38bc446410d8192))))) (q (q (w 0x340a11cc4e709de 0xf2c53c888d0e46 0x14543a889f117ae 0x301403e87d30472) (w 0x51441d814700e6 0x2b44428bef183a 0x226c064810d1032 0xbc0128a6f0a4e)) (w 0x2f8bda 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(3,14794586003383372562438),(6,1026919682631073927),(8,8412526041763293757582),(9,1026919682631073939),(10,810742502202146832),(12,1425470),(18,1753174),(20,12885426239),(22,72846304045474636931391657),(23,11744993334),(30,516155),(31,13318999609771288756258),(36,14429921343),(37,13208386729564038815782),(38,264946977058527206178094809105),(40,981886983818403975),(43,5132066196709629925988871207002265),(44,124824321182498850242396171),(45,792729753094414482),(48,8892199941622327533721),(49,1053963273782313164),(50,73148646149317538956542123),(52,16616688715103144019930474951534026758),(53,9150454358653925695640),(55,138554572808366),(61,23623245912),(67,614082941629129016219057700893),(68,116009685147786),(69,386607293668238145668766643469147292467217),(70,138548129792081),(72,14362820694),(73,68915745429563624255717533),(78,1139540460647653546),(81,869297544769167533),(89,8633923006042299809964),(95,65288783476244755810246792),(97,134700644655253),(102,76170997623352613229904026),(106,5906087953),(108,534855083523260583858530238600),(110,111829918476942290041921591),(114,85771571306524),(115,891425031574052344718489354278),(121,12416393279),(123,9335169527061300125869),(128,1085489020795486384),(131,163425615864559321056148537350),(133,222849156487367540645478612998),(135,869297542755704886),(138,8965964399368870273158),(139,12323506033797517328398),(148,108211921663782136115421222),(152,921139219441970303187357696050),(153,1860114746121437222),(154,990912328102002771),(155,623996742093032377854448730280),(157,85837127663793350608363532),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(184,129207382007947),(186,14905419600110310195234),(187,92918531571846),(188,95117554827398),(189,99515601338502),(196,194620672491619),(201,96768767614991),(202,1324114368224616454),(206,4125806661722910743014263376384913609589063714),(207,126455112851590),(211,136355885252787),(228,19949416044135956002979846),(229,1342130966965354539),(230,94911671576630870917136428),(239,76473450479738993033724076),(240,132504037499053),(241,486447589735514154),(242,1053944578930204810),(245,2535561198090104987229576468078602),(246,307042983687456028022425321506),(256,851283140152090678),(261,37783396492986990186651673),(269,15772459226),(274,563009332955283485),(275,277328793864097631546246447120),(277,842269349196734606),(286,136349642924089),(289,1058448728716075162),(290,4103505916690493054526937070523963172245274690),(291,8855504605810728960144),(296,2028404386284037923462673126735878),(298,856727655831627952069055873050),(299,480520577804869152488502464714038332555327),(304,133053390684339),(305,133052988022930),(311,16175112368),(313,846779546699415615),(317,1139542662825058485),(320,1135041812513849533),(321,1414163272303001626),(323,14020088505352482938909),(326,4243165518152533000218),(328,1085463729074946063),(329,2535600816102142132265419658395682),(343,123617129618052973334986786),(345,1441187618846318617),(347,1135033558256771143),(350,680091928083693638),(351,2434136759790973803798492227059736),(352,12765664871794137030682),(355,68725584298046),(359,183632468197446),(360,138553096110173),(361,136352328261784),(363,136351858401432),(365,193530153795672),(366,96768768565387),(369,120410617364573),(371,1414163272303001642),(372,1414163272302936090),(373,219906621038646),(374,32438948806682),(379,4243165518152600313878),(395,123617277192009961460531234),(397,344405969339219948460769910626377151144107),(402,2515266397298923014271456770277404),(415,9335169527061367193785),(417,1139543208688459933),(419,36574175471422336863240214),(421,562985691509047338),(423,508963388647989270),(424,213859307085878),(431,8633778873259755880511),(432,139104932995265),(442,9298276032309361516649),(443,122406174359331217676034054),(445,14794739153262386675778),(460,100957333674372041076719688),(461,21542699096),(462,10035389090457605701639),(463,569517102982069618609310728327),(466,297137347494716228791800496162),(475,76171219020335034714685615),(476,128108541304966),(478,4612231011162810417181),(479,571996610170284746407102693518),(480,8892123369431062618246),(481,549957784193497929607120731413282958934050),(482,537330963343554408828233695367),(483,1049431081818857606),(484,9298240006267967209642),(491,1139543212648169648),(492,76171255918323485374070989),(499,13429788193594314154028),(500,9150675058121249792105),(503,226506979254320),(504,126034501605920164077453324),(506,121510666264714),(509,9298244509318241452204),(510,104580717454739866206519322),(513,9187505471138766872729),(521,12765664862997775466522),(524,1085473075191349264),(528,13577366650333239451665),(533,1085492868750647441),(534,15052993573043837698114),(536,8412584591307564245134),(537,14295900304),(539,8486371567602402451558),(540,19109680895795185690677187267669344262),(543,279804675381591002585202180125),(545,20106662772053658633991146711001088034),(548,12470404365078758055954),(549,1116991675178483832),(550,1121524964773806215),(551,129205167079563),(553,986406530055569587),(558,3948067152569081397310),(562,136349978918928),(568,1914160141344309296),(569,9335137998015349399721),(574,103366643761295),(587,1139544862318485724),(588,247615514018863101733507317766),(597,15052993573043099418649),(601,1022415533516382378),(602,2434136767347830231678982132613144),(603,1819510327235371014),(604,125903880405126),(605,1121521666105114777),(606,125359158403281),(607,1094477525197996179),(608,1020135437826175646525613916185),(609,2515318406800869481699317691990078),(616,7017998479299053705291418459914246),(619,9003105606939358675099),(620,15053052125886106181698),(621,120960977551507),(622,896264710197477398),(625,6899870498174692081803),(629,23623065677),(638,846853145309220565352855535686),(639,1139531116543705242),(640,409871551522119706),(643,1139536064882999453),(644,307042983687456028022492430370),(652,4169292949821113638926),(655,194621209395299),(656,16242262243),(657,8966180598543021719756),(658,15705358563),(659,1859799),(660,193519885615129),(671,136123914015001898205888760669593382567946),(679,4243161012353412309014),(687,247615514129579596624601300998),(689,5906235451),(693,1630361895557619754),(694,13282196222757367775272),(695,13282196226605859799080),(700,1117020816129196200),(701,136353804386393),(703,7708172341677700124820318760296474),(713,1062978719844090065),(715,71032804635589902595661994),(717,337598992569931775197338268410989280411670),(724,1139516821147566234),(727,463919145969434641),(729,396364600662540310),(730,307042076882487431396084695084),(731,481939041164967978),(734,129205167022142),(735,8929215044004330766538),(739,1080994218401956012),(740,1058449279075877039),(741,1135039063399170220),(752,463919145969762326),(753,8966171582542505992330),(763,13651153631026661310546),(768,50033148280861),(771,414379550068850710),(779,11806479223652350410805),(781,842269899086971035),(784,13724918087124272185396),(785,931043344219167655751412285492),(786,13724936103172250435636),(788,1139544312226996437),(792,1116978479696125980),(793,1117027414004367540),(794,1135041812513849524),(811,1139544861982597307),(812,121509658107918),(814,120410617757883),(826,59822521210098784730594229708680224808),(827,134706416558269),(834,3539006),(835,14351864145614343323654),(836,117657945956491),(837,14499438098204019736582),(839,14315123789751604543522),(840,963869287847886934),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,15532437764030356406310),(845,3481969),(846,3547451),(847,120409141239978),(848,14499591230488700059682),(849,9998432544218889142278),(850,9335151511563211866284),(851,1085497266528444561),(852,626471413208682846405227020459),(853,3547409),(854,544992733274775569),(856,3547417),(857,3186971),(858,1089974476467544234),(859,990912328102273181),(860,3547421),(861,14647165183078376472610),(862,14794739135668052885538),(863,1139543762806513837),(864,14499591248083033849922),(865,102816485294234),(866,1139516821147631770),(867,3186983),(868,68915893012529460567990440),(869,183624683593798),(871,3186987),(873,133053592002706),(875,3350827),(877,98967590600758),(878,14315123807345938333762),(879,8523238031402606968974),(880,3383607),(881,132505110683753),(883,3547447),(884,1035924683063902376),(885,3383611),(886,3416379),(887,14020088512500852293692),(888,563013731203350588),(889,3350845),(890,1139543211641364653),(891,128452353245149422426865676),(892,1035908187906162790),(895,2744382),(897,3547457),(899,1117012564556595289),(900,1630361895557636173),(901,14942313105852063088706),(902,1089951383434608754),(903,1080944184179867760),(904,15052993570294320398402),(906,842258351731556380),(907,1116972981198831736),(908,1053922586415644778),(909,55497419007053436558229601451265015874),(910,1089973925570625682),(911,9335169527061702738093),(912,12322906983029065572432),(913,8670987648018593210506),(914,1121528814205984976),(917,1523886),(918,3514703),(919,3187027),(920,1441220604597854264),(922,940939013525403965817992208413),(923,1540287703315832914),(924,1504264404861640778),(925,1053958323832209555),(926,3514711),(928,129206173704365),(929,3383643),(930,3416411),(931,68915671611061580860604555),(933,3514715),(934,15906463915),(935,1026919683100868776),(940,36574286084320138648584217),(941,864774697177841687),(943,11806208975238712459293),(946,13872496536164938293303),(947,8929070911222122234002),(948,2040035),(949,129204361674891),(950,62128313122830),(952,2434166482744992868098160277864488),(954,963854992854335627),(955,3416427),(956,3481963),(957,6604718089395242090630),(958,1058448728514674830),(959,1058452027854921882),(961,2842686),(964,864790096045735999),(965,481935743771099198),(967,1860050425496748082),(968,3416435),(969,3449203),(975,9335137998015013953709),(977,66196437098682903925309578),(978,11806479192865622130736),(979,2329668603827925542803029412029136331589442111276283396130),(982,2454431560583041301546289728946210),(985,9335137971074227364009),(986,9335174029561348718773),(987,96217066496016),(989,11437526296992653131814),(990,35738289143864),(991,7121285487298574753916),(992,6174670910),(993,414381199000584218),(994,2809918),(995,4612194984014522073136),(999,4464634531228745654297),(1017,810742502202212376),(1034,9335151511563212128460),(1053,80273610948662),(1055,837749804301860922),(1057,968379483135492160),(1059,103366643826845),(1060,1441187618577784849),(1061,981864992377716826),(1063,9335169527061703000269),(1067,4612194984016132833342),(1069,262474119589653374185372729350),(1073,35738289111088),(1075,1135006073687965820),(1105,1117010367815032890),(1127,12987642871351694524560),(1153,9150670557827942449320),(1163,76171477310752275358351477),(1179,121509659238538),(1180,73148646149317537614151818),(1181,183626025746502),(1182,1441220604597854256),(1183,3383655),(1184,1117019161626460249),(1185,35738289143856),(1186,1117024659184681049),(1187,3449209),(1189,1058470170803527855),(1190,50033148256285),(1191,4612231017757732479001),(1192,544999332492476472),(1193,1062978719843836079),(1194,3383358),(1195,544999332492329016),(1196,2891838),(1197,5906235454),(1198,1080990364070625361),(1199,2028448957264014187371642338213922),(1200,3481959),(1201,4243233078742872473638),(1202,544992735422562360),(1203,4464634545523806371902),(1205,134702725243050),(1206,34760011924705551545983001),(1207,508963937866727472),(1208,1080983767806247005),(1209,3506238),(1210,2547774),(1211,8855301932278463569979),(1212,193521630511121),(1213,12886425663),(1214,93469629595710),(1215,36574175408367542557196336),(1216,124523824041323385426788400),(1217,1094477525801844870),(1219,2028466291749516060052333485178886),(1220,124806650757288),(1221,8892375605098747134086),(1222,1062978716488294539),(1223,139104596893867),(1224,1139543212648366288),(1225,1121528814205984944),(1226,1139543212648317130),(1227,132503030603838),(1228,73148646153823890047664332),(1229,4612231017210393067580),(1231,1134987380043858044),(1233,1058448728514674843),(1234,1441187618913476656),(1235,3514721),(1236,2892097),(1237,21542699088),(1238,3481935),(1239,3449143),(1240,37783211921949166332772408),(1241,309521584070549411514892550173),(1242,1026919682631073959),(1244,1134987379708313724),(1245,864771402066083904),(1246,3440702),(1247,7505115550093248009750285254524978),(1248,16980418780),(1249,3449175),(1250,3383639),(1252,1121530462130864233),(1253,13208413754460270772294),(1254,136352327991353),(1256,1139536064883155144),(1257,136353803870262),(1258,2892119),(1259,3416445),(1261,596758433233301074223645048888),(1262,16980418748),(1263,120409073827982),(1264,102814740168794),(1265,1058448728581857446),(1266,96217603424395),(1267,102816082477195),(1268,76472675203001665288912952),(1269,72846193157824270782791822),(1270,1085473625686343855),(1271,37783101309053563637825553),(1272,3383631),(1273,2892111),(1274,563009332418404381),(1275,1012665177679242374300435759121),(1276,8929260079443331440723),(1277,1134992872366907451),(1278,562985691710357533),(1279,8486340029205837258813),(1280,8929061886975671803965),(1282,1139539913509396685),(1283,96218677297287),(1284,30225285546889652440727562),(1285,1085497266528583853),(1286,13872514559911175847992),(1287,3383659),(1288,3383667),(1289,37783396492987539472703513),(1290,76171219020309195453202601),(1292,1035945574924869696),(1293,103915594293383),(1294,1053962723422060682),(1295,4464634533977390506009),(1296,1116998822876577960),(1297,7859263338288086687922),(1299,96217603424391),(1300,14429339750),(1301,7651246166),(1302,102816753819802),(1304,2028448957264014187361744988487686),(1305,85837127803408787347546131),(1306,13872496542212319518776),(1307,1693419988129873945),(1308,8928908745346887942206),(1309,8053899350),(1310,9150639008432972570679),(1311,136905438937174),(1312,16711041110),(1313,8053997654),(1314,7651115062),(1315,12765664863547799822362),(1316,1135028616293875868),(1317,145657470096019569166547312004427082432546),(1318,1116976274834137143),(1319,76171218835662161023672476),(1320,1139547609687875765),(1321,120960977617083),(1322,1693419988129865753),(1323,10335928343),(1324,16242229475),(1326,129207784136843),(1327,1085497266260017296),(1328,129207784038539),(1329,11806461178467313967152),(1331,1139543212648317098),(1332,1139540462862344379),(1333,1058448728581857422),(1334,139102985822269),(1337,13651108582383788974135),(1338,1504258905759424519),(1339,3394597274163891191830),(1342,111829881547431942942285874),(1343,990912328639144083),(1344,1139531663749259406),(1345,842269349196808334),(1346,96218677321870),(1348,8633913992245169840270),(1349,80273879416966),(1350,11585073225236054728730),(1351,262473513392650549699564290058),(1352,1053969871657287846),(1353,65977879126102),(1355,139102985756733),(1356,35737819283481),(1357,481935189854003214),(1359,1612416766616289350),(1360,1139544860908855483),(1361,1657454966879428688),(1362,14020088508102268911676),(1364,1116998270905163831),(1365,12618090910408099020822),(1366,13577366650333239574576),(1367,3449191),(1368,7084252354570109820987),(1370,120410952851598),(1371,74962293209726508034818248),(1372,76473450479740094089068732),(1373,1085470876840091821),(1374,9335169526511208620205),(1375,13872496542762007986201),(1376,8634112159971199967296),(1378,3122240455364105195389349438561857214248787978),(1379,8633913992795529773222),(1382,120410617782426),(1383,4612231017210124419128),(1384,6174736446),(1385,1089974476467503274),(1386,6862873409089941520442),(1387,562999986703908926),(1388,84629271881429188815798289),(1389,9150521906047507890285),(1390,139104597278893),(1391,11806479192865823457309),(1392,120409141239986),(1393,1085497268139204777),(1394,184174372388944),(1395,508957341333929998),(1396,13356005721448725102666),(1397,1121528813870252208),(1398,396364601333694486),(1399,277331515939597768003812868140),(1400,1085481872359022697),(1402,4464621029225822355481),(1403,414381199403401290),(1404,414381199403401242),(1405,4243215057748501389374),(1406,279253966913945622),(1407,119859653066815),(1408,48383880937542),(1409,3473470),(1410,50582904193038),(1411,783709903885099031),(1412,202317723697256),(1413,23623311433),(1414,3039294),(1415,1134992877668769873),(1416,1085473624813813926),(1417,95667712876567),(1418,3407934),(1419,68725382823965),(1420,68725584363582),(1421,563009333223735356),(1422,3121214),(1423,563013732344234046),(1424,4243161012903637917718),(1425,1504261105521393734),(1426,837768498281513023),(1427,508966137426739217),(1428,23624032348),(1430,522480785270751282),(1431,8043483057952845250653),(1432,1540278906819895321),(1433,1139539913509036205),(1434,4464503913093844582425),(1435,138551351017535),(1436,4612194984016132931672),(1437,1697892797807820856),(1438,12886327359),(1439,11678195775),(1440,842269349062525062),(1442,106115422896285),(1443,409875950105501722),(1444,9335137998015014060236),(1445,1049465718582927530),(1446,66524816007216),(1448,120960977551547),(1449,1135040158682259573),(1450,2535581007851665260734022372622370),(1451,1878069771875745852),(1452,1657393389933256808),(1453,626472924366164552817562976456),(1454,76473745632148873740386504),(1455,23623245916),(1456,193522435842136),(1457,68723839295536),(1458,1139543212648267957),(1459,9335169527061367455956),(1460,103366643630131),(1461,1062978719844114637),(1462,16617114724943864953791974275622780938),(1463,13872496542763753201720),(1464,130306826453197),(1465,118209245298823),(1466,7584022590),(1467,1085496717980950733),(1468,113652604392412726822567977),(1469,96768768655505),(1471,105562780459024),(1472,132506990485703),(1473,1139544862318100653),(1474,132506990485680),(1476,1094478076094660755),(1477,9298244509318174343337),(1478,96768768688273),(1479,986399381686542483),(1480,1012735900393173226457181380626),(1481,193521630543889),(1482,846779544618852499),(1483,1121523865061097589),(1484,1589832798117167152),(1485,544999332760977464),(1486,121510666248348),(1487,97311141642300),(1488,123616834470152191827386402),(1489,13208413748962376736809),(1490,1139516821147631786),(1491,767558189680284468151704805398),(1492,1058449279075868826),(1493,297140974714950986839901093940),(1496,62129655578712),(1497,193522167373904),(1498,13355924648406880313355),(1499,14429831288),(1500,1855549574715605080),(1501,1085463729074946190),(1502,84628054112583101765001223),(1504,626472622208523650349258932396),(1505,4464621020978478563384),(1506,62129387044912),(1507,508963938403483665),(1508,12618090910408166268950),(1510,9150454357004926648477),(1511,71334298067585675395858449),(1512,508965587872342045),(1514,96722736381154319414050872),(1515,183623408033806),(1516,9335151511563211866289),(1517,120406792102030),(1518,1035924132972314758),(1519,8671005638774582501510),(1520,139102986346675),(1521,120960977617043),(1522,4243233078743140909098),(1523,1085463728604979342),(1524,103366643761309),(1526,1094478076094881962),(1527,102814740168758),(1528,1058470171877130378),(1529,62128313155598),(1531,139102986313901),(1532,128108541042822),(1533,1040428282691272873),(1534,869298644482064438),(1535,103366643761299),(1536,1139543210836074669),(1537,74962293182703810289180872),(1538,9597231158),(1539,48383209381902),(1540,9335115476167445512380),(1541,9335079442422691332250),(1543,134706416214162),(1544,19949416066653954139832326),(1545,1116995522328051832),(1547,9298023808193931870364),(1548,98416425255046),(1549,14020088509751536091181),(1550,1089973925906169995),(1551,788210208669253766),(1552,8892127876879786115216),(1553,981902926401323098),(1555,8929093429219252453522),(1556,9335151499467107565724),(1557,100953940049993600305070094),(1559,522480784197009458),(1560,11437499272096421175334),(1561,29922832695026112912244742),(1562,1085473625619234989),(1563,76171182131347188388020378),(1564,1090003058870067217),(1566,120410684416142),(1567,1089992620221554834),(1568,1573038),(1569,132502963167313),(1570,11585118260682304167978),(1571,13577312604387119996945),(1572,8080642281020952273050),(1573,8634058074443668545626),(1574,13651113095330943262770),(1575,1121528814205796553),(1576,129207784546474),(1577,1657386792259026961),(1578,9298140903427403153470),(1579,193522435817501),(1580,1085496717980590253),(1581,183626025746446),(1582,8929021365024385925136),(1583,1089970077414260850),(1584,963152110539021030930667094022),(1585,8412526042313250930856),(1586,9298280541963685331113),(1587,120409074057386),(1588,1932092074401251350),(1589,1116978473857392668),(1590,119859250413631),(1591,102816149790859),(1592,6936818041062713081990),(1593,103366643761291),(1594,846779546095444138),(1595,4612208498113751007292),(1596,133055739748507),(1597,9335169527061367193780),(1598,864790096045736000),(1599,58035339234529919429312576),(1600,70730683680984159992774825),(1601,105562915332160),(1602,4464634545520651739153),(1603,199018785882147),(1604,102814606057614),(1605,864793943195304000),(1606,481935189854076945),(1608,50582501072910),(1613,70729023284820156657164302),(1614,626472622282310626644432740504),(1615,1139543212648366256),(1616,13651113095329869389874),(1617,1504261105521393678),(1618,9335142475223274987690),(1619,106115354804240),(1620,986406528444915883),(1621,1139516821147680944),(1622,37783396492967195084791825),(1623,23623041041),(1625,481935193276923918),(1626,96768768688143),(1627,1139547610761617589),(1628,9335174003719671251113),(1629,1139544862318485692),(1630,1139547610761887925),(1631,1558304301117038618),(1632,139100838273117),(1633,25577393810344079191474197003519500690074068238353),(1634,292768064330924057),(1635,9150422813659485626426),(1636,626472622208523650349258932401),(1637,9298240006267967250602),(1638,117657945710681),(1639,1135035757280059467),(1640,1053959970750283865),(1641,1089954680358510679),(1642,1139516820946280621),(1644,128104850071694),(1645,4243161012903637917722),(1646,463919145969909782),(1647,11806974655895244881976),(1649,124528694319546960622256176),(1651,1504250109666402311),(1652,120406858768467),(1653,4612231017210392854588),(1654,1040437628540108969),(1656,8671010152272834715817),(1657,11437499272096421175318),(1658,1139513522210095258),(1659,1053941280395296874),(1660,846779546028318867),(1661,1026919682631098536),(1662,792729753094529159),(1663,70729023428980979902242951),(1664,8486484121854260568154),(1665,12323478933583933390862),(1666,1035926881885814886),(1667,3473467),(1668,1504258906229186574),(1669,132502896590993),(1670,1504258906229702670),(1672,14942425704639981224002),(1673,1630397080600928330),(1674,19940793260981850140194676532354359330),(1675,15053106169082238533698),(1676,1324114368224616471),(1677,8295815049477530046913680240992290),(1679,1914089222441812010),(1682,623997044324487282614945054891),(1683,4612194984015730008106),(1687,68723839295544),(1688,3383355),(1689,23623073809),(1690,6174523409),(1691,1085495067035623600),(1692,68724845953053),(1693,76169411027718040785748122),(1694,188030850195478),(1696,1085473625216540847),(1697,9335137998015349260457),(1698,73148092724462484783751307),(1699,34088149114895),(1700,18777373889420711876228171802628988962),(1701,76473450448211049077776560),(1702,1049465168827113642),(1704,1121528812326486185),(1705,10884029392041627942946),(1706,9187577559522083152025),(1707,292768064666525721),(1709,97311141642296),(1710,11806461178467313852433),(1711,35738087718941),(1712,1139543212648267893),(1713,12618662935181008764995),(1714,6789090952341407989849),(1716,96768768483371),(1717,1121528813870096557),(1718,5839069206),(1719,12987642871347533709399),(1720,16107307089),(1721,170161290366662387679477983088646499311633),(1722,1085494517749383337),(1723,16617236431784211581225751566692401181),(1724,1116971876787626000),(1725,62129655578716),(1726,1135026962529230864),(1727,9298239962829606625341),(1728,15052993575241854238749),(1729,2028471238975574080618283734941725),(1730,206716307021912),(1732,2535548816574497813508442351271970),(1733,1089956880120168541),(1734,2434178864865653283477311055216692),(1735,203417369329699),(1736,517946946456313882),(1737,1612345298024849446),(1738,1094478076094881946),(1739,106115422871725),(1740,9150395803062139101241),(1741,1012665177679264895597375979554),(1742,1080962878159519856),(1743,539769061058762446553242501160),(1744,594245071879327059109264850984),(1745,9298244509318241558704),(1747,1026919682966642856),(1748,1049464069583937707),(1749,133050571571281),(1750,8633945489401927565418),(1751,1139535513248047272),(1752,9335151511563211907253),(1753,1080963428250927248),(1754,1139543209829400749),(1755,981883686357368922),(1756,1080990361923018823),(1757,1116994972370542650),(1758,1585403418477985884),(1759,76472970675220451356410024),(1760,1135043455740772441),(1761,1135043456009175133),(1762,12987642871347265273947),(1763,1135039057962598493),(1764,1585403424383631452),(1765,1135024764043100249),(1766,1035911484024758359),(1768,4464621029226359275576),(1769,9298244509318174482601),(1771,4612208498113751253054),(1772,9298275991629310173273),(1773,1080981568514555993),(1774,1080949682140225564),(1775,963872585039945786),(1776,963856092365529116),(1777,981870490338172944),(1778,1067478468093370536),(1779,9150548933144977547322),(1780,8043618171438351753274),(1781,8929093430319905046642),(1782,1035947767103152199),(1783,103371644061172647422779414),(1784,12322934004626560786446),(1785,8486484144393913065499),(1786,1135024762164027481),(1787,70730757467960454830981289),(1788,20106703344296274342267210407799521314),(1789,9150548929847785488473),(1790,1117024663345430617),(1791,1117012562409136157),(1792,13208620921142909927527),(1793,914327493124669579),(1794,9298240006262598221958),(1795,1504264404861640718),(1796,579393721486876025016562384936),(1797,1067482316853862573),(1798,133055068405939),(1799,8080583716077814079510),(1800,193521630535709),(1801,842257802512646278),(1802,981890282352779328),(1804,138549002207256),(1805,133051443986456),(1806,76473450479738993235148974),(1807,9335137990317962666160),(1808,102264245723194),(1809,1135012669683376192),(1810,119856431841361),(1811,13355960682153648021546),(1812,626472622208289437329911087277),(1813,842270998598467723),(1814,16175112400),(1815,990912328974688403),(1816,555387347823282905212107462991795080863752),(1817,309521584070553915114519986205),(1819,84628054252211733247762454),(1820,11437733490063571353655),(1821,8486344543253510054022),(1822,1121499673859096746),(1823,6862895922688219889713),(1824,76171182131347188388061326),(1826,104581381609640741120475162),(1827,102265117949968),(1829,481935743770935322),(1831,131956025802833),(1832,13356005721448725102683),(1833,74960485050413645193166870),(1834,1139543212648112304),(1835,7084401006900166336668),(1836,11807033183448947212336),(1837,1085463728806281351),(1838,968376735967191175),(1839,96720965439677298989580344),(1841,128100688822364),(1843,96768432259087),(1845,132503030833214),(1847,75264044855604722401665196),(1849,76473745659151227903410351),(1850,297137347494716231541116469282),(1851,8929093428119875035250),(1852,1089937637928083513),(1853,1058448728514699406),(1855,133050638680092),(1856,123616354679158742884614178),(1858,105562780606528),(1859,8634062617628936134794),(1862,9298023770806375309376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457737 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166a056cae50e41 0x51c062810f015e 0x8040568c051912 0x76444a85e3111a) (w 0x46c25f825f1712 0x18fc31b89d3001e 0x226431e88930726 0x1c2064c02f148a)) (q (w 0x15e404a814b06fa 0x17ac41d8197004e 0x342c11b81d70422 0x106c3e988970456) (w 0x18f42068c05083a 0x32401788990c6e 0x110c28d872280e3 0x20641e884ef112a))) (q (q (w 0x223c0a381111602 0x274c44d88391112 0x224c1c9863f0c6e 0xbc52288990c7a) (w 0x20ec040888d00e2 0x2bb406289e70192 0xe4c31f863713a6 0x291444c863d1126)) (q (w 0x20ea04ac071005e 0x3244f389df0102 0x274c03882bd012a 0x224c1c9863f0c6e) (w 0xbc52288990c7a 0x13040c5813280e3 0x1fdc44382110bd6 0x225c0a78153046e)))) (q (q (q (w 0x301420e841b0fa6 0x18dc4e9889b081a 0x18f444983930c7e 0xf40178a451132) (w 0x22142b18071110a 0x18fc31b89d300e2 0x2c6a017c02f1132 0x184458f40718612)) (q (w 0x3266d98368812b 0x43618f83210d1d 0x227a087c27b1781 0x62099c8b30556) (w 0x90c00c4145967e 0x8ae51083688403 0x8e60be85c51205 0x2e9212cc25305d9))) (q (q (w 0x182429286570b1a 0x153a12fc63d0bfe 0x22943fc88b1019e 0xdc42c188d48517) (w 0x11bc31042bb86da 0x1ec418480710cda 0x1cec50e42bd92aa 0x2e52092c00f024a)) (q (w 0x12c452140ab8156 0x2bc05480f885db 0x12ec166863b08be 0x10e1bf837d0086) (w 0x197a166c33717d1 0x8c449543b5893a 0x117e19b88468887 0x2bd20eec1dd18e5))))) (q (q (q (q (w 0x11ec61444638836 0x138452484e488eb 0x40625e8100892b 0x2cb225dc22d0e9d) (w 0x12943e444bd8a3a 0x2b446748490897f 0x2aaa260c9bd1386 0x313447b458d8726)) (q (w 0x3134415459b91f6 0x184e1c18b5a8c13 0x166e2fd84410b35 0x328232dc2f711f1) (w 0x106c6ed46738c22 0x1abe20f84088d1b 0x1b660d98a2d19f5 0x129437ec0cf0925))) (q (q (w 0x73c73783688e0b 0x1df2390c20f0d92 0x1ca60a181410dbe 0x12942588bb710e1) (w 0x205a39dcb3f0fea 0x21ac07d811119b6 0xd8c1394749807a 0x231c53e88ba84e7)) (q (w 0x1ebe46188c11172 0x230c46084bd118d 0x1ee60918c48897b 0x144a3fbc1831949) (w 0x36c0bb47ff8946 0x51a41bc1471912 0x14e46f248398156 0x1c5608f87149077)))) (q (q (q (w 0x3a1a281c503109d 0xf43af4845801e 0x178e00785e28ebf 0x402423ce0b12a5) (w 0x38b455b410184de 0x214e4ee8c08909f 0x300a1ecca0507b1 0x584547485f86fa)) (q (w 0x1c601e807090d7 0x1d1a021c1810085 0x8c40164747823e 0x10e61b78438805b) (w 0x38a225ec0290979 0xc000488b866a 0xe0ec831a8003 0x217a18dc73b0031))) (q (q (w 0x9cc59e473b870a 0x217e0938d4484e7 0x394a3a3c07f0e8d 0x76406648e18052) (w 0x222e0c1888a819b 0x202bc2c500ad 0x36c5134001800a 0x2a8412f84d6800b)) (q (w 0x2e6a12fc32d05f6 0xcc44c442c58946 0x49c71544d7866a 0x25263078aa091c7) (w 0x306a4b4c2b11735 0x17d42b549858622 0x37b446f44d389a6 0x36fa2facc2b0812)))))) (q (q (q (q (q (w 0x27d246fc32d13ba 0x34e46f0499d8b3e 0x37c24d0c95b1b96 0x2c3c56849b78dfe) (w 0x166c4fc49c792b6 0x20022cdcc2f0f22 0x14542528dcb09da 0x39ea4e7c4850a2e)) (q (w 0x83a4e9c72314c2 0x36a42f249d99996 0x31442dd85930bd2 0x204452a889c8b27) (w 0x25646e445bb926a 0x45619b811493eb 0xcde62d89f316bd 0x316c4f9cccf11fd))) (q (q (w 0x7c3434a03925e 0x25fe111897e940b 0x24b2099c1331109 0x285e44b88c50556) (w 0x28963408aa306d1 0x24b2513c5931691 0xaac3984a2f96ea 0x17a40dd85e49493)) (q (w 0x29864f88b2294b7 0x23f4231c2b108c5 0x206c18e88b494cb 0x8c425d49fb93f6) (w 0x138461f84e48977 0x164410183be94df 0x16460c5897c877f 0x124444980cf100d)))) (q (q (q (w 0x106c462497d8e6e 0x29e620d88ae94e3 0x1c6a53dc2311aa1 0x101453ec3e506da) (w 0x1ec4ea8736950f 0x145c20a8d168e6f 0x7a44354a8f8a26 0x7a614182e700a6)) (q (w 0x2bf254ac38b091d 0x11043e74a9d818a 0x2a9e4a980189547 0x230c44a8a63124d) (w 0xf442cc892494c7 0x218c45d4aab8796 0x2c0c4d6840a9567 0x2b0e02f83f4956f))) (q (q (w 0x35d212ac78304a9 0x29b406e4ac98482 0x3763c886ed151a 0x311a565c2311a85) (w 0xac440c4ae5883e 0x3942778e2495e7 0x20c257acad112b6 0x2bcc3f7446588ca)) (q (w 0x40c07f8c1095e7 0x32fc2c38aad003e 0x1d0c507869b1646 0x2d7c3a8875713e2) (w 0x1f643f38d710b3e 0x1faa587c3d109f6 0x129425887db0c76 0x2c6e3e484fb15a2))))) (q (q (q (q (w 0x1d4458789f11945 0x1f9c6b88b5f17a2 0x54458d4b0f89f6 0x7c35180789637) (w 0x1d444f884071646 0x140428a810301fe 0x2e243db407987a2 0x17bc180820f0fd2)) (q (w 0x19ac33880fb0386 0x133465f85830b0e 0x1d4c3a18a0f13ae 0x27b2351c3d10ea2) (w 0x1b243ed87b78092 0x37142898a7b094a 0x10342f4859d0d46 0x8d40a887c900f2))) (q (q (w 0x2c6c01e87d10faa 0x19843e687d90fc2 0x392a03ccb0f09f6 0x1e45bf84f1020a) (w 0xa9c0c686988d47 0x18642b58a090392 0x18dc3f485f30bde 0x19bc08180ff0b4e)) (q (w 0x1ddc4eb8cbf0ce2 0x2c544de878b0e8a 0x2dfc27887df0fb2 0x1a8c03c87d7063a) (w 0x2e9c248418d8fa6 0x160a0e4c9c50dc2 0x152234cc3e307da 0xd620d2c1af034a)))) (q (q (q (w 0x164a351c8c91552 0x1474455459396ee 0x128c4ad47cd915a 0x230c1e88be48fa7) (w 0x230401480190e46 0x107c0f647db898a 0x2abc2c18ba307da 0x32cc30a86110eee)) (q (w 0x2c544de83d10a3a 0x1c8c3eb88c3097a 0x17b4420802900fa 0x1cc3ed88c1098a) (w 0xbfc1258019110e 0x320c00787db0386 0x18ec32085271192 0x2ada0f6c1470052))) (q (q (w 0x21b23edc0291432 0x260c12147df80fa 0x230c1e887da8fc3 0x2dac5a447db9176) (w 0xe5c518486d8b72 0x111c21d856b00a6 0x32fc2058699074e 0xf44651878b0a3a)) (q (w 0x1d2c5818779135a 0xc9c6ca439792e6 0x10ee1938bec874f 0x1fb21e3c1bf078d) (w 0x111e3ee87eb0ce6 0x104c47f89fd1045 0x166e2cd8b148ce7 0x28263eb89791189))))))) (q (q (q (q (q (q (w 0x1c23accccd0eb1 0x174e5b187c10ba6 0x2aa61218c171751 0x2dba55bc4010b0d) (w 0x183c1624b0f855e 0x2c7e32088289637 0xad415c864b0f4d 0x14442e78094856b)) (q (w 0x207215cc9550ea2 0x173c336831702b6 0x173440988251bba 0x9ac7404511835e) (w 0xf0a2e7c66d0bb6 0x167c2d6829304ce 0x345c68885110b9e 0x259c32681af0aca))) (q (q (w 0x184440f8813104a 0x1e843c28af309e6 0x26f43c989550f62 0xabe157881884cf) (w 0x345c5bc85cf0b5a 0x1ec413384ad0a1e 0x20944aa87850f42 0x99e308881f1026)) (q (w 0x209440d8311055d 0x2b3c41842af9026 0x1e845b78b1e8623 0xc44251882112aa) (w 0x99e418861104ce 0x159c14982690785 0x16b4308864f16de 0xabc16c832284d3)))) (q (q (q (w 0x1bcc13482b504d6 0x16b42d587110e16 0x2543c287b10f26 0x20944aa89bd19d6) (w 0x18446eb881f1026 0x12a425689550f42 0x2ee204ac2671062 0x99c04a89550572)) (q (w 0xf2204ac8310c22 0x1c5a133c1d9108e 0x230a134c0e101be 0x2cf2157c7e50446) (w 0xad6014834d005e 0xae6014834d005d 0x5d2188c40d0dc5 0x156c2ae87110c3e))) (q (q (w 0xac45a98a368647 0xf0e31d863f1102 0x2b1403485a50ded 0xac4328861d15b2) (w 0x2cfc1e187f48a23 0x14543aa894710d2 0xb440a987d1083a 0x9433084c5029a)) (q (w 0x148c43d43c3856a 0x1b437b859d0b4a 0x1404081898707c2 0xe3443f88790abe) (w 0x1c14598896d0726 0x1fd440b83c319ce 0x27144348875106a 0x14543a8875713e2))))) (q (q (q (q (w 0x54c16887d1083a 0x19842628b3f029a 0x5443fc438d856a 0x129406786068787) (w 0x22c422083c307c3 0x13b415a803d110a 0x148e1b286c88787 0x86c291872905f9)) (q (w 0x18f41e181d919e2 0xf0e1c682b5098a 0x10dc648807314d5 0x27e41ca843b0abe) (w 0x33c1f08d6d15da 0x1f8c403841d094a 0x24040ec815302a2 0x13141e188931156))) (q (q (w 0x13b41c682b5007a 0x24741588a0c886f 0x224c403891f1282 0x1d544a3863f0c82) (w 0x54c0a8863b1b8a 0x1fe22afc661056a 0x38844428151143e 0x22c4459861102a6)) (q (w 0x157c0124567807a 0xf0c0124437886e 0xf0e21b88510abe 0x159a21bc14d1035) (w 0x13b415a863b0c7e 0x377c0678a768abf 0x197a2b3c03d0ff2 0x5442b343c7878e)))) (q (q (q (w 0xf444284ed083a 0xf0c2af80250726 0xad401e8ca7056a 0x276421d8a588abf) (w 0x76453582350862 0x29640a187e08863 0x10c403f80810e46 0xf0c29e855f0436)) (q (w 0xe3415a8661098a 0xf0e31c86e88437 0x157e0fb8d6b1a99 0x2b440d841d0319) (w 0x15c4455814d02a6 0x22b42ab8b39115e 0x13b415a80250436 0x12401e80f31bbe))) (q (q (w 0x7e41488c9a831b 0xa4611485e702a6 0x2b42b3c6391155 0x63414888af0836) (w 0x9459284ed1bbe 0xb2402480f30586 0xf410d88ad071a 0x18ec01240ad856a)) (q (w 0x22140a8828b031b 0xad4262841b0c6e 0x368c4f64291807a 0x198414888af046a) (w 0xad410d838d007a 0xb743ba4291815a 0x5440f2805d0c76 0x27b42bb86e90abe)))))) (q (q (q (q (q (w 0x35ea02ec2350ae2 0x22bc2cf814d1bd2 0x2b4148855700ba 0x22b41c682b5098a) (w 0x89202ec03d0436 0x544180881b1b76 0x2b601e8369029a 0x22b42cf805d056a)) (q (w 0x2e4a148c03d0436 0x1e344d3814d1bd2 0x8cc3ea841f155a 0xad42628291042a) (w 0xf410d88ad071a 0xac42ab86ac8523 0x16743fc85e70abf 0x54c05681510faa))) (q (q (w 0xe3414888af046a 0x17445982b5110a 0x269c69940ad807a 0x54c3d48de90faa) (w 0xfec2ab8653029a 0xa4614f8661046a 0x22ac105863d1161 0xb5c14888af068e)) (q (w 0x33c6f3829f098a 0x12401288850ff2 0xe3410d803d1166 0x2b402e82b501e6) (w 0xec2b48e3080bb 0x1b5c35d84ab055a 0x28c2056c52f0da2 0x3c403a80c7017a)))) (q (q (q (w 0xec2b4808f01de 0xdda047c52f0002 0x38246618519018e 0x16b40ba85ab0002) (w 0x40c03a80588417 0x31c349806907a6 0x5d410580bd01da 0x1d442978001011e)) (q (w 0x99405681cb0d56 0x2024117822919ee 0x235441587e502a2 0x16ac10d889510aa) (w 0x16b45e2875d0d62 0x2ab401e838d0bb6 0xb4428a87570d36 0x35c410a84c5029a))) (q (q (w 0xad433081530b9a 0x24944b6818c80b3 0x225415889270c6e 0x1a6c55681511012) (w 0x53416885150eae 0x17346b88215098a 0xad410d866102a6 0x2b631d892680d3)) (q (w 0x16405ec4b119a2 0x1a6c556880900d2 0x86c10a85150eae 0x13140a682d102a2) (w 0x19840a985cd1ae2 0x7ac0834059856a 0x19c400f804f0142 0x321c15d85870bb6))))) (q (q (q (q (w 0x2c8c6518cbf099a 0x1d0c507869b13ae 0x1d443ab875313e2 0x534168821b007a) (w 0x54c2e68d71098a 0xf4429782b50cc2 0x1a65af804f8b3e 0xb440a8821b017a)) (q (w 0x131415a8661029a 0xb442cf8d7a820f 0xad433084c5029a 0x54410d80bd0397) (w 0x72a083c107056a 0x86c4048515009e 0x13140a682d102a2 0x19840a985cd1ae2))) (q (q (w 0x32c5de404f856a 0xb4403440cb8d0e 0x131415a8661029a 0x2840818a0480d3) (w 0x14045808ae715ee 0x188403b8c6083d7 0x1c441d58565022e 0x1e7429785cd08d2)) (q (w 0x3fc09680ca822f 0xf341e98117168e 0x6b4347869703d6 0x2c9c3358321063e) (w 0x41c2e68d71044a 0x215444a852f009e 0x27c43ae86b111aa 0x2e4c3a989d70ea2)))) (q (q (q (w 0x1a40a987e51056 0x19840a682d10436 0xe72065c4c5056a 0xecc2b640398072) (w 0x1bc407883230c3a 0x1a3c08682a30176 0x1a1c34986950ede 0x2d52078c52f0d16)) (q (w 0xc7c075843d0766 0x28cc05c80c7099e 0x2254027810701fe 0x1ae435888d510aa) (w 0x2e4c3a887430eba 0x1a40a987e51056 0x19840a682d10436 0x2e606584c5056a))) (q (q (w 0x3ae1e981030a01 0x225408380b901e1 0x16b435888d510aa 0x32c2e880390b56) (w 0xb445c9875d0d56 0x3ac02787e5098a 0x86c0a680691056 0x19840a985cd1ae2)) (q (w 0xab40474039856a 0x32c2d585d10072 0x2e4c3ae86ab0d62 0x215446a882b0fca) (w 0xb4410d8069112a 0x17346b884c5029a 0x41c15a866102a6 0x2ec0454039809e)))))))) (q (q (q (q (q (q (q (w 0x31c343868f021a 0x2462000c001158a 0x28cc3438a750c72 0x1a3c49383690602) (w 0x414f82a30562 0x88435886b913e2 0x1d743a885ad0b56 0x2e4c5d880eb178a)) (q (w 0x2354482882b0fca 0xe40e5889510aa 0x35c402c804f020e 0xb440a9821b0b9a) (w 0x131415a8661029a 0x249c63285228003 0x241c14f82b113da 0x148c3db4039846a))) (q (q (w 0x249c0678c65004a 0x8d401c86ad158a 0x241448387e51246 0x994008404f82a6) (w 0xfec2d38c3319b2 0x70c0e785870ad6 0x198411a826f041e 0x17410d838d056a)) (q (w 0xa8c71b405987a2 0x8942d3868f14ae 0x1a1c02c8909021a 0x1cc00f80fb01fe) (w 0x13c5918ca3197e 0xb4410d838d01d6 0x42628661029a 0x1d0c4f8875d0d62)))) (q (q (q (w 0x1745b08751141e 0x1e43f24069856a 0x1e615a81530436 0x1cc00f8a3300b1) (w 0x2254681810d1646 0x1a41a8888f112e 0x1d4435c89f1141e 0x86c1a98b610eba)) (q (w 0x1314330814d05a2 0x1e420e80eb0002 0x138c1344059856a 0x3ec21a849b0c76) (w 0x32fc266838b00e6 0x2f41e88b231946 0x127425884a5004a 0x1d443a189f102a2))) (q (q (w 0x43409d40698a2a 0x7c2d886870d1e 0x2c0464886f701fe 0xde41e6806d0a02) (w 0x1ae43ab80eb00b2 0x107403485150eba 0x13140a682d100f2 0xad41c6821b00ba)) (q (w 0x15ac42a40598cc2 0x2352045c16102ca 0x164047c36b1646 0x1d444f88a0f0116) (w 0x86c03c841d0a2a 0xad4330814d05a2 0x1344154059898a 0x136409881f0f96))))) (q (q (q (q (w 0xbac52b82ad01dd 0x7c07d80ff000e 0x2c8c6518cbf00e6 0x1cc390400782de) (w 0x1ab41e689271922 0x248c01c804f046a 0xd4c0038895120e 0x3ac01d816f0342)) (q (w 0x1ac401e8153009a 0x1d443a189f10eba 0x534168841d0a2a 0x1d444f8808f098a) (w 0x16420e851500d2 0xe3401e804d00f2 0x53416881530436 0x131415a866100ba))) (q (q (w 0x33341de40398002 0x27b4407829f0092 0xfec66c85230e42 0x8d4039820f039e) (w 0x1f2440587ef1536 0xe3401c88051012 0x5440a9814d0436 0x415a866100ba)) (q (w 0x28c1e182d48073 0xfec0c1817d039e 0xec003404f8cc2 0x295c3b785110ade) (w 0x3ec07f83ab0d16 0x2c8c034807300ee 0x202c1e88a9b191a 0xd4c46b8923112e)))) (q (q (q (w 0x14bc0008151071a 0x1ac43ab80eb0072 0x251c3a189f10eba 0x1d44507808b0eaa) (w 0x13403c841d0a2a 0x534168803d02a6 0xad402e84c50cc2 0x8d402740078436)) (q (w 0x54410d838d000e 0xe42ab82b500ba 0x148c0308c62800f 0x7dc5a5403984de) (w 0x1363ce82bc8077 0x16141a58ba10be2 0x341c3bc859f188a 0xc2463b86850d3a))) (q (q (w 0x2e84026404f807a 0x36342ec404d807a 0x16141a5804f0be2 0x341c3bc869b188a) (w 0x31dc23786850d3a 0x1c41f5803d0612 0xebc52540598b3e 0x176415383eb00b2)) (q (w 0x341c34d87a50f8e 0x31dc23786850e06 0x167c038803d0612 0x123c320809080b3) (w 0x124a034c73d0bde 0x112434984090036 0x17f457484c70142 0xec42ad891f00d2)))))) (q (q (q (q (q (w 0x236c43087110756 0x25cc39e872d1222 0x2c543c88d070ef2 0xf41848c7708de) (w 0x22cc0e3859f00e2 0x14741d2401b8e66 0x175400d83730e12 0x2e840388d070ef2)) (q (w 0x5d4459859f009a 0x244410f88610432 0x6c26c88568037 0x2e840268253151a) (w 0x236c4308059009e 0x11bc342869d1222 0x1c401e830918ee 0x6e45989270b3e))) (q (q (w 0x1c0c00d82a10e61 0x6e459803d0d0a 0x1a4c011841d0811 0x236c43082a102ea) (w 0x352011c89b1222 0x23240a8880f01d2 0xa740d5809b0046 0x834733818b052a)) (q (w 0x1a14373889b042a 0x22cc01e8b03135a 0x22cc01e89748047 0xa8c156853e809f) (w 0xa5414e8151101e 0x244446d8861009e 0xb9449381c5038e 0x62c459803d1136)))) (q (q (q (w 0xac03f8717012e 0x22040e1820d041e 0x1a6c2738a248057 0x267458187c1126a) (w 0xd9c1b2892d0852 0x534418802b046a 0x220449388b3007a 0x1fac1198b8c8057)) (q (w 0xae44081c30056 0x854027c03d1285 0x22cc17087eb1ad2 0x16601588c91102) (w 0x232402c8023009d 0x22040e381c30056 0xb841728927038a 0x5942c240239166))) (q (q (w 0x66c503402b82c2 0x13c08f816c809f 0x33c46f58bff05fa 0x1661338a5903b2) (w 0x1a6463834d1131 0x24944758cd313dd 0x1fa41218ca909f6 0x20bc0a8815300de)) (q (w 0x447d8069168a 0xc0417f85cd1266 0x1de01e88b105f6 0xbec03b832d00d1) (w 0x21fa03bc03d1162 0x243c17780690006 0x1dc01e88b10b9a 0x20403f870c80f3))))) (q (q (q (q (w 0x1e42d480688117 0x24e203cc03d1162 0x287405a871d1952 0x1a443f8059183a) (w 0x1e4499800111f6 0xf445885cd00ee 0x85423887568003 0x14041b48b931556)) (q (w 0x20bc3f488fb09de 0x5340a981231ae2 0xbd407d85cd0d6a 0x401e88b105e2) (w 0x7645d2407780d2 0x323400389251266 0x48c41787e911f6 0x1a40a6815310fe))) (q (q (w 0x22c400080fb00ee 0x32344924001807a 0x48c0a188fb14d6 0x20bc01e88b101f6) (w 0x8d40a987e9029a 0x1de000892b10fe 0x2874475843507c1 0x1c27d88fb0f72)) (q (w 0x1dc12186c51266 0x2034417823518de 0x22640a8814d10fe 0x4495803d1162) (w 0x1dc034407980d2 0x1de0678cdc80d3 0xb4475857b123a 0x148462f80491cde)))) (q (q (q (w 0xbbc0ec81cf13da 0x1e46a08235121e 0x22c46d58151101a 0xd344638153007a) (w 0x23e000892b1132 0x324447d83cb0cb9 0x24cc039800709f6 0x1fa404785a9041e)) (q (w 0x5340a98e0d105e 0xd3446382351a82 0x24ac01e88b11132 0x21fc03480790002) (w 0x28e46698a428003 0x2472034c00115a2 0x128c49840798c72 0x1054388408f9456))) (q (q (w 0x12ac568895b09d2 0x26e4b989a709d6 0x28e1c984a30925 0x137c1e584e71609) (w 0x1d9444c40b989ca 0xec432587708177 0x255467140c7835e 0x88c21480010f82)) (q (w 0x3a62738a968197 0x231c065c3010195 0x53c49587e902a2 0x1a2452e89e481d7) (w 0x245ee86410aa6 0x3c603f81db0ed6 0x28040a580cb0fd1 0x85466288988197))))))) (q (q (q (q (q (q (w 0x203443f8001041e 0x7645d4814301d6 0x24ac180887f0196 0x48c30088fa8197) (w 0x3fe43f80011752 0x1a43c280e90bb5 0x854074c00112aa 0x10a443f80eb041e)) (q (w 0x231c0a987e91256 0xf2c5f941078196 0x23ac0678cd31c1e 0x253447d80b908aa) (w 0x41c039808b0286 0xc0443f80ff1162 0x20bc44c80eb101a 0x1fa44958429029a))) (q (q (w 0x22e06588c702a6 0x1a411084af1b05 0x236442e80e901aa 0xc2c4068001121a) (w 0x76421488b1061e 0x1fa40a6882f0116 0x3ac06588c702a6 0x3082045c87f1256)) (q (w 0x3162065c21117ce 0x13ec55240e98aa6 0x167435340eb9266 0x34e4338840d1b56) (w 0x1ec4075892b09f6 0x21fc000892512aa 0x5cc5d540eb9266 0x103c23684b115de)))) (q (q (q (w 0x315c3378671082a 0x13ec3a887b10a2a 0x20bc00088d912aa 0x106c69c40ff901a) (w 0x53c6d58d38820f 0xc4c000810701fe 0x129c37e40ff905e 0x3ac2be80fe821b)) (q (w 0x24cc458882f0626 0x3fe0ec896a81d7 0x317c2918cd501d5 0x45e1b1887f121e) (w 0x1ba2096cd4b092d 0x395455c413b83ee 0x24c42588e1a82df 0x2e1442985e882e7))) (q (q (w 0x71e0be8df6835f 0x1fda0e5c3e90bb9 0x122c20441db839e 0x317411a8c3883d7) (w 0x24aa105c87f118e 0x106c0f5421b8bd6 0x334c17641eb96ea 0x256c0a48221901a)) (q (w 0x43e084ef105e 0x1c443078b0e8523 0x16742d185a10cf6 0x128c25685d7148a) (w 0x236442e893107d2 0x1e144de8947121a 0x1f0423584e712aa 0xaf648e800112b6))))) (q (q (q (q (w 0x23e29e8639011d 0xf2c2df837f0c25 0xaf4520863b0e72 0x26b4487808f123a) (w 0x1f04273895b1606 0xa4447d85cd0002 0x5246694291924a 0x34e4417895b1482)) (q (w 0x24cc170c001057b 0x34e441781730522 0x44ad82911266 0x5d418688b08523) (w 0x19b418081ef0b92 0x243442e81ad0ba2 0x1e449842e590fe 0x93434b82930aba))) (q (q (w 0x16444c88b1039a 0x19a42d68943118e 0x243446c885d0bb6 0x1bb44aa878510fe) (w 0x15f42e68001162a 0xb8449842939266 0x1ec414982e50c8e 0xa444ad846b12aa)) (q (w 0x236468886d51a2e 0x24cc48680010f82 0x22c412681cc85c3 0x15f443f80591132) (w 0x1ef4150889880b3 0x2c543768059118e 0x152403c40598002 0x1a5c5bc81a31262)))) (q (q (q (w 0x19a40f8866300b2 0x147c17085d70bba 0x344468b87610daa 0x251c48688d910ba) (w 0x25543c289bd155e 0x15f42e680010f82 0x24c202cc9330522 0x16425684a1147e)) (q (w 0x290a02cc00112b6 0x28aa03cc4ad0942 0x23645208931048a 0x44aa8785121a) (w 0x1ce20e6c6610afa 0xa8434b842d07ca 0x250c3de8219043e 0x26b448688d910ba))) (q (q (w 0x226431c891d1606 0x1e40e684a31262 0x44ad87c108d6 0x8840a888c70116) (w 0x256c2e6829100b2 0x195424b40598002 0x5244174079993e 0x24c403c89331a72)) (q (w 0x139c4ad8cd30946 0x16449580010f82 0x2f5439888b08117 0x736155887f0002) (w 0x29140e68157118d 0x290449884b1101a 0x255437d8d39105e 0x736045800112b6)))))) (q (q (q (q (q (w 0x6f424180d914cd 0x6fc4c68b670a4e 0x88432080790af2 0x327c2dc8e55092e) (w 0x22c47581cd1266 0x139c4ad849d10fe 0x16449580010f82 0x71c19d811680f3)) (q (w 0x21fc65589ed02ae 0xd64536864e8117 0x155c04588c70556 0x37e43dd408b8002) (w 0x16142c3854107ca 0x22c416f87ba81b3 0x70c1068c750316 0x19fc307864f01b2))) (q (q (w 0x2d341ac830103de 0x21fc46c885d0556 0x1bec4de89af128e 0x4581877912aa) (w 0x54446340d989ce 0x22c2f3859d01b2 0x255437d89bd128e 0x24943e0846b09ce)) (q (w 0x203402c892b00f2 0x22e000895b0962 0x231c06c8a9706b1 0x2af4045829f1cee) (w 0x1bec0478a29148a 0x1f0423584e712aa 0x24ac03c892510fe 0x203425188eb00b2)))) (q (q (q (w 0x44ad89310962 0x152c31689c880b3 0xf2c201818b0b7e 0x101410782111502) (w 0x11741c9807311f6 0x18ec48e8cd31a1a 0x243c02c808f1482 0x2c0c4d689bd155e)) (q (w 0x1f04273895b093a 0x1e4492887f0002 0x1e62b88d2480b3 0x402c82bd1265) (w 0x36615587bc8117 0x22c0b94117862e 0x1644998d39105e 0x291202cc00112b6))) (q (q (w 0x16410a808b969a 0x5ce000895b0946 0x8d4495808f0395 0x21fc4988173118e) (w 0x44ad89550f0a 0x2492047c059042a 0x1b3c4998293155a 0x167436e8711197a)) (q (w 0x17742ed83ef0762 0x8a4117892b18be 0x21fc48688d9046a 0x11ac27389550f0a) (w 0x854000895b0f82 0x317a0b9c08f00b2 0x167431785db0886 0x24cc3408bf70cfe))))) (q (q (q (q (w 0x128444c82a71b12 0x243446c885d1482 0xc0410a84e710fe 0x5cc463894310c6) (w 0x1f0402c8215011e 0x44aa878512b6 0x55421187e880b3 0x22641538317085a)) (q (w 0x236442e80691482 0xc744178863121a 0x143c00089331286 0x128c045406980b2) (w 0x2492034c0691262 0xf2c5d482fd1a26 0x139c33486b70232 0x1a458c8ad111f6))) (q (q (w 0xc7449e882f1162 0x255437d887f1266 0x250c1808b030ef2 0x106c49540698002) (w 0x294462f8a7b0117 0x2262047c40d10fe 0x7e471e4119969a 0x24c4528808f0d02)) (q (w 0x1a44a183010232 0x1640008ad109ce 0x226454c8e1a80d3 0x250c0348a01011f) (w 0x10b452040698002 0x20bc18c8697081e 0x2d341538931011e 0x243446c885d1132)))) (q (q (q (w 0x218c4a1826b00b2 0x1ba2034c0690002 0x70c55b408f8412 0x24742a5808f041e) (w 0x1de443f81b50aa2 0x155c2f4859d1606 0x2abc20d892b0bd6 0x1642068001137a)) (q (w 0x152c05d8a2a811f 0x8340e185870802 0x1de44a3887f011e 0x24942f4859d1606) (w 0x24ac2f5855707ae 0x26f455789310836 0x85402c840d0002 0x9c44af408f80d2))) (q (q (w 0x193c0f783ad0952 0x26f44a3835912ca 0xf8c73c89550df6 0x68c10681c30b0e) (w 0x24942ab808f0316 0x17a41eb85eb0b3a 0x2174498841b1256 0x1de443f890d11b2)) (q (w 0x16420680011606 0x36aa047c069042a 0x152c0c5821100fa 0x1ba40e185870802) (w 0x2bac2ce8925123a 0x21fc53d85e907ae 0x2c0c3bc89bd155e 0x85402c840d0002))))))))) (q (q (q (q (q (q (q (q (w 0x86a05dc0590116 0x23c05d85570baa 0x1a410a8059081a 0x24741c98a40811f) (w 0x1034034821515d6 0x62c5bd40bb80b2 0x155c6d580bb0a96 0x2abc57585eb123a)) (q (w 0x1642068001137a 0x2ee43f8069042a 0x344438584a915a1 0x85c213842302ea) (w 0x255437d86171aba 0xaac56f8e7e8233 0x1fa44aa86fb1132 0x24cc05d89310232))) (q (q (w 0x402c8069011e 0x22c42e88d9121a 0x54c3f4406980b2 0x3aa047c069118e) (w 0x39bc4f685230672 0x17a46a681f91076 0x24ac2f58a7b15d6 0x243c330808f0852)) (q (w 0x164105840d10fe 0x22a047c069118e 0x164047893306c2 0x2592045c069118e) (w 0x18414f880d0962 0x171462f833b06d2 0x22c498887f0002 0x82c2f585570bd2)))) (q (q (q (w 0x1642068069118e 0x5646c58a3880c3 0x1a4463800102b6 0x184499808b1262) (w 0x16420d892b1b56 0x403e8cd88003 0x36ac20d892b0bd6 0x1a4105840d10fe)) (q (w 0x5bc1eb400180b2 0x186074820c80b3 0x182034c5df0aa9 0x3532030c1d1045a) (w 0x170c427408b8bbe 0x41440e408f86fa 0x204400388008177 0x3ae1898cea81d3))) (q (q (w 0x208cc61118ed 0x1ac1fd41558c7e 0x2c8a0adc2351b46 0x1474728416f8dfe) (w 0x6d631e800082e7 0xb545e086410059 0x20020dfc5211116 0x2b843f781cb991a)) (q (w 0x9e417d80fb029a 0x736196880917b2 0x16742738b991725 0x76407f809d1542) (w 0x202c10a8429039a 0x8bc46f82330f92 0x200204ec2350452 0x1d440918743148e))))) (q (q (q (q (w 0x3ec3e480011726 0x1f2457081ca839b 0x1fbc07d85c91012 0x9f4550813d02a6) (w 0x2741b48a2d04ea 0x12432141cb865a 0x14742c28777162a 0x70c0e581bf100e)) (q (w 0xcfc35a88090b3a 0x2741b485c91ce6 0x1b1204ec32d0002 0x72e0a180811306) (w 0xbd446f862b04bd 0xcb44ee86d90366 0x7440e5821083a3 0xda46cb8c7503ae))) (q (q (w 0x18ac35441cb865a 0x8bc11488df0876 0x74619681cb046a 0x2ea452e89371295) (w 0x2ea2105caa1065a 0x268a10dc32d023e 0x296410d816b0336 0x76417c8bff0416)) (q (w 0x74419686a51752 0x33c26e421b846a 0x11c0178c1f006a 0x2742bd8b9d0443) (w 0x54409181410236 0x4f601281d1027a 0x46c04e857b0441 0x940e881510282)))) (q (q (q (w 0x4f453485c706fa 0x75c31782331ae2 0xbec4b58203040a 0x3fc11a832d04f2) (w 0x3fe11788df0436 0x46c108819b183d 0x75c0df8a2d0286 0x1ad40ec86610f7e)) (q (w 0x74407f83691ce6 0x3fc7398643065a 0x3fe0e881db03a2 0x1d9c00581530ef5) (w 0x7d41b481d30d8a 0x4f607f87f7065a 0x21f4439896d0399 0x35c401288690002))) (q (q (w 0x1afc07f81530246 0xda463d82cb09ce 0x60c196813d03ea 0x4f63fb81f914d2) (w 0x263c0fa862700d5 0x3fc0a2406b865a 0x7f4301867c828b 0x51403582f91956)) (q (w 0xb52035c32d027a 0x1ac0be81830c6e 0x302035c13d028a 0xa12052c481014a) (w 0x11ec32f40c18586 0x30a465c81b70376 0x2b8405280c111be 0x296196814d05f6)))))) (q (q (q (q (q (w 0x163c32f865d08e9 0x383465c81b70376 0x195c0a688df15a6 0x3061b0832d0d4a) (w 0x9d46558153048d 0x195c05280c102fe 0x3c3bd40a586c2 0x30660782f50016)) (q (w 0x2e7431c839f02d1 0x113c08d81430282 0x30417d80b315c2 0x32e40d881b902a6) (w 0x29431788df15a6 0x1ac07f832d029a 0x1d2400c40a58c6e 0x2b8409ec8730636))) (q (q (w 0x3fc17d8001004a 0x8fc060832d0c6e 0x294446f8ad31972 0xcb431b80a51542) (w 0x32aa052c06b01fe 0xcb456986b51b66 0x18ac12e825e8183 0x202c06788968363)) (q (w 0x10745898cdc8377 0x6fe43c81530fa2 0x6fa0e6c4e71291 0x3fc01281d18af6) (w 0x9e435241d3814a 0x29ba059c0b31782 0x21a20edc123171e 0xe2c54841f981fe)))) (q (q (q (w 0x2a8c0e682f683fb 0x21ca0e6c8311046 0x7360a681cd1642 0x7343f78b211001) (w 0x7e407f8025029a 0x6c400080a50af6 0x1942c78656839b 0x2b8434f81db04f2)) (q (w 0x3fc19681b1039a 0x7f457641b180d6 0x350c1b4840d0366 0x237c1208ac90ae6) (w 0x1ac19680250362 0x2c1c052857b03a6 0x6c60fc80ff004a 0x6ce4bc8de30a25))) (q (q (w 0x7364d3851312e2 0x4f6196813d05f5 0x7f60dd89710cb5 0x1fc43f7810310b5) (w 0x2be42fe80d301a2 0x11045e48d631662 0x42bd802510e6 0x200452a88fc8437)) (q (w 0x2a8430785fb0882 0x1d444e2821b09ce 0x15f40e9853d0366 0xcb407f806b0166) (w 0x54c0e687950f52 0x15ec00081fd03f2 0x92c01281b1014a 0x3fc012814d027a))))) (q (q (q (q (w 0x69c33e413d8002 0x2b840ed84ff0b1e 0x2cc060813d0246 0x29403580ff065a) (w 0x74c31e81b102a6 0x2c43018c0e80d7 0x1ae0a2806a814b 0x2c60c183291c79)) (q (w 0x36d2059c48d0049 0xd840c1817d179a 0x3fe12882e68183 0x1ed209ec6370001) (w 0x139c06e41458676 0x69e4b688fe81bb 0x34320d9c5ff0001 0x244c3a341cd9ae2))) (q (q (w 0x32cc47e41d38d86 0x2a1422541db924e 0x74c4c180811436 0x74e17f86c305fa) (w 0x7e617e800b0da6 0x86e0fc8bff0e2d 0x24b41cb84bb1969 0x244446d81730cc6)) (q (w 0x1e4c2fc891310c2 0xf442c1824b137a 0x5ce58187790a3a 0x1ef40398c891399) (w 0x19ec46484e7072e 0x16740b989350b52 0x244446d83d10b06 0x7e438b825b10c2)))) (q (q (q (w 0x2c0c3bc821b0602 0x247c28e85f90c1e 0x26f43c981d30002 0x287447e41738496) (w 0x1c5c05a892702e6 0x19c449a417383f2 0x23b471784e70cf2 0x39ec039840b0726)) (q (w 0xf2c2ce81ff0896 0x5cc4a5872312a6 0x25cc4aa872d0f62 0x96c0e98a59123e) (w 0x86c18081f90e2e 0x28742ce895282e7 0x1d4c47e89d70ce2 0x370c49a8dbd000e))) (q (q (w 0x54c195832d02a2 0xc040b9834d0052 0x1c5c05a889b0436 0x5ce0fc81d314b2) (w 0x244c0b986c30e8d 0xcd4225417385fe 0x23220e9c6c305fa 0x5cc6788bfb173e)) (q (w 0x7e60ec82fd0602 0xbf422581fb0965 0x7fe0ec86c305fe 0x86e464834d1135) (w 0x5cc0ff8cf103f2 0x1f40a341f983b2 0x112c0fc80cc83ff 0x74e0ec86c303a6))))))) (q (q (q (q (q (q (w 0xc0444d834d1285 0x85467888c905fa 0x7640e9817317f6 0x7e60408c1283a7) (w 0x370c1f041d383a6 0x10d422a88ed00d6 0x203c54d88fd143a 0x226c0a681511062)) (q (w 0x1fac10d892700e6 0x1fc03e81f90e2e 0x2b6a10dc1d30102 0x76c0f1840d083e) (w 0x249c570822191fa 0x8861108926847f 0x70c11f80b5143a 0x33ec1988d6e847f))) (q (q (w 0x14844e6802d0292 0x116447686430f7a 0x24b41108a1d0f72 0x25544a187510446) (w 0x81411f830105de 0x244c03981c3039e 0x1c5c0e981f90436 0x1f43f5807f0102)) (q (w 0x2d463342219192 0x10740ed423f943a 0x86c0398221047e 0x20438b81d303f2) (w 0x88603e87eb00fe 0x54422a806b1341 0x10740ed8a1d029a 0x7e438b87eb0442)))) (q (q (q (w 0x1cc040807f00fa 0x24e20edc21b03a6 0x46446241f990be 0x22d210dc8cb1186) (w 0x2d5c393405d80ba 0x337a110cca30b3e 0xa840f442418df6 0x20d5c1ab04a6)) (q (w 0x183400041e984ba 0x9362f68632848f 0x2128c5ed0c69 0x17b4290425d9306) (w 0x9c6302800084bf 0x1182131c5ed04c5 0x17b422d42858bda 0xa4e22c80008523))) (q (q (w 0x215ec4570001 0x17b432142c38c16 0x9862f6826085c3 0x2d9a172c5ed14b1) (w 0x18a400042eb8bda 0xbc62f6899885db 0x307217ac5ed184d 0x17b4140430b8bda)) (q (w 0xc362f686768503 0x218bc5ed18f1 0x17b43b3431f9712 0xc8e2f6871e8643) (w 0x31ea19cc5ed122d 0x17b45e0433f8bda 0xd4e2f68cc886a3 0x3da12bc5ed04ad))))) (q (q (q (q (w 0x17b435f40f78bda 0xdce2f689be86cf 0x140a1bbc5ed07b1 0x17b403243798bda) (w 0xe362f6893880cb 0xa2a1cbc5ed15a5 0x178c000428b8bda 0xe2f68002873b)) (q (w 0x1eba021c5ed0085 0x17b425e439f8bda 0xece2f6871c874b 0x29ba1dec5ed0fed) (w 0x17b412a43c38bda 0x45608a800084ab 0x166a1d3c3a70001 0x1f8400043cd8bda))) (q (q (w 0xf662f68e0c87a7 0x272087c5ed021d 0x72c000409d8bda 0x72e2f681f88003) (w 0x2cda0fcc977115d 0x23e21f1caff000e 0x223440088f514ca 0x37243a88743099e)) (q (w 0x1f0420d8d7e87d3 0xfbe16883e30f7a 0x249a1a6c34d0051 0x2d343a588fd197e) (w 0x22ea200c0fb12e6 0x20c2213c8c11c4e 0x10045a6843b9bfe 0x1bec3bc8a63084e)))) (q (q (q (w 0x70c10a89551606 0x397410982110efa 0xd34320863b0102 0x2dcc0918155005e) (w 0x23f4549856a8803 0x110e1e884d2887b 0x16242c283cf0a11 0xc7428e8223043a)) (q (w 0x7bc41188f50fba 0x25cc3a58443063b 0x11260b18b030ef2 0x397c5598e15197d) (w 0x3e423c8284889f 0x53c57a849d0936 0x113a22bc29f139a 0x26d2227c20f042a))) (q (q (w 0x116614283871446 0x110c1f583af1b3d 0x25543a8851312b6 0x2c0c3bc89730e96) (w 0x12744b28a35035a 0x53c16984590936 0x218c3de81ef0892 0x73c1798427087a)) (q (w 0x3ec242844f0386 0x1e8437d81970c82 0x1de44b9874b12aa 0xa54127824b1606) (w 0x18ec019802708ae 0x2c0708e5d0102 0x2dcc09189bd135e 0xbc200818b069a)))))) (q (q (q (q (q (w 0x2c2c26843af82aa 0x249c47b882b09de 0xa540b183af120a 0x397400b800b08ae) (w 0x62c31d80e101f6 0x1d4420080270066 0x26bc4b9874b12aa 0x554017834d137a)) (q (w 0x149c3918b730246 0x5e5b981230012 0x2a8418b81010935 0x46318cab04fa) (w 0x2dcc11a826f026e 0x365c31d81970336 0x600b80e10066 0x12408782d10f81))) (q (q (w 0xbcc0aa812306d2 0x365c31d8e5d00b6 0x54c0008d710016 0x95a013c01716e6) (w 0x1d0c24e8e45000e 0x233c21a87510936 0x327416887c107d2 0x80c17c80a502aa)) (q (w 0x46b8802706ca 0x3ec0cd80330c76 0x5445b9812302a6 0x672e80e1002e) (w 0x126c023837f0509 0x95a013c00b006a 0x1d0c72280070e0e 0xb443e088cf0ea2)))) (q (q (q (w 0x298449340339ae2 0x145450f875111fa 0x37fc31840479ae2 0x269c4a382db14aa) (w 0x25c42ed878d0f0e 0x11c27386810b3a 0xcc64e809d0c1e 0x5541e280270716)) (q (w 0x8bc6b8863b005e 0x84406582f3042a 0x3ec72e80010426 0x54c0a88b730246) (w 0x604080e1002e 0x149c72080a50415 0x29ac1b2823505f2 0x20400b800103b2))) (q (q (w 0x2e94133400196e6 0x16c0b5816d046a 0x5e0ec811b023e 0x1d1c67882e507a5) (w 0x1b0c6cb85351312 0x1432013c1d9002e 0x1c8c2f58e2f0866 0x1d1c320816717f2)) (q (w 0x14e411a8d0b1622 0x9c4a98c5104ce 0x53400b85a90d86 0x1fb200bc00103b2) (w 0x275c33889f31922 0x101a023c8cf0ea6 0x17a4377840d13e6 0x1d4c2ce89f113ae))))) (q (q (q (q (w 0x55446780470ea2 0x76c0398ca905a2 0x374c6328cd91a9a 0x9bc18086c91b46) (w 0x5440a9814d046a 0x5f450a4047802e 0x54431d815a813b 0x73c6a640a5802e)) (q (w 0x8d413785711cde 0x32c51682d48197 0x11c4f6809d014a 0x11e11a801702a2) (w 0x17ac219824d1851 0x54c6548cfb037a 0xcb46558239145a 0x19040a683610b52))) (q (q (w 0x8d4137804702aa 0x75c001825c808f 0x16a419689dd0d8a 0x31c2001c0470002) (w 0x1c44e40a5863e 0x76c41c40cb911a 0xc2c11f40e18e2e 0x43e00b8ca905ea)) (q (w 0x1cc0ed8a131405 0x308c00389b882c7 0x58c0a38e3b01be 0x3a4467875113e2) (w 0x43c16889f50196 0x11c00b80011ae2 0x5440a9814d0006 0xe31d864102aa)))) (q (q (q (w 0x11e00384f11c95 0x5ec1968169072d 0x1c5407d80471372 0x47c00b871913c2) (w 0x554001811b0002 0x304c10a8b4c8007 0x2d0431d805b17de 0x408d80031916)) (q (w 0x11e0008e13002f 0x1ef4155863b03a5 0xc1a68017028e 0x38bc32c865c821f) (w 0x43c0f687d71176 0x51c03e80730006 0x11c5ff830101be 0x5c36182ff07b2))) (q (q (w 0x1ef415580ac821f 0x2ffc180810f1186 0x2b60238003069a 0x40456789e91251) (w 0xee469b4101893a 0x248c080849b0746 0x38453182ab055e 0x255437d863b0c82)) (q (w 0x81403e834d0002 0x230c00b80df028e 0x76402382ef0006 0xaac0ed40e1815a) (w 0xc04080c63b0f7a 0x51c1a680e105f6 0x230c00b804701be 0x38600180ad03b2)))))))) (q (q (q (q (q (w 0x406001834d0201 0x2d4087c2fb0602 0x2b40ec88c301c2 0x11c06f81470006) (w 0x38ca056c155002e 0x2f5c3f640e18556 0x7b445d416393e6 0xc747138194832f)) (q (w 0xc94347812b0d8e 0x36144ab8acf0c2a 0x2c0c3bc89550f42 0x6560d1815f03de) (w 0x704169814907dd 0xeec4c5874f06a2 0x127424d83a30702 0xa5c3dd8021032a))) (q (q (w 0x70c104824b04b6 0x397c10a82fb19f2 0x4041558b4d0602 0x1f416c8a1d032e) (w 0x18ec0ed81550002 0x26bc4aa86fb028e 0x11c06f8641137a 0xd34056857d002e)) (q (w 0x43c0cb40218006 0x8422a8101816a 0x37c0a3800302aa 0xaf2010c017008e) (w 0x51c00184550202 0x2592080c01701be 0x76c24d82ab093a 0x65c320863b0772)))) (q (q (q (w 0x51c001834d0002 0x28740aa8557002e 0x2b42be80210202 0xbc00b804701be) (w 0x279c03f84e28003 0x250c3a88a088043 0x84000404792aa 0x15fc1744001802e)) (q (w 0x5e08284f10626 0x26004807f17bd 0xbea010c23d10c5 0x2b60c181e517c2) (w 0x37e581851d1a3d 0x1de40f18d010b09 0x269c46741019606 0x640038872821f))) (q (q (w 0x17445241959106 0x258c455405d807a 0x34c43c241e5915a 0x80e0a787dc83db) (w 0xe92105c4251a91 0x22ba11ec88704a6 0x94c57e424d96ea 0x231440588970552)) (q (w 0xa16082828c84fb 0x62157c02f10d1 0x13ec07542bd8002 0xb4e3e28bc881d7) (w 0x78216dc02305cd 0x27442e28b850476 0x6d411c423b830a 0xba655e8c408473))))) (q (q (q (q (w 0x171411d8681067a 0x17e217ac13d036a 0x1f3402587bd0512 0x2abc455889f115a) (w 0xc5e1a689bd0f26 0x36442fd80fb0269 0x30041f9831704a6 0xd344de87930c1e)) (q (w 0x15d45ae855706ce 0x35ac0fb82e514ce 0x1bd42e286810602 0x8ec56e818505ea) (w 0x8ec34081fb0bce 0xd9c174423b8b8a 0x179a18bc2f50476 0xc5c0fd85c50076))) (q (q (w 0x310417a823b0646 0xcfa01dc2f506ce 0xd0a11dc183066a 0x36d2060c0c103c2) (w 0x5f40c183611442 0x1f043e9843a85eb 0x1dcc33a8130862f 0xa9c35e86970f32)) (q (w 0xc040d7431d8542 0x20f418e8d5b0f7a 0x79c33085cd114e 0x26f43c98aaf0b8a) (w 0x1ba20d7c2f5069a 0x310418fc17d039e 0xbd40d7834d1cd6 0xcf63cf8b48835f)))) (w 0xd0e19a8abb1881 0x191417a81af0f9a 0x6be01d82e5067a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429937839),(1,118210453528751),(2,96217603448967),(3,8389353535),(4,129208052736139),(6,1026919682631073927),(8,8412526041763293757582),(9,1026919682631073939),(10,810742502202146832),(11,940939013525403961419945697309),(12,1425470),(13,614088988508747883508341940279),(16,1116976274834178096),(17,9150639005135377096731),(18,1753174),(19,8670992137874325233798),(20,12885426239),(21,199018853261347),(22,8892371099301103132841),(23,1433654),(25,41875712499088504671648110327232356378),(28,596745436506224711679658492057),(29,1139543211574140983),(30,516155),(31,13318999609771288756258),(33,9187428918740993122419),(35,72542633375168783964405808),(36,14429921343),(37,13208386729564038815782),(38,170161124192880507379636556270046649131042),(39,127005338452103),(40,981886983818403975),(43,626472924403030996824612020377),(44,9335137998015148032176),(45,792729753094414482),(46,138553096355903),(48,1085496718316134573),(49,1053963273782313164),(50,70730241085226080816947315),(52,72846525428928118129041574),(53,139102583791803),(55,138554572808366),(56,563009333223759931),(59,3800425643785501204505),(60,76171514199766513923522731),(61,23623245912),(67,614082941629129016219057700893),(68,116009685147786),(69,8892398124748231794858),(70,138548129792081),(71,9335169526511208890573),(72,14362820694),(73,68915745429563624255717533),(74,74959156763271189135605788),(77,15052993574141939925017),(78,9298244509315087335593),(81,1540297599927115798),(82,6936818041062712983666),(85,103366643605651),(86,626468390156264043585104724106),(88,1121502422638108842),(89,117653314789399),(92,986403777450475534),(93,7084252335878412132379),(94,1053925882802675737),(95,65288783476244755810246792),(96,139104395567261),(97,134700644655253),(99,277330306792439746886575341625),(100,72542670466868099532832912),(101,138553095348278),(102,76170997623352613364146330),(106,5906087953),(108,544971293200973879),(110,8458391237142673787398800298926106),(111,4243237584543737692202),(112,309521584070553915114519978013),(114,85771571306524),(115,891425031574052344718489354278),(116,1135026963065856024),(117,4612231017208379564061),(120,129204361560203),(121,12416393279),(123,9335169523210190692467),(127,427411269541433626037819477481425268195334),(128,69521277926230652866773034),(131,68727060545565),(133,222849156487367540645478612998),(134,12618117929805699014681),(135,15828441458702965473424),(138,9334894770645156020338),(139,8295815049477050233388489333080098),(140,37783396492999086156791868),(146,1053962721878720659),(148,108211921663782136115421222),(150,626471413245788026278073835696),(152,921139219441970303187357696050),(153,1116998273186873401),(154,990912328102002771),(155,623996742093032377854448730280),(157,8486353551004735479976),(158,2039922),(162,9335174029561348759733),(170,1761394),(173,623996742093032378955101233304),(177,100954604150796854938796046),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(183,481935193276989502),(184,129207382007947),(185,74961887160650264221007992),(186,14905419600110310195234),(187,92918531571846),(188,95117554827398),(189,99515601338502),(196,194620672491619),(198,2039894),(201,96768767614991),(202,16913219758),(203,539806843975622068281407332416),(206,4125806661722910743014263376384913609589063714),(207,126455112851590),(210,1612345298024603689),(211,5111706999458292946204020798054425),(213,52174531574135881825911143057186021425),(215,42041886283445892299791014915723444279),(216,9335137986467927122072),(217,16443531378),(218,1892466),(221,1080947480969535511),(223,8486371564302189133911),(227,8634125667475641458857),(228,8376924879037196996799359030321174),(229,579422134970230590950306078835),(230,12323505984320299524110),(232,74961887282257350033080407),(233,9150643509288452087928),(237,1116995523670302840),(238,129205234262155),(239,76473450479738993033724076),(240,132504037499053),(241,486447589735514154),(242,579425458482892557694504747046),(244,102816485367922),(245,12322933995828790091790),(246,3022907),(252,8855301948774091194429),(254,594277111070220290611777044567),(255,96217603424401),(256,1058448728715903038),(257,119857035821072),(261,2292159898610926715681485860773922),(269,5111761502068322471545551217737788),(272,309520072839559988822483107854),(274,563009332955283485),(275,277328793864097631546246447120),(277,9150454358654194155688),(284,9335169526507584725106),(285,9335169523759543853171),(286,70730646814484620961644603),(287,70730240963626690646532234),(288,15201175565457802379320),(289,1058448728716075162),(290,4103505916690493054526937070523963172245274690),(291,1099002567986659442),(294,1080966171056390202),(296,1135041810500321395),(298,579421831926794652037478334490),(299,480520577804864194076965734399753568583743),(300,517946396431958042),(302,842271545871089778),(303,15705333875),(304,102266662445171),(305,98968060182643),(307,9298240006267967332527),(308,1117010915222438008),(311,16175112368),(312,134705409581170),(313,102816753762367),(317,1139542662825058485),(318,594269252904652208093629210646),(320,1135041810500395123),(321,1414163272303001626),(322,34760011924705550338056221),(323,14020088505352482938909),(325,539798077787366040311618289719),(326,4243165518152533000218),(328,981902380739747955),(329,120410684416114),(343,54),(345,1441187618846318617),(346,1572927),(347,1135033558256771143),(348,12886335551),(349,199027308986435),(350,14429937726),(351,2434136759790973803798492227059736),(352,12765664871794137030682),(353,14161436786),(354,544999332760969272),(355,68725584298046),(358,139100771664029),(359,183632468197446),(360,138553096110173),(361,4243161012903638188054),(363,136351858401432),(365,6369290704535133238451958136061979),(366,96768768565387),(368,136354878636147),(369,120410617364573),(370,15436898419),(371,1414163272303001642),(372,9335169526511208759469),(373,9335169523761758765171),(374,1139540462795399282),(376,70730278001254219290083443),(378,139104395731117),(379,4243165518152600313878),(389,842269347921617011),(390,134705007009907),(392,132498466873425),(395,9150566931046450462782),(397,1425497),(398,276899572657911084732245871725231149004965029429477410),(399,1035930730445004973),(400,6936818046560271220851),(401,9335169526508390031475),(402,2515266397298923014271456770277404),(411,62128581591054),(412,76171477031524700146016371),(414,9335137998015014060205),(415,9335169523759611019379),(417,1139543209762316461),(419,36574175471422336863240214),(421,562985691509047338),(422,12885418039),(423,508963388647989270),(424,626472622134709627167352127603),(425,626472622134709627167352168563),(431,8633778873259755880511),(432,139104932995265),(441,7505115550093174195750185911320626),(442,9298276032309361516649),(443,8670987648570161209459),(444,9335169526510470668403),(445,14794739153262386675778),(454,70730241085215083955568755),(459,846779546363838579),(460,100957333674372041076719688),(461,21542699096),(462,1053962719663906930),(463,7505070978810781986962331767668786),(466,70730646814484620961644594),(467,869297544567668850),(473,842266599142604915),(474,1121530463204606041),(475,76171219020335034714685615),(478,1139513521673158771),(479,4766938248330156740082952647827598),(480,8892123369431062618246),(481,8080637785666051260531),(483,75264635254997320633229446),(484,9298240006267967209642),(486,579425459663488706752232800306),(489,71031291772857637833588850),(491,1139543212648169648),(492,116010557792371),(496,414378999977271321),(497,138553096405055),(499,13429788193594314154028),(504,126034501605920164077453324),(506,121510666264714),(509,9298244509318241452204),(510,104580717454739866206519322),(513,9187505471138766872729),(521,12765664862997775466522),(524,1085473075191349264),(528,13577366650333239451665),(531,896338109720888330699430953002),(533,1085492868750647441),(534,15052993573043837698114),(536,623992812678263218750029684878),(537,14295900304),(539,106115354804252),(540,2332724718724998253256490438705158),(543,279804675381591002585202180125),(547,7505115550092362133623752429551632),(549,1116991675178483832),(550,1121524964773806215),(553,986406530055569587),(558,3948067152569081397310),(559,139100771729565),(561,544997684231462937),(562,136347495137296),(569,9335137998015349399721),(574,103366643761295),(586,9298145413631751454874),(587,1139544862318485724),(588,247615514018863101733507317766),(597,15052993573043099418649),(602,2434136767347830231678982132613144),(603,1819510327235371014),(604,125903880405126),(605,8892357563211104788655),(607,684626314170916880),(608,8080367507011749265430),(609,2515318406800869481699317691990078),(619,1139535512979595432),(621,120960977551507),(629,23623065677),(638,846853145309220565352855535686),(643,1139536064882999453),(657,8412584596256037658792),(658,15705358563),(660,193519885615129),(679,4243161012353412309014),(687,1049405237321998353),(689,5906235451),(691,136901680742458),(695,13282196226605859799080),(701,136353804386393),(710,12618090917005437362198),(712,93468018327591),(713,8892389114799929794740),(715,71032804635589902595661994),(724,1139516821147566234),(727,463919145969434641),(729,396364600662540310),(730,307042076882487431396084695084),(731,481939041164967978),(733,13873086586885323587700),(734,129205167022142),(740,1058449279075877039),(741,1135039063399170220),(745,4612194975767178231867),(752,463919145969762326),(762,100953940049995807582715918),(763,13651153631026661310546),(768,50033148280861),(772,916146356987535491015058538524),(781,842269899086971035),(784,13724918087124272185396),(785,931043344219167655751412285492),(786,13724936103172250435636),(792,1116978479696125980),(811,1139544861982597307),(814,120410617757883),(825,470992670922397623931455498365760291864602),(834,3539006),(835,14351864145614343323654),(836,117657945956491),(838,1080981568514367569),(839,14315123789751604543522),(840,963869287847886934),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,1630361895557537869),(845,3481969),(846,3547451),(847,120409141239978),(848,14499591230488700059682),(849,792356585627693820366958329911),(850,9335151511563211866284),(855,1504264402646474766),(856,3547417),(857,3186971),(860,3547421),(862,14794739135668052885538),(864,14499591248083033849922),(865,102816485294234),(866,1139516821147631770),(868,68915893012529460567990440),(869,183624683593798),(877,98967590600758),(878,14315123807345938333762),(879,8523238031402606968974),(880,3383607),(883,3547447),(884,1035924683063902376),(885,3383611),(886,3416379),(892,1035908187906162790),(895,2744382),(897,3547457),(898,1540278906014588953),(899,1117012564556595289),(900,1630361895557636173),(901,14942313105852063088706),(903,1080944184179867760),(904,15052993570294320398402),(906,102814740168732),(907,1116972981198831736),(908,1053922586415644778),(909,55497419007053436558229601451265015874),(913,8670987648018593210506),(914,1121528814205984976),(917,1523886),(918,3514703),(919,3187027),(920,1441220604597854264),(922,940939013525403965817992208413),(923,508963388647989330),(924,1504264404861640778),(925,1117025214175879373),(926,3514711),(928,129206173704365),(930,3416411),(933,3514715),(934,15906463915),(935,1026919683100868776),(940,529884280459922632698239615001),(941,864774697177841687),(943,1441187618846343197),(946,13872496536164938293303),(948,2040035),(950,62128313122830),(955,3416427),(956,3481963),(958,1058448728514674830),(959,1058452027854921882),(961,2842686),(964,864790096045735999),(965,481935743771099198),(967,1860050425496748082),(969,3449203),(977,66196437098682903925309578),(982,2454431560583041301546289728946210),(985,9335137971074227364009),(986,9335174029561348718773),(989,11437526296992653131814),(990,35738289143864),(992,6174670910),(993,414381199000584218),(994,2809918),(998,8634112156672665083962),(999,4464634531228745654297),(1001,66526292607038),(1005,70730646931632092510421006),(1007,105562848223296),(1017,810742502202212376),(1023,193522167414871),(1034,9335151511563212128460),(1051,6899843476577062076554),(1052,846779544618819726),(1055,837749804301860922),(1057,968379483135492160),(1058,1053962721878532243),(1060,1441187618577784849),(1061,981864992377716826),(1073,35738289111088),(1075,1135006073687965820),(1077,32040223802813787805122570),(1078,9335137998015014084826),(1105,1117010367815032890),(1127,12987642871351694524560),(1135,9334921798841533825192),(1136,9150449835255571824662),(1137,986391134678147211),(1153,9150670557827942449320),(1181,183626025746502),(1183,3383655),(1184,1117019161626460249),(1185,35738289143856),(1186,1117024659184681049),(1187,3449209),(1190,50033148256285),(1191,4612231017757732479001),(1192,544999332492476472),(1193,1062978719843836079),(1194,3383358),(1195,544999332492329016),(1196,2891838),(1197,5906235454),(1198,1080990364070625361),(1200,3481959),(1201,4243233078742872473638),(1202,544992735422562360),(1204,4464634533977927376921),(1206,34760011924705551545983001),(1207,508963937866727472),(1208,1080983767806247005),(1209,3506238),(1212,193521630511121),(1213,12886425663),(1214,12618608857900418523218),(1215,36574175408367542557196305),(1216,124523824041323385426788400),(1218,14020088509751536082989),(1220,124806650757288),(1224,1139543212648366288),(1225,1121528814205984944),(1226,1139543212648317130),(1227,132503030603838),(1229,4612231017210393067580),(1231,1134987380043858044),(1232,9298122869241979469886),(1234,1441187618913476656),(1235,3514721),(1236,2892097),(1237,21542699088),(1238,3481935),(1239,3449143),(1240,37783211921949166332772408),(1241,309521584070549411514892550173),(1242,1026919682631073959),(1243,4169428079252894523406),(1244,1134987379708313724),(1245,864771402066083904),(1246,3440702),(1248,16980418780),(1249,3449175),(1250,3383639),(1251,1134992877668728894),(1253,13208413754460270772294),(1254,136352327991353),(1255,12987642854854590390352),(1256,1139536064883155144),(1257,8670987648018593210537),(1258,2892119),(1259,3416445),(1261,596758433233301074223645048888),(1262,16980418748),(1263,120409073827982),(1264,102814740168794),(1265,1058448728581857446),(1266,96217603424395),(1267,102816082477195),(1268,76472675203001665288912952),(1269,72846193157824270782791822),(1270,1085473625686343855),(1272,3383631),(1274,1117024659184517182),(1275,1012665177679242374300435759121),(1277,1135009371148263485),(1278,562985691710357533),(1279,8486340029205837258813),(1285,1085497266528583853),(1287,3383659),(1288,3383667),(1291,1117024661869035577),(1292,1035945574924869696),(1294,1053962723422060682),(1296,1116998822876577960),(1299,76473450479740095230066868),(1302,102816753819802),(1303,1117024657037000766),(1309,8053899350),(1310,9150639008432972570679),(1313,8053997654),(1315,12765664863547799822362),(1316,11806479223652350386231),(1318,1116976274834137143),(1319,76171218835662161023672476),(1320,1139547609687875765),(1321,120960977617083),(1323,10335928343),(1325,132506990543017),(1326,129207784136843),(1327,1085497266260017296),(1329,96723216208178766949105712),(1331,1139543212648317098),(1333,1058448728581857422),(1336,131954280898624),(1337,13651108582383788974135),(1338,1504258905759424519),(1339,3394597274163891191830),(1340,131953878245434),(1341,1121528812326477993),(1342,55497419007054343473973257905394745414),(1343,990912328639144083),(1345,842269349196808334),(1346,96218677321870),(1347,6774587281134563412350251209130054),(1348,8633913992245169840270),(1349,80273879416966),(1350,11585073225236054728730),(1351,15054128499942016876610),(1352,1053969871657287846),(1354,1540340479873966162),(1356,35737819283481),(1358,680077632351952946),(1359,1612416766616289350),(1360,1139544860908855483),(1362,14020088508102268911676),(1363,1062978719843835966),(1364,623992811276126011666770133146),(1367,3449191),(1368,7084252354570109820987),(1370,120410952851598),(1375,13872496542762007986201),(1376,8634112159971199967296),(1377,121510666264719),(1379,8633913992795529773222),(1381,9335137998015349252265),(1382,120410617782426),(1383,4612231017210124419128),(1384,6174736446),(1386,6862873409089941520442),(1387,562999986703908926),(1388,84629271881429188815798289),(1391,11806479192865823457309),(1392,120409141239986),(1393,1085497268139204777),(1394,1657386792527601681),(1396,13356005721448725102666),(1398,396364601333694486),(1400,1085481872359022697),(1402,981870490338132030),(1405,4243215057748501389374),(1406,279253966913945622),(1409,3473470),(1412,202317723697256),(1413,23623311433),(1414,3039294),(1418,3407934),(1419,68725382823965),(1420,68725584363582),(1421,1103448435333980216),(1422,3121214),(1426,837768498281513023),(1427,508966137426739217),(1428,23624032348),(1431,8043483057952845250653),(1432,1540278906819895321),(1433,1139539913509036205),(1434,4464503913093844582425),(1437,1697892797807820856),(1439,11678195775),(1440,842269349062525062),(1445,1049465718582927530),(1446,66524816007216),(1448,120960977551547),(1452,1657393389933256808),(1454,76473745632148873740386504),(1455,23623245916),(1457,68723839295536),(1458,1139543212648267957),(1460,103366643630131),(1462,16617114724943864953791974275622780938),(1463,13872496542763753201720),(1464,130306826453197),(1466,7584022590),(1467,1085496717980950733),(1472,132506990485703),(1473,1139544862318100653),(1477,9298244509318174343337),(1480,1012735900393173226457181380626),(1481,193521630543889),(1483,1121523865061097589),(1488,123616834470152191827386402),(1489,13208413748962376736809),(1492,1058449279075868826),(1493,297140974714950986839901093940),(1497,193522167373904),(1498,13355924648406880313355),(1501,1085463729074946190),(1505,4464621020978478563384),(1507,508963938403483665),(1508,12618090910408166268950),(1511,71334298067585675395858449),(1512,508965587872342045),(1515,183623408033806),(1517,120406792102030),(1518,1035924132972314758),(1521,120960977617043),(1528,1058470171877130378),(1532,128108541042822),(1533,1040428282691272873),(1534,869298644482064438),(1535,103366643761299),(1539,48383209381902),(1541,9335079442422691332250),(1548,98416425255046),(1559,522480784197009458),(1560,11437499272096421175334),(1562,1085473625619234989),(1563,76171182131347188388020378),(1566,120410684416142),(1568,1573038),(1569,132502963167313),(1573,8634058074443668545626),(1575,1121528814205796553),(1577,1657386792259026961),(1578,9298140903427403153470),(1579,193522435817501),(1585,8412526042313250930856),(1586,9298280541963685331113),(1587,120409074057386),(1588,1932092074401251350),(1589,1116978473857392668),(1590,119859250413631),(1591,102816149790859),(1595,4612208498113751007292),(1598,864790096045736000),(1599,58035339234529919429312576),(1600,70730683680984159992774825),(1601,105562915332160),(1602,4464634545520651739153),(1604,102814606057614),(1605,864793943195304000),(1615,1139543212648366256),(1616,13651113095329869389874),(1617,1504261105521393678),(1621,1139516821147680944),(1622,37783396492967195084791825),(1623,23623041041),(1625,481935193276923918),(1626,96768768688143),(1627,1139547610761617589),(1629,1139544862318485692),(1631,1558304301117038618),(1632,139100838273117),(1635,9150422813659485626426),(1638,117657945710681),(1640,1053959970750283865),(1642,1139516820946280621),(1644,128104850071694),(1646,463919145969909782),(1647,11806974655895244881976),(1653,4612231017210392854588),(1654,1040437628540108969),(1656,8671010152272834715817),(1657,11437499272096421175318),(1658,1139513522210095258),(1659,1053941280395296874),(1660,846779546028318867),(1661,1026919682631098536),(1662,792729753094529159),(1663,70729023428980979902242951),(1666,1035926881885814886),(1667,3473467),(1668,1504258906229186574),(1669,132502896590993),(1670,1504258906229702670),(1674,19940793260981850140194676532354359330),(1675,15053106169082238533698),(1676,1324114368224616471),(1677,8295815049477530046913680240992290),(1683,4612194984015730008106),(1687,68723839295544),(1688,3383355),(1690,6174523409),(1692,68724845953053),(1693,76169411027718040785748122),(1694,188030850195478),(1699,34088149114895),(1702,1049465168827113642),(1705,10884029392041627942946),(1706,9187577559522083152025),(1707,292768064666525721),(1710,11806461178467313852433),(1711,35738087718941),(1712,1139543212648267893),(1714,6789090952341407989849),(1718,5839069206),(1719,12987642871347533709399),(1720,16107307089),(1721,170161290366662387679477983088646499311633),(1723,16617236431784211581225751566692401181),(1724,1116971876787626000),(1726,1135026962529230864),(1728,15052993575241854238749),(1730,206716307021912),(1735,203417369329699),(1736,517946946456313882),(1737,1612345298024849446),(1740,9150395803062139101241),(1741,1012665177679264895597375979554),(1742,1080962878159519856),(1744,594245071879327059109264850984),(1747,1026919682966642856),(1750,8633945489401927565418),(1751,1139535513248047272),(1752,9335151511563211907253),(1753,1080963428250927248),(1755,981883686357368922),(1756,1080990361923018823),(1757,1116994972370542650),(1758,1585403418477985884),(1760,1135043455740772441),(1761,1135043456009175133),(1763,1135039057962598493),(1765,1135024764043100249),(1766,1035911484024758359),(1768,4464621029226359275576),(1769,9298244509318174482601),(1772,9298275991629310173273),(1773,1080981568514555993),(1775,963872585039945786),(1776,963856092365529116),(1777,981870490338172944),(1779,9150548933144977547322),(1783,103371644061172647422779414),(1785,8486484144393913065499),(1786,1135024762164027481),(1789,9150548929847785488473),(1790,1117024663345430617),(1791,1117012562409136157),(1792,13208620921142909927527),(1793,914327493124669579),(1794,9298240006262598221958),(1795,1504264404861640718),(1796,579393721486876025016562384936),(1799,8080583716077814079510),(1800,193521630535709),(1802,981890282352779328),(1804,138549002207256),(1806,76473450479738993235148974),(1807,9335137990317962666160),(1808,102264245723194),(1809,1135012669683376192),(1814,16175112400),(1820,11437733490063571353655),(1823,6862895922688219889713),(1827,102265117949968),(1831,131956025802833),(1834,1139543212648112304),(1835,7084401006900166336668),(1836,11807033183448947212336),(1837,1085463728806281351),(1841,128100688822364),(1847,75264044855604722401665196),(1850,297137347494716231541116469282),(1853,1058448728514699406),(1858,105562780606528),(1862,9298023770806375309376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457737 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd40d78343113d 0xc043de889e835f 0x1714191823b0266 0x6bc1a188aa8477) (w 0x6be17a834d0476 0x20a446083071b21 0x312c18e423b9be6 0x5840e188f114ce)) (q (w 0x2a3417382ab020a 0x19842e683070ebe 0x1c0c12982e503ce 0x1e4c55786850d3a) (w 0x6bc11d834d137a 0xd0e01d80c105ea 0x299c33e860f0479 0x9646c881c30602))) (q (q (w 0x17141a188bb020a 0x6bc172803b05ea 0xd0e28e882a820b 0x19f4307833d0c11) (w 0xd0c18e433d8b8a 0x7dc3de8a670556 0x2074412833d0602 0x1e4c11d81051026)) (q (w 0x6bc12989bd155e 0x79c33085cd05ca 0xec17a834d0182 0x31ac10a8992820b) (w 0x22ea0d7c7bd1286 0x2cec32740bb8176 0x7dc5a58c4083cf 0x18e419181fb0bce)))) (q (q (q (w 0x4162e282f5020a 0xba20f3c2ab03cd 0x37fc0d7423b85ea 0xd343e08e1503ce) (w 0x155c17a80c10076 0x8ec2f4840d0bce 0x784082813d0b8a 0x7ec11c41af85ea)) (q (w 0x4140d7860f1706 0x282a082c105027a 0x19f423f850b07f2 0xbd408283010d02) (w 0xee2e2803b0182 0x1aa060c23500b1 0xf445581058006 0xa5c68c8294835f))) (q (q (w 0x8e62518dd083c3 0x2db211dc67914fd 0x102c20b841108de 0xf44651878b0206) (w 0x146c5f888c304aa 0x942208c2f0bfa 0x20741258c19032e 0x22f442082cd05fe)) (q (w 0x3c0058073116e 0x1cb4641811b012e 0xa44de879312e6 0x1f7c3eb40979176) (w 0x1cb40398ca3083e 0x30da081c02912e6 0x9422085fd0a36 0xbfc1258c19032e))))) (q (q (q (q (w 0x26f43c981031186 0xa42e688bb012e 0x320c08d800f0016 0x40e2738336812f) (w 0x9820cbccd90021 0xf8c3e042e984ee 0x1fe2191c2d11ae2 0x22d440d87d5195a)) (q (w 0x269c6b743379166 0xd0e30887ce867b 0xd9e3e0868d15a1 0xa121bfc4410f15) (w 0x1fbc40087f909de 0xe8e08f830a850b 0x6721d7c0db02f5 0x155c629419d860a))) (q (q (w 0xeee6ef824c8773 0x31021b3c2d106cd 0x82441c43c580d6 0x1ef21f4c11b17fe) (w 0xcc463e83ef9b32 0xe8c0b383e90602 0x18e40cc819b069a 0x135c53343f3805e)) (q (w 0x8ec4a942498492 0x1abc3ee423b93a6 0x17f4220848d11f2 0x1b844f88a11052e) (w 0x25e04b88c487f3 0xaac1ab83f90df5 0x1cc1a6865d012e 0x2b0c1c182ea86af)))) (q (q (q (w 0x40c46242eb87ba 0x3e424e839b06b6 0xbac53f84e702ba 0x146c1ab83cb0b16) (w 0x6dc11881b90476 0x306405380b50492 0x2ffc12183010496 0x8541a683a30236)) (q (w 0x1f403981d9059a 0x319c39140a783a6 0x13c053816b02da 0xe8c4f181d90efa) (w 0x29e1f9802f0c72 0x40e0408b4d1375 0x2d3445f84bb012d 0x40c08d86c305fe))) (q (q (w 0x25e1d18215040a 0x32cc2ce840d179d 0x22ec3eb88c303c6 0x9e40a182fa8207) (w 0x1ef418086a506a2 0x104c1e8871882d7 0x6de07d811b13c2 0x139c38c837f1095)) (q (w 0xcc417d80ad04b6 0x6de3c181b6815b 0x167420685e91ae1 0x5aa0dcc1e31966) (w 0x97c6db816b805a 0x97c0b58cf683a7 0xaac05681d30372 0x25c10681c30206)))))) (q (q (q (q (q (w 0x6dc0ed807d00e6 0xe8c035834d0102 0xaac1ac4097804a 0x231420f87d28207) (w 0x1a1438181030fae 0xb4631416b869a 0x814180816b04de 0x2d411f82fb19ea)) (q (w 0x6dc04b8a1d0396 0xe8c040807d03b6 0x97c035834d004a 0x2afc2f98a94812f) (w 0x1fec4708a91094e 0x31fc41b8197139a 0x3144a389c3117e 0xbcc0a389bd169a))) (q (q (w 0xd3431c83a30662 0x85410980a7005e 0xd4a0b5c3f30422 0x1a20cbc9dd13d6) (w 0x9e4056867d0062 0x51c41c82fb071a 0x2d3412a406984be 0xd3403480fb0246)) (q (w 0x952034c21500d6 0x9e417d8ae101f6 0x65c03486a5169a 0x84c1a683a302d6) (w 0x29c04b8211042a 0x941f98639005e 0xb0447e406980d6 0x1c5c00280fb0246)))) (q (q (q (w 0x2c5401087451912 0xe8c03488c9124e 0x25c1088215069a 0xfcc31c802f014e) (w 0x861e2806b004a 0x1a64f381510d11 0x1df41f4804f1c09 0x48c019409783b2)) (q (w 0xee4223403381f6 0x92c548878d0f2a 0xbec018833d03fa 0x15ec0198147071a) (w 0x1a404b80250c72 0x38a053c19b0016 0x18e401981471072 0x5340a88097014e))) (q (q (w 0x854119823506ca 0x38a019c0690042 0x8440cd86df07d2 0x25b43f9409782a2) (w 0x54c6b882d11b6e 0x25c195832717fa 0x6640a880e3108a 0x94108819b0dbe)) (q (w 0xbdc47e409794d6 0xb4414f87a90ca6 0x155c42289ed021e 0x9bc1fd80e30a46) (w 0xe40a681530af6 0x1b7c062809700f2 0x29ac10781990336 0x9401080330422))))) (q (q (q (q (w 0x2e2c5168c628067 0x9bc4f681431752 0x33c46e94039846a 0x8d413780390d92) (w 0x266c0d380e88073 0x1e6012836705a2 0x20443e48d730fdd 0x36141b581bb0fe2)) (q (w 0x251c20484911662 0x1d443aa89f1138a 0x10d401289a11ade 0x35c42bd8079143a) (w 0x76c179802f02a2 0x1a431c8cf117f6 0xcac180807d00e6 0x88411f88f280f3))) (q (q (w 0x33dc54883390412 0x107c1d086390236 0xe0429b84b904ce 0x262443380151b3a) (w 0x1cc034807918c6 0xc0401c807d0102 0xcc03cc365064e 0x9c12f40978042)) (q (w 0x2a441c5876c814f 0xb5450e81bd03fa 0xbec5168321016a 0x5340a88143199a) (w 0x76c104820506d2 0x29c133863908fa 0x1cc0408039012e 0x8403480250066)))) (q (q (q (w 0xe60a483228067 0x1fec40582231cb1 0x1e4c38184470072 0x28744de8685166a) (w 0x1f40bf802d07b2 0x2041a681b703b6 0x92c12f802500fe 0x23cc20f8cb28073)) (q (w 0x33dc50e826f1216 0x25e1ec8cfb002a 0x212c3088441185d 0x29e0db899f0396) (w 0x29c12d8039012d 0xd340db82fb0496 0x9431c802f03b6 0xcc010820d03b2))) (q (q (w 0x1f403f808100e6 0x1c544d9899e8073 0x76c04bcc8b13c2 0x18e417e8bff07c6) (w 0x854102869f0102 0xe601980210072 0x4fc26f8959119d 0xbfc1a483d90292)) (q (w 0x46c04b40a78d86 0xbc0ed834d014e 0x8410682150c72 0xe403e80810066) (w 0x2e2c0498e22812f 0x22fc465821b19d6 0x76c1a680d90602 0x7641028639005e))))))) (q (q (q (q (q (q (w 0x8401c8301012e 0x24c55440398066 0x24e133861b04de 0x367467b811910cd) (w 0x24c0db83fb0d86 0x1c8c0db40938602 0xd34049869f05fa 0xbc2a9855103b6)) (q (w 0x66403f80810c72 0x33aa049c2070412 0x232c45d881d09e2 0xe40498024812f) (w 0x5ea01cc0330042 0x25a049c9cd1912 0x25e1f183010f7a 0x24c04b87bd1191))) (q (q (w 0xbcc0448a1d07c6 0x29ac107819b0dbe 0xcbc180821118de 0x90c61e838c8113) (w 0x22ec09188e314a6 0x207467584e709e2 0x8544a188cb1192 0xc0419782770112)) (q (w 0x1d6440240898572 0x31f419c844b0022 0xb410a80468127 0x39ec0cc825f0422) (w 0x52c0a480930af6 0xae418080890692 0xfa40278166805b 0x11e0ec877d03ba)))) (q (q (q (w 0x2260cd83e902cd 0x53c4aa87511add 0x2244f386890292 0xeba044c2b9004a) (w 0x92c57040939912 0xbc4b28afd11fa 0x16cc1c585550aae 0x24c4e6857b05a6)) (q (w 0x11c12f82b9004a 0x23f2017c21303ae 0x298c5a6867307a2 0x48c088825507fa) (w 0x2c543a2814701f6 0xba049c6850e06 0xae40128093018a 0x2241088215008e))) (q (q (w 0xaac6fd8ace805f 0x1b6c63e88670896 0x2ac01881768113 0x15540eb82150126) (w 0x66466c8a850422 0x11c12f802f0112 0xae40128039005a 0x18e4016c0210066)) (q (w 0x19409283b2805f 0x8401781950246 0x19945b485f88063 0x4e41f881890602) (w 0x1a54085806d0ec6 0xe5420380750872 0x111435c89f11422 0x1d443a98aed0796))))) (q (q (q (q (w 0x107470783e10eba 0x12946b684fb18ae 0x1fd440b87d1019e 0x21a459f814d02a6) (w 0x48c018857d1882 0x20d443a8883098a 0x64438819510de 0x14f416c8021005e)) (q (w 0xac44a784368043 0xf445986110ff2 0x1a4c25b8298805f 0x124404c80750be6) (w 0x27140768ad917ae 0xe5435886e713e2 0x2bb44a8875d0ea2 0x383c20e83cb0a2e))) (q (q (w 0x20f445081530faa 0x5443fc82b1019e 0x2440a88cc70063 0x1f52019c03d1166) (w 0xa2a023c03d195e 0xcc0a981511c42 0xf444280910a7a 0xce010897b0c72)) (q (w 0x20fc01b819b0069 0x1ac408e838b01de 0x33c158828b15da 0x3c43fc841d0eba) (w 0x5042bd80470faa 0x2440a981510286 0x20fa01ac03d1166 0xca01bc11d0242)))) (q (q (q (w 0x25ec3958639006a 0xce010803d110a 0xd64fd8ab11195 0x3412032cb1d1549) (w 0x61c31c84a50bc2 0x33c40281850302 0x14dc32f82cb100a 0x2a9c483406d8a76)) (q (w 0x2e4c0a9801480eb 0x1d442068e2d1216 0x6040c38d310f82 0x22a44e084e7030a) (w 0x5409f8344802b 0x14ec33e8185030e 0x1ffa00ac9c10a72 0xed2044c1031352))) (q (q (w 0x1ef45688093853e 0x270427383010a6e 0x31f429c853b0cfa 0x61c0c0801511be) (w 0xc041f74097830a 0x31f429c853b0cfa 0x61c0c0801511be 0x82a00ac097030a)) (q (w 0x242c289895b09e6 0x85432f826f093a 0x250c3a8829f0542 0x14ac29d89550f7a) (w 0x219c468884d0a6e 0x6140c08187002a 0x24c43140979122 0x9bc206821512b6)))))) (q (q (q (q (q (w 0x14e429b853b0bca 0x1d42cf80de8127 0xe5c0e180931216 0x25c18083091152) (w 0x4f443385390a6a 0x61431c8d05002a 0x1b203ac1870302 0x18ec348895b093a)) (q (w 0x22440c08187030a 0x242a036c075117e 0x1d62068e2d0836 0x1f4c348406d80da) (w 0x6040c386410127 0x25e0368913030a 0x209c25881571009 0x1b44898d3912b6))) (q (q (w 0x61403a801510ce 0x24a04cc1870302 0x604036891302aa 0x193a049c185030e) (w 0x22446cc81170ac2 0x13dc4a384ad0e22 0x1f044de895b09e6 0x25c68280930672)) (q (w 0x219c468884d0a56 0x31f40368913002a 0x6140c381810132 0xf7c5a8401580ea) (w 0x23cc4a9800100d2 0x53400388770a1a 0x14d40c388df10ce 0xe1c1c281850302)))) (q (q (q (w 0x5401e88a90a72 0x6040c380150f12 0x128c5e14015830a 0xf7c24a406d8556) (w 0x24e634897280eb 0x232204bcdf51269 0x27ec44f40998fa6 0x52c6be4035806a)) (q (w 0x17c70140a785a2 0x194c308809680bf 0x542c940978c9e 0x2b600a83888157) (w 0x165a06cc01513a1 0x5400940e3802a 0x3600a800c8027 0x141a076c01516b9))) (q (q (w 0x543a740ef802a 0x42e00a8c0a81e3 0x33ea087c0150d91 0x542014125802a) (w 0x50600a842a8273 0x39ba008c0150021 0x546d34143802a 0x15e00a805682af)) (q (w 0x289a0b3c0151369 0x54291416b802a 0x5ee00a843082ef 0x162096c0150259) (w 0x540604059802a 0x3060aa8024802b 0x345209bc09d026d 0x1943de894308de))))) (q (q (q (q (w 0xdc42fb406598ee 0x1904035418186de 0x193c2ab83b6830b 0x43c4f687a1053e) (w 0x6044378a11046a 0x61446e8dd30c22 0x236a087c57d036a 0x43e08781878c72)) (q (w 0x102a0c4c6411199 0x16dc39681c3196a 0x1cac11a819792e6 0xdac08788a1007a) (w 0x65a087c37106da 0x65e1b8836d06d6 0x236a0d3c10f069a 0x10342ce8b4d0e4a))) (q (q (w 0x1cb43bb84050576 0xdb41b58973162a 0x43c1a688b70afa 0x43c62081a7042a) (w 0x69e1848102821f 0x40c10a830100b1 0x79a0dbc2ab06ba 0x155c18080ef1ac2)) (q (w 0x16e42f380591caa 0xdbc1b88a7281df 0x123c25181868373 0x1e5439e836f06d6) (w 0x61e0c481b50372 0x123c39f8703036d 0x18e446d836f06d6 0x1ac1a688b7119a)))) (q (q (q (w 0x23540c388a10c82 0x18e446d84a3021e 0x123a087c641119a 0x6043ca873d0946) (w 0x236c466810f11ba 0xdbc1b586390c82 0xd7445b410f836a 0x155c2f58215046a)) (q (w 0x1e8428b8653081a 0x1cfc4e287030ea2 0xdbc1b584a3091e 0x606466813d11b6) (w 0x6020c3c6ff0809 0x2c340dc418182aa 0x218c45b41898302 0x22c2f58215046a))) (q (q (w 0x62445081d912a6 0x22e087818105ca 0x10341b6836b030d 0x34f2045c86f0116) (w 0x2abc2a6828f0c76 0xdac15588db137a 0x60608788d306e2 0x26b42a681930815)) (q (w 0xdac4de8b03155e 0x22dc11a837106da 0x43c46987c50302 0x16ba045c86f0116) (w 0x1f643fe80cf094a 0x7646858151119a 0xd34450886f0006 0x43c469808b007a)))))))) (q (q (q (q (q (q (q (w 0x207c27d83e08007 0x53446688dd0ffa 0xdbc000810502a2 0x228401e81968117) (w 0xc46a82350116 0x101418885828303 0x2abc4d687790a8e 0xdb41b589bd1606)) (q (w 0x234c0c0834d06e2 0x21bc00188d5021e 0x21bc045834c8007 0x22e4b9803d1142) (w 0x235c1b6836b1275 0x2224045872d0006 0xa456085b68007 0x5042f440298afa))) (q (q (w 0xe2c21a849a8117 0x62087c5470bfa 0x1b0c008414184ce 0x6060ec8e7b1506) (w 0x22cc4558463115d 0x61e01e88850ff2 0x393a0c4c25d05fd 0x64e568895b09de)) (q (w 0x225c49681a7115d 0x6220cbc92f118a 0x7640bb8cfd0c36 0x22ca0c4cc6f0b92) (w 0xf41b08c9f0abe 0x22ac1c98704834f 0x22140aa81b5004a 0xf40a887f90373)))) (q (q (q (w 0x33fc01b8030837b 0x31b40d78033158e 0x940678bc90146 0x221417a87f9046a) (w 0xd840a88dbb1166 0x13846364031807a 0x1f342c183cb07a2 0x6642ce867906be)) (q (w 0x2b1c50785e719fe 0x69c3a881c7115a 0xcec3ea8047164a 0x1244f68153029a) (w 0xbd43fc82350062 0xd840a88dbb110a 0x11a018c1bd007a 0x5446dd803113aa))) (q (q (w 0xc601e815306c2 0x377c06785af0acd 0x6e419b8049004a 0x13ec28a8751138a) (w 0x1f5420e88b51036 0xc40a688850ff2 0xde0a9803d02a2 0xdc4f686390275)) (q (w 0x27140dc8337046a 0x206c27d85150ea2 0x1fe43ea841d116a 0x544018814d110a) (w 0x2b1a01bc153007a 0x155c5bb88ad1c02 0x22ac2ce85e714be 0xc0431c867105ca))))) (q (q (q (q (w 0x8d401b814313da 0xcdc3a989d7127e 0x14543a889c50372 0x107445a881b09f6) (w 0x53444287f90faa 0xf40a8803100ba 0xb24527403782a6 0x27140dc8337006e)) (q (w 0x107427d85150ea2 0x54c0a687d51036 0x22143fc8031116a 0x197a018c151007a) (w 0x10cc3b480e304a2 0x15dc53d818903b2 0x54c082823518ca 0xb8201bc17f0062))) (q (q (w 0x5f400080478042 0x183c21a824680bb 0x27144a3864d12fa 0x1d443aa82ef03b6) (w 0x155c6a68cd90a4a 0x6240ad8b8b1ade 0x27b401b857b00ba 0x54c0828151046a)) (q (w 0xc40008025029a 0xd8c2e4809c806f 0xc40828235006e 0x4dc01681b4806f) (w 0x1762e4800105ae 0x1740a181cf0161 0x41401b817713da 0xc611a81510062)))) (q (q (q (w 0xde01882730e55 0x2cfc09e81b503a1 0x11a02ec0250062 0xc43958037186a) (w 0x2cfc3fa403780ba 0x6fc31c8036808f 0x11c59f8025094a 0x32b444040378062)) (q (w 0x18ec43488171106 0x54c3e8814d02aa 0xde01b8031008e 0x70c1e8869f10e5) (w 0x167428e85850b06 0x283c65d865710f6 0x145c4a887510c1e 0x21a418d88810562))) (q (q (w 0x10740aa818510f2 0xcb402381530fa2 0x1cac59f81b106c2 0x1bc018c0370062) (w 0x2e40398838806f 0xcb4362845304c6 0x35c43958123006e 0x32202ec03102a6)) (q (w 0x1240a9805d064e 0x17600080310e56 0x61a058c22f1649 0xc432081510c76) (w 0x65202ec05d0193 0xc6c59340e38002 0x8546d9833f0b3a 0x1240a98cab0fa2)))))) (q (q (q (q (q (w 0x18ec196803110fa 0x402e80c901c6 0x33c1a3405d8192 0x5443fc8de70562) (w 0x22cc07b8033035e 0xc4457872b004a 0xf402e806b110a 0x35c425280768067)) (q (w 0x6bc0a881530ff2 0xf444280250062 0x1de31c806b0e56 0x2c2019c05d0066) (w 0x1da058c72b0452 0x3cc16a407780ba 0x6ba064c17d19aa 0xac406783471902))) (q (q (w 0x2c940a887f91bce 0x2c403b88b30192 0xc4457872b004a 0xf402e806b110a) (w 0x9ec1b440778066 0x1dc19d80330062 0x32143078db08163 0xac405882330faa)) (q (w 0xc4457872b0ff2 0x22cc03b8033110a 0x51401e805d00d6 0xc4019807702a2) (w 0x377c1a785668067 0x1fe40678031115e 0xf4442805d004a 0x221401988b5005e)))) (q (q (q (w 0x2462017c151007a 0x20a201eccd10e6e 0x398a03bc2250e6e 0x12746f0865f09f6) (w 0xf601e859f00ee 0x1f9c6ed8db9180d 0x24846e5873680ef 0xa041708077007a)) (q (w 0xe4570830106c6 0x30f405a81cf00e6 0xe3421a8451047e 0xcc0128031143a) (w 0x48c0a6815102a6 0xf602e802f00d2 0x1dfc0c0807905c9 0xc401e82671752))) (q (q (w 0xbc02e81230066 0x23d2017c033006e 0x273c12b8cdd0c72 0xb4406784a50a9e) (w 0x35c401780cb01d2 0xcc0a98151029a 0xbe018805d004a 0x129453b4033836a)) (q (w 0x32c07482d1019e 0x48c0348a1c806f 0x13ec1f088f5086a 0x224c4148807000e) (w 0x5340a88393056e 0xcc0008025020a 0x145c4ea897c800f 0xf409e857a807b))))) (q (q (q (q (w 0x48c0348a1d086a 0x5440178007006e 0xc46b88105029a 0xcc000802502a6) (w 0x5ec0408026800f 0xcc003810504ce 0x12c45e340078062 0x85409e88810ab2)) (q (w 0xbc03580491956 0x1f44023803110fa 0x1bc003887902a6 0xbc0da80070062) (w 0x4f40a88186800f 0x1c01780310066 0x9e4368b64800f 0x1bfc003c0070569))) (q (q (w 0x5946c98850805f 0x3734472403182be 0xde00380188067 0x26844e3841d097d) (w 0x1c4b9403d800e 0x1260038684808f 0x17627d83131335 0x5aa034c007132d)) (q (w 0x1c66f4027804e 0x1de003820080df 0x1e619981d5072d 0x1c46281f90f79) (w 0x3260a78d708163 0x1d44065c00712a9 0x47426f84e70ffe 0x55449688e90526)))) (q (q (q (w 0x1cc05c40e3827a 0x53c08e81471ae2 0x2d4005800f1832 0x376c06a87e681d3) (w 0x3ce00383690466 0x269c2738ddb0a25 0xaa414b86e509be 0x9d401b80f3118a)) (q (w 0x225c17482610376 0x38c05a824b023a 0x1c074880b11d2 0x3ce24e851281d3) (w 0xe2c20580731569 0xf2c27380f30936 0x1cb408e84e509be 0x1c4aa89730ea2))) (q (q (w 0x2c0078c1901d2 0x255412040e9816a 0x287444b82ab000e 0x47431d892d001e) (w 0x16a43a6865681e7 0xb9407988c50282 0x287427280e30c82 0x3a408e80b5001e)) (q (w 0x16f450e40f3800e 0x1c08e80b5001e 0x165467882e481ef 0x36742e580f7006e) (w 0x2b3412d80e30efe 0x47405a800f143a 0x38431c892c81ef 0x24bc44b84e7105a))))))) (q (q (q (q (q (q (w 0x38600382e5118a 0xb9407080790071 0x38c00c818104ce 0x3dc50e825b14fe) (w 0x3c05a80e901e6 0x24b203cc007023a 0x19e404485950ed2 0xdc5d481d90602)) (q (w 0x139c03c806b118a 0x3c50e889714fe 0x23a4074811d016a 0x2872035c00701e6) (w 0x3c05a80371752 0x1e608e82fb023a 0x62044c0071aad 0x1c08e800f0f46))) (q (q (w 0xe40e6891a81c3 0x38c007800b0106 0x25cc396845511d2 0x7dc0708c3d00e6) (w 0xe6003807918ce 0x2bc01c81ff0031 0xe6003811d01c2 0x2d4035830d14a5)) (q (w 0xe607180790072 0x54401c81490161 0x256c6bb851480d7 0x21646b88d5f042e) (w 0x1c00187e71212 0xa9c0a4814f105a 0x1e60a888c50542 0x285c03c863b11d1)))) (q (q (q (w 0x22bc698875100d6 0x1ae44b81510072 0x376a03cc63b1289 0xac449680d50c76) (w 0x1f9c44b806b1016 0x115405c4083800e 0x295c47480731ae2 0x4740418cf30376)) (q (w 0xe44de89af115e 0x1c44b806b01c6 0x54c062827c8107 0x22bc08e808303fe) (w 0x1c03580e30072 0x145200cc0070032 0x52400c89710192 0x2b4201cc00712b2))) (q (q (w 0x25c4289406b800e 0x27dc04d40839bb6 0x231454c88490566 0x1bec0a5814d0fce) (w 0x202c484885912aa 0xc00c88f90072 0x64a057c897000e 0x2b4205cc0071bb6)) (q (w 0x2e4003897100f2 0xe400c80af105a 0x1e415e88ae80f3 0x117c4b840af800e) (w 0x97458c8ad1125e 0x23a46ed81bb05a6 0x23e4007800b015e 0x1e445780390032))))) (q (q (q (q (w 0x1c1ae400b800e 0xe6003835a8033 0xd6203cc0070535 0x1c4c040af800e) (w 0x38600382948173 0x27f2071c0070539 0x1c56b40e9800e 0x3de0038ade81e7)) (q (w 0x2c6208ec007159d 0x1c57e4137800e 0x50600389568277 0x2c520a1c0071379) (w 0x1c5814145800e 0x5ae00389da82b7 0x9120bbc0030d25 0xc1bd41858006))) (q (q (w 0x626001870a830f 0x1c420c9c0030db9 0xc36041958006 0x69e00186868333) (w 0x2eaa0d7c0031721 0x1c4d841b18006 0x6f6001871a8373 0x256a0dfc00715f5)) (q (w 0xc3d641c7800e 0x73600389628397 0x2b520e8c0070f81 0x1c67541d3800e) (w 0x7760018d1683ab 0x16d20f3c0071285 0xc6c041f78006 0x7f60038d4683f3)))) (q (q (q (w 0x80600180070985 0x2592103c0071ba1 0x1c58b420f800e 0x8960038b748443) (w 0x10fa117c0071785 0x1c4f4423b8006 0x9060038c54847f 0x1f0a121c0071cb1)) (q (w 0x1c1464245800e 0x92600184aa848f 0x3572128c00710c5 0x1c2f04257800e) (w 0x98600184b484bf 0x16da131c0030859 0x1c0f1426f800e 0x9ce0038d3883c7))) (q (q (w 0x130213ac00708b9 0x1c4d04277800e 0x9ee00389c684f3 0x26da13ec007185d) (w 0x1c57a4281800e 0xa360038a2e8517 0x27d212ac00704a9 0x1c3de4293800e)) (q (w 0xa5e003897e852b 0x722105c0030415 0xc54741c9800e 0xa6e00385908533) (w 0xf3214ec0070ba5 0x1c04d42b5800e 0x1c351409b8006 0x31e00180c68573)))))) (q (q (q (q (q (w 0x35204ac0070129 0x1c08340d5800e 0xaee0038600820f 0x3fa15ec00712dd) (w 0x1c54e40038006 0x5be003816e81ff 0x1f4a0f5c00703d5 0x1c10d42c1800e)) (q (w 0x46600381188437 0xc5a08bc007022d 0x1c04c42c9800e 0xb2e00383ba8133) (w 0x1b2075c00701d5 0x1c081406d800e 0x8e600382388207 0x24a166c0071a69))) (q (q (w 0x1c1264093800e 0xb1e00382c6849b 0x37a142c0070509 0x1c08040df800e) (w 0x79600381e48203 0x1920f0c00703c1 0x1c0db4065800e 0x3be00380ee836f)) (q (w 0xda003c007032d 0x401b41978452 0xb4e5a080368453 0xda052c0a5006d) (w 0x1df401b4115822a 0x31e29780c685ab 0x33216bccff158d 0x401640cd9666)))) (q (q (q (w 0x227c6c888868003 0x2bc1118d78805b 0xb66024870303ce 0x249a0dcc4fb0371) (w 0x225446188ad1492 0x27452742eb9252 0x12c4b0815a813b 0x7660ec803685df)) (q (w 0xda17ac3010529 0x20401b42f783ae 0x23bc6e585ae861b 0xc464778811019e) (w 0x52441982bb11fd 0x2d0403342bb883a 0x1424a83ff1372 0x19e5ed812316a2))) (q (q (w 0x85c10e8d9b04c5 0x357c1e78295038e 0x107443289151252 0xf940e84317916a) (w 0x2454250849f037a 0x158c4778393080a 0x22d401a83170afa 0xf2c15d84c500ce)) (q (w 0x5244198393080a 0xc440a888cb006e 0x19e01788ef083a 0x19c039802f1a19) (w 0xbe44e88ef083a 0x122c0d786cb04c5 0x84c01b406781a2 0x84e1ea8bb4835f))))) (q (q (q (q (w 0xaee17380530505 0xc144b087930639 0x56c0a182510a3a 0x248c5a68b6303ce) (w 0x1a3a188c8591212 0x127c24c4317834e 0x202c6dc810c8637 0xc8e1d88e748643)) (q (w 0xe400c807b04d6 0x17e2135c6fb0ea2 0x25a43fc43278a82 0x8fa195c8b31b76) (w 0x68c113423f89ce 0x2d343dd8303060a 0x13b40ea432d8206 0x1f603e8036865f))) (q (q (w 0x25641980951059 0x3642106c20d006d 0x342c01b4337806a 0x6e00d89348673) (w 0x96219ec7030091 0x39ec01b433f81f6 0xc2e1858036868b 0xd1e13e8557172d)) (q (w 0x20221a4c6110589 0x1a2205ec151017a 0x54409089e50c76 0xb7402f83c2869b) (w 0x248c48c8235036a 0x3c05e822504be 0x54440488e7019e 0x1034578405f912a)))) (q (q (q (w 0x118c0e3820f1246 0xac402f86411232 0x202444a834d124e 0x71a02fc0bd02a2) (w 0x8cc49187e50852 0x97c48c4233846a 0x225447380cf0c72 0x18ec05e81511012)) (q (w 0x71c621820e84bf 0x81c1a6c92305bb 0x249c15889190466 0x97c44a81511012) (w 0x22b21a7c641017a 0x24a455086e719e6 0x2cc41a1860f0e7e 0x202406782b10f9e))) (q (q (w 0x2a221a1c89502a2 0x1c640cd81230102 0xd0c21a84df17c6 0x6d41a788e700be) (w 0x1d4202fc25f124e 0x139c28982c50392 0xac405e81b500be 0x239c067825f124e)) (q (w 0x22540a88809069e 0x8cc11c834c80bf 0xd3c473805f1232 0x97c49382b1017a) (w 0x17e44a81511012 0x4dc6d682b105b9 0x23dc0a88809112a 0x10a449182351246))))))))) (q (q (q (q (q (q (q (q (w 0x13bc41581590fca 0x17c47b806b038e 0xda02fc037017a 0x7c0e640818462) (w 0x154137401d803a 0x2a0c01b401f80a6 0x1560e7803680a7 0x22205ec51b153d)) (q (w 0x6fc44941598612 0x8fc035419b911a 0x73e5d48036837f 0x26920b5c40d02d5) (w 0x60401b4231860a 0x8ce53d80368303 0x105427e872f0325 0x270c4d686cb09e6))) (q (q (w 0x50c0ad806b038e 0x33c4e18dee8327 0xda0cdc19b0286 0x1ba401b42399776) (w 0x97e0bb86cc847f 0xe20d5c3550355 0x128453e419d833a 0x2d7c20d82b1893e)) (q (w 0x229c12687390726 0x5ca1a1c8af1156 0x49e38b81d7024e 0x246a0ebc22d063d) (w 0x10940e3422d844a 0x2d8c0d58730863f 0x51437680cb0df6 0xd3e21c8092869b)))) (q (q (q (w 0x192100c4a30401 0x106c13a40658612 0x23f4496891f124e 0x22e11b808a84eb) (w 0xcb21a8cd5303c1 0x47445a432d84a6 0x2e208ec8b30266 0x8ba05cc2230852)) (q (w 0x17721a9c8b30266 0x1452135c41b04d6 0x42a1aac40f09ee 0x3954056812d08ee) (w 0x752056c37900b2 0x22d440d803509f6 0x3944d581b68217 0x1a0427385051032))) (q (q (w 0x4b62dc8301060e 0xd420eac78504d5 0x9ae1828303043e 0x75637d823103a9) (w 0x8c63ff8b5f1259 0x227443289150659 0x14bc2988b08865b 0x9ae135810286af)) (q (w 0x2c2c0ca84a90531 0x714173435986aa 0x19bc1f681b086b7 0x1ec418481d100e2) (w 0x261434b40718196 0xaac00d41b18362 0xcf40db435d942e 0x191c087433d9166))))) (q (q (q (q (w 0x12a42568184821f 0x12a40c2435f8f0a 0x106c1128b5f1616 0xaac135418586ae) (w 0x21444498253169a 0x32c37d891b1202 0x1fb2135c143135e 0x169c2c24363805e)) (q (w 0x127424d4367838a 0x8bc04b80c5086a 0x94c155813b0bfa 0xdd44e5838b113a) (w 0x24d4494892f0a3a 0x2abc06587a11242 0x9ba04bc1430f26 0x4c416f858507ce))) (q (q (w 0xc1434b87810f3a 0x4ee0a187930606 0x7c60e281f10b09 0x4ec0d681a305dd) (w 0x6b628e829504a2 0xda117c3a90329 0x1e7431142118422 0x2f44c8426f8d2e)) (q (w 0x3bc72b40bd804e 0x16e411b80591206 0x22c01b40ef8076 0x28c03d891a8117) (w 0x14c433640a38946 0xd7c0e842378a66 0xd5a16fc0cb044a 0x87c00c41ed83da)))) (q (q (q (w 0x229416388b48033 0x66153801886bf 0x299c0ef81f500b1 0x7c418e41df9c3a) (w 0x24a20fac51d035a 0xc421b4c905069a 0x2dc433d41f583ea 0x17f43078435102a)) (q (w 0x349c432436b8bf2 0x5860b0816510aa 0x229218fc4ad063d 0x7421b6c8ab0b1a) (w 0x3240e8436f89ce 0xd5c54340c98526 0x127c20d8b5f0726 0x128c11242938942))) (q (q (w 0xdee6dd824c86e3 0xc6a004c009006d 0x4dc07980d301a2 0xd7c45a836d082a) (w 0x11046c780470e7a 0xf0a079c1430f26 0x3e007812107b6 0xd3a02ec4a300b9)) (q (w 0x19c36583d5003a 0x1ce47038b5f0942 0x22bc1268a790726 0x269c39688a71156) (w 0x50c5578031008e 0x5541498090803b 0x35c40a781ba8243 0x128c16080a3044a)))))) (q (q (q (q (q (w 0x28e02389a70e7a 0x1cb42be894d0241 0x106c45980cb0f0a 0x892090c047134e) (w 0xe4c382880b0526 0x11c4d3873d0e5a 0x35c20ddc0cb0f0a 0x20b218dc2c70296)) (q (w 0x29e4727892f002e 0x1d2c16881d116be 0x12434e8047134e 0x64a00bc0cb0f62) (w 0x19044a04193826e 0xa1e27d8286869f 0x22bc3ea8dbb12f1 0xcc4ae81c686bf))) (q (q (w 0xa1e2cf82868067 0x1f5440d842904e5 0x30c21b6c8af116a 0x17f431285450546) (w 0x1e6424d843504fa 0x12bc0de81870716 0x5c40c2880f04d2 0x19040f687071282)) (q (w 0x2514129894d09f2 0x15f41af86310af6 0x11c4d3872d0cc2 0x32c3c280490dce) (w 0x11ac27381430f26 0x35c40e3849d03a2 0x376c149803282e3 0x15f4262863b0122)))) (q (q (q (w 0x18e40658785134e 0x71c023872d02e2 0x5440a681531ae2 0x24429482848067) (w 0x269c0b880330c76 0x35c40a68151008e 0x41c6e0403382a6 0x2566e3863b012a)) (q (w 0xcc13d827903a2 0x54c6b8814d02a2 0xdac28e834e8067 0x25141298bd10e0e) (w 0x5441bd86310af6 0x50c3c9805f029a 0xcc0e884e7038e 0xb2a083c1531ae2))) (q (q (w 0xcfc27041718c76 0x1c4c1cc83cb0b02 0x201c27c84af0332 0xdac28e8dcd1052) (w 0x50c3c980470e5a 0x61e129846b09ce 0x2420ccc63b1bc1 0x2f4440085290c76)) (q (w 0x269c0b881870332 0xd5c0e381d1008e 0x54431c80cb0f0a 0x35c4019805f029a) (w 0x61a0b8c10702a6 0x22bc48489710c72 0x5340a8810702e2 0xcc0e881c700be))))) (q (q (q (q (w 0x9e2019c1531ae2 0x7440e38033012a 0x54c6b8814d02a2 0x2560aa857a8067) (w 0x54c6b88151038e 0xce019813d0066 0x41e29481550121 0xf5c72a80ab085d)) (q (w 0x77c00a82350676 0x1cec1b28a5e802b 0xb940d984971976 0xcc1b085b9002a) (w 0x37646de40ab82a6 0x11c4d3817184f6 0x5340a98151030f 0x77e31d80ab037b))) (q (q (w 0x77c01ec03d0121 0x2ac0a6815302a2 0x1d44129878e8157 0x139c3078dbd0656) (w 0x36bc28d8b651976 0xd8423980151312 0x6d40a981510076 0x18e40de80330156)) (q (w 0x36ec06a40158156 0xa940e540ab8faa 0x71401182ef09f2 0xb9c4a0863108d6) (w 0xc0401581c71b22 0x17ac4f6859d081a 0x2fe461887b315c6 0x2b1c16b818b033e)))) (q (q (q (w 0xec0a6805f046a 0x1ddc024869d0dce 0x11c4d38dbd028a 0xcc1b080ab04a6) (w 0xdc00a815102a6 0x10d404780628047 0x10340aa809112fa 0x8c04a81c70516)) (q (w 0x1cf44d38dbd09ce 0x54c0a88015008e 0x8e0198361029a 0x1f5440d841d04e5) (w 0x2340e8402b916a 0x9641738313025e 0x17e12980490d3a 0xdc11a809d0dd1))) (q (q (w 0x17c0cc408d8386 0x55401e405f84f6 0xac0b8808d00be 0x5340118047134e) (w 0x54019815102a6 0xf6320857a8047 0x244598841d0f91 0xde40318641086a)) (q (w 0x139c01e828b038e 0x11c39e89a71b7a 0x54c0a88361002a 0xcc01181b5029a) (w 0x5431c8186802b 0x5340a981510046 0x30c4193864e802b 0x91a011c2530c22))))))) (q (q (q (q (q (q (w 0x94c1b5403381ba 0x17e03f8036807b 0xda031c209006d 0x2a1401b407f840a) (w 0x16e02d8036811b 0xda047c723006d 0x33e401b409185ae 0x2764f38036812b)) (q (w 0xda055cd4d006d 0x33401b40118022 0x3564a98036819b 0xda06ece5b006d) (w 0xefc01b4005800a 0x1860308036825f 0xda0a6cbdd006d 0x99c01b417187a6))) (q (q (w 0x5ee0bd8036830f 0xda0b9c173006d 0x7fc01b419983b6 0x75e0eb8036837b) (w 0xda027c04f006d 0xe8c01b40018002 0x416082803683b7 0xda0efcac7006d)) (q (w 0x49c01b41ed99da 0x7fe5658036824f 0xaba01bc0ef006d 0x19040124015802a) (w 0x35c44a2851681df 0x8163a881490296 0x9440c582150421 0x82602486e71862)))) (q (q (q (w 0x23044628a7105bd 0xb7a11ac015117a 0x229c45588af14f2 0x2dbc29982de84cf) (w 0x1f40b48d710016 0x854104820d061a 0x15f45a6826b0012 0x34c43d082ab0cc2)) (q (w 0x12437387bb0316 0x15f411a826704a6 0x1f43f542678cc2 0x9e612882090446) (w 0x176c182855b03ed 0x9f60d581e7057a 0xa340e8846b04f2 0x106c48f89110afa))) (q (q (w 0x1a746988785125a 0x99c45988c90092 0x51a133c661002a 0x96407d80ad00fe) (w 0x5444f8843015b 0xb8453381c30012 0xcf4142c2e5004e 0x4b417342a584ce)) (q (w 0x6dc01b86fb0dd6 0x9c53381c3002a 0x94c133828505ca 0x9a40564037854a) (w 0xb8401382a5006e 0x99c53380090386 0x53c3ea403785ca 0x2e605c8dbb015b))))) (q (q (q (q (w 0x22bc45580cb040e 0x54099889f1166 0x81e03680c0825b 0x87c10c830304dd) (w 0x32c5a682950f42 0x53c16c421f8556 0x8d62be823484cf 0x81e3308037040e)) (q (w 0x5406582050161 0x198411a82ab040e 0x156c0f981f68163 0x88c6298ae505b2) (w 0x4842358465010a 0x32c14681d10f0a 0x106c00a88c90afa 0x247c01b8661125a))) (q (q (w 0x10641eb40858162 0x128c2b1840d083a 0x2eca058c015113e 0x1c044d384a302d6) (w 0x2c415581b70243 0x2140aa80250b72 0xac420240b1806e 0x1fac20e856303a2)) (q (w 0x244426282ed0116 0x22e023872d0726 0x6cc206836f092d 0x2abc0458027017a) (w 0xe4c2dc857d0286 0x9405888b3123e 0xde042803702aa 0x8a042c30103cd)))) (q (q (q (w 0x7742eb81551a36 0x22e43d086e70f26 0x50c18f81d10d36 0x341c05180cb0092) (w 0x231453888cb0ab2 0x227c42088bd1182 0x2482045c037002a 0x1d443c2892f030a)) (q (w 0x4b414a80cb0612 0xdc2be808b0556 0xc24133892c8117 0xc2437d82b9126a) (w 0x22cc46489350196 0x22e01b80150116 0x2074051c1491399 0x1e8446080eb0046))) (q (q (w 0x1e4c02486e70196 0x227c01b88cb0286 0x128c0c940b1802a 0x2f60aa80251432) (w 0xdc46588bd0162 0x87472340b1802a 0x1d4401a8359022e 0x22d45a680cb052a)) (q (w 0xaac00a883d114e 0x71c0a48dc081d7 0x32c37d832d083a 0x89a08bc0490dce) (w 0x9401787650ac2 0xd4181811702aa 0x32c14a81ef0f42 0x219448a8921169a)))))) (q (q (q (q (q (w 0xaac04585cd002a 0x34bc01b80b101d6 0xdc05880eb0556 0x2c669789348117) (w 0x24442be834d1485 0x232401b88b3126a 0x370a075c0150116 0x15f41a680710292)) (q (w 0x127c25089351222 0x5ae0a4883080e3 0xa8403881938442 0x22cc07580b1149a) (w 0x22c4648037126a 0x150c0864037802a 0x22e033858c80e3 0xca058c1490ff5))) (q (q (w 0x2d7c39c82930992 0x227c46088c5044a 0x1e143a88145002a 0xce023872d0196) (w 0x1e4067814f0ff1 0x88c10887d50316 0x1243738251042a 0x29e40458b5e819f)) (q (w 0x22ac457824d0686 0x32c3a8883d114e 0x22e023873d0e5a 0x33cc61881fd03d5) (w 0x1cb402486e704a2 0xd1c2a540eb808e 0x71c24e848b0912 0x2abc147814f1ae2)))) (q (q (q (w 0x12086c29f0286 0x70c545825901f6 0xa4a0d9c29b17b6 0x1e143a8810d0b1a) (w 0x11c39e872d0196 0x6ac0ea41dd844a 0xd5c0ee803103d7 0x32c3c286450afa)) (q (w 0x50c55780490d3a 0x18ec01280eb04a6 0x131c0494031827a 0xe4c39c81bb00ce) (w 0x1fc420d822516be 0xaa401888071006 0x9409e857d01d6 0x1cb406587510c76))) (q (q (w 0x6cc0284031808e 0x43400280e30292 0x1c14186880b0412 0x2c48d8db90e1e) (w 0x15f404582530062 0x18ec012813d0012 0x11c39e80490dce 0x4f42be8033006e)) (q (w 0xc601b863b004a 0xce299852d0bf1 0x33c111807d0fa9 0x38fc40d405184a2) (w 0x5444f80f704a2 0xdb2033c0cb0df6 0xaa43fc8149029e 0x22d444f88af00ce))))) (q (q (q (q (w 0x1f5a033c031002a 0x24e40e808b8296 0xb1c067c2930319 0x23144658a71044a) (w 0x32c3c287511182 0x1fb2075c0470e5a 0x944104822300fa 0x8945af846b04fa)) (q (w 0xd34490892f0836 0x1a743c9803301d6 0x1240a187510f0a 0xdc2be80150196) (w 0x4f403382530062 0xb1c45d4031806e 0x32ea033c8cb14e2 0x2040ab83010c5e))) (q (q (w 0x3b40e18e5505ce 0x3ae5bb85b914ce 0x3b41e582cf189d 0x3b65bb85b9132a) (w 0xae0a4814f0055 0x1cf438287f901da 0x22ac1c980470e5a 0xdc31d802505ca)) (q (w 0xb343eb40ed8062 0x1fec0a4814f1c46 0x3de0128a190e0a 0x1fb4382814f1021) (w 0xd34490802f056e 0x1e4c075803301ee 0x11c0a1869d0e7a 0x94172857d0092)))) (q (q (q (w 0x5407682530c76 0x632017c031006e 0xdc45388a501e6 0xc4172802f004e) (w 0x1cd4166809281d7 0x1ec445d88cb09da 0x1d2c024869d0196 0x63c34b4093808e)) (q (w 0x2241598c31060a 0x32c37d809b0552 0x1e4c01980490dce 0xd8a044c2530286) (w 0x224408814f0c76 0xd34432892111fe 0x50c3c980330126 0xbc01380eb04a6))) (q (q (w 0xb9401b857d002a 0x9e01b813d0062 0xbe5b18a991021 0xd4c1bd82970159) (w 0x22bc00a889f1166 0x2c440e403194f2 0x22ec112894d0962 0xde46488c514e2)) (q (w 0x2312049c641004d 0x9e204dc8c906e2 0xb04430892d03d6 0x34c404d853d0afa) (w 0x1e4c01980490d3a 0x9c01882530286 0x2c66b880ad802a 0x2b428782ab0519)))))))) (q (q (q (q (q (q (w 0x1d4403e82310412 0xc404d8d310162 0xc60498025002a 0xc0c0d1815f06a1) (w 0xa541288c31060a 0x1e4c01980490dce 0x672049c2530286 0xa9c15081ab10c2)) (q (w 0xcc1a680930556 0x50c37d869d0f26 0x2b61298d310092 0x6dc32081210049) (w 0x10744a840b18b72 0x52c3ea81491b76 0x3ae00a81331166 0x3ac01a81b91035))) (q (q (w 0x4cc05888b50c22 0x5401388b3113e 0x2c6c65d40b18062 0x945b2834109ce) (w 0xec0ff864118fa 0x33cc0a4875a81d7 0x128c32887ab0dce 0x190446580250c22)) (q (w 0x28e46480a301d6 0x6a415d825f03c1 0x34461886530602 0x1a744a38cbb01a6) (w 0x1d5430781c90dce 0x144c162875d0ea2 0x945b284a309ce 0xec0ff864118fa)))) (q (q (q (w 0x34642082530a7a 0x232c71183490049 0x2da068c0d10c82 0x16644dd84d501ae) (w 0x2ec0e18005001e 0x9fc14182e701f6 0x3e00a830105d2 0x26445c0807f025d)) (q (w 0x155c06c899514ce 0x17e432688bb0a36 0x32ec02c860f1942 0x1a745088947001e) (w 0x144c3ae87510eaa 0x945b284a309ce 0x16e40ff864118fa 0x94c01380150076))) (q (q (w 0x232c02e8024801f 0x3444e6800f0c82 0x9c46480a3103a 0x2b40588031002a) (w 0x9c29e857d0162 0x3c0da8026801f 0x3c31c8026801f 0x22b400e818c801f)) (q (w 0xdaa00ec12d001e 0x29c456081d109ce 0x2462013c1430f26 0x1d444918927030a) (w 0xf2018c0cb0f0a 0x247a01ec1430f26 0x139c064405984d6 0xc402c851d007a))))) (q (q (q (q (w 0x7412980270cc2 0x1ea02ec015001e 0x1d444918919019e 0x11c39680cb0f0a) (w 0x9b467940a3898a 0x1e6c01281310912 0x1a641d681890c76 0x11a427381d100d6)) (q (w 0x1b9c2fe85f9007a 0xcc0a287770092 0x19840a1879304a6 0x53c3f1403d8c8a) (w 0x7541548223100e 0x59428e891b0126 0x28c32280cb007a 0x94c00a802700ba))) (q (q (w 0xe7a013c01d001e 0x50c3c980370c76 0x8641818316806f 0xa540af8191013e) (w 0x1b9c6188cf304a2 0x1e4c12980330092 0x32c37d80190286 0x9841c7816e8033)) (q (w 0x6432482a911fa 0x1d4403d841b0426 0x17f423480330196 0x94c0a187930bf2) (w 0x14740a287770e12 0x1b413a403d80b2 0x7c46d0403d807a 0xc445d186151616)))) (q (q (q (w 0x324384803d125a 0x1ddc55780cb0ea2 0x17e42fe8469028a 0x50c3c980590a3a) (w 0x20aa018c03104a6 0x8ec404803d8292 0x248c48c88f70112 0x1e4c129803310aa)) (q (w 0x6243cd405d8286 0xa8401281310942 0x84c38480190c76 0x17e4234807b16be) (w 0x32c3a8851d0bfa 0x94c01981450eee 0x6632281430f26 0x13ac0b784e9045d))) (q (q (w 0xa8420d8b5f1742 0x24c11681d511ea 0x32c3a8801910a2 0x50c3c982530066) (w 0x246a00cc05d0c8a 0x1ddc557885903ea 0x1e4c1298033028a 0x191402e80190286)) (q (w 0x198401380370062 0x74129800f002a 0x3ec08983368033 0x139c09a4027802a) (w 0x2ba45af85fd0796 0x232c46288c31582 0x50c3c980cb0ea2 0x6a018c1450eee)))))) (q (q (q (w 0xd7404b80590046 0x32c3d0801506e6 0x50c3c980490dce 0x2d7a011c253001e) (w 0x10d4065875105c6 0x50c3c9851d0bfa 0x864191403784a6 0x24840ea82a116b2)) (q (w 0x58401b8093045a 0x19141b480cb0f0a 0xa641d68a74806f 0x2846d08227034e) (w 0xa9c347869708d2 0x17e41098d910542 0x1cc40f883550bfa 0x24bc188851d0612))) (q (w 0x8c01b88591236 0x1cb406587510df6 0xcc0a28777008e 0xc41b481430f26) (w 0x6400a8253004e 0x11c01d001e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117019713731657843),(1,52174227224088951577941800193437548550),(2,10336018567),(3,96723363845208145460150384),(4,15772467339),(5,16107331696),(6,98967590600839),(7,15772106807),(8,98967590600846),(9,98967590600851),(10,1581242),(11,9298239996919433887851),(12,9335133491663922421815),(13,623996741834561727563032961079),(14,8855473085557179367479),(15,58830448975883),(16,1040449174217523315),(17,8855473103703886422071),(18,1753174),(20,69520318695538267999698986),(21,138550948601914),(22,7084387457061372788762),(23,9297843596031062106160),(25,203417369485362),(26,1135012671697158205),(28,175926223011888),(29,139104395567159),(30,128653128974364),(31,13318999609771288756258),(33,9187428918740993122419),(35,428),(36,432),(37,13208386729564038815782),(38,170161124192880507379636556270046649131042),(39,15503540359),(40,56219219968089820584411191),(41,102815948292238),(42,12550774955),(43,76473745654644329338511513),(45,96768433021074),(47,1171595),(48,132506923622573),(49,11476983951),(50,2535598340524442599377112110948386),(51,1135039062124003392),(52,16174686353),(53,753752),(54,544997683157803063),(55,1441281085924712504),(56,846787560751523624636607946777),(58,76170960698348613127061642),(59,129205167079578),(60,1396146674501730326),(62,1187983),(63,11879669903),(64,16174686377),(65,106394327545145124940087408),(66,12684107824),(67,614082941629129016219057700893),(68,284757342233092727758249017369),(69,105563652882448),(70,11409891470),(71,1058470171877269642),(72,1053944579198648455),(73,4243210539853276446775),(74,103366643785875),(76,1116998266543276096),(77,1117024661868830784),(78,12550586507),(82,846779544618713202),(83,138553095594000),(85,128108541116586),(87,175926223011896),(89,117653314789399),(92,1020137552634703246628955365434),(94,69520318740581963539447872),(95,65288783476244755810246792),(96,933974),(97,134700644655253),(99,4132543599405718667321),(101,413),(102,1058470169796780186),(106,129758144512187),(108,139103053766856),(110,132502493708423),(111,517973337956999210),(112,1396146674501828646),(113,1396146124410372118),(114,85771571306524),(115,891425031574052344718489354278),(116,68723839205405),(119,1892438),(120,98968060395688),(127,83016886444082),(128,8486484121854327742506),(129,1441218405574606903),(130,16980123835),(131,1585369331066863641),(133,76169411023201243193303098),(135,4126125181971113040739887219135237296162021426),(138,1139513520599122034),(139,5111781285834620252854316712861755),(140,4612231017211802509372),(142,76171477085575588698849338),(146,98967590625448),(147,74961887304772047755853944),(148,108211921663782136115421222),(152,921139219441970303187357696050),(153,1116998273186873401),(155,8389353560),(156,1121498023584948377),(157,33067857354168633469377840186987115144480955891746),(158,2039922),(160,66528238829624),(161,420),(162,416),(166,126455246864518),(170,1761394),(172,562985691509088281),(173,424),(176,1135035756541599779),(177,100954604150796854938796046),(179,98967590600871),(180,94018043199622),(181,136349710483484),(182,124804368777350),(184,8670811972445465002098),(185,9150620991289979781240),(186,14905419600110310195234),(187,1823976541990764550),(188,95117554827398),(189,9298217485518836818062),(192,129205166882958),(195,1135039063265132731),(198,2039894),(201,1116976828616999000),(202,1837523629186318408),(203,12953460909),(204,136351992373368),(205,8486484121852985401369),(207,126455112851590),(210,1612345298024603689),(211,1751918947952836614),(213,6368961373795884011951493940174897),(214,4036603680928788265304912242890047220538081314),(215,11409866894),(216,306084846928036256627459973148713239285882166704406562),(218,1892466),(222,10335994001),(223,1139477232084328504),(227,720976),(229,299613227610234533879222730786),(230,517972787932479526),(231,129205234262170),(232,753744),(233,837753101695549498),(235,132506587717805),(236,15772115115),(237,12550496371),(239,1053944579198648486),(241,59380809293866),(242,70730646787462470421659686),(243,4362567728),(244,102816485367922),(246,127006546411689),(252,1837523629790265373),(256,37481165033591828967620695),(257,119857035821072),(261,279804675123404139547209375778),(262,11812552870),(263,66527433523256),(265,1630361895557357579),(269,623994323982949520452337795132),(271,20605488388512722830974286035348283426),(272,8389328925),(276,1761467),(277,9150454358654194155688),(281,136905372598441),(283,208915598712892),(284,132502762373262),(286,70730646814484620961644603),(287,126455649747112),(288,1135026965750415424),(289,1441288230401482800),(290,50583642456090),(291,517964540790104090),(292,1837523629521862681),(296,4362534960),(298,70730204092626300297543706),(299,1441218405574451217),(300,517946396431958042),(302,842271545871089778),(305,1837523629521952844),(312,134705409581170),(313,8389263389),(315,986372986695770134),(317,138548935262296),(320,508963388580306958),(323,14020088508102268641309),(325,119857237590104),(328,981902380739747955),(330,4362567736),(334,563012082002829371),(343,54),(345,1441187618846318617),(346,70730646931578211273465906),(348,96723216019005593306497079),(349,1414163272303001611),(351,2434136759790973803798492227059736),(353,14161436786),(356,1117012564825006160),(360,138553096110173),(361,102815814008966),(362,129205166981262),(364,1116971880008917052),(365,6369290704535133238451958136061979),(366,1085464275340427320),(368,136354878636147),(370,15436898419),(371,1414163272303001642),(373,96723363845204846925267050),(376,70730278001254219290083443),(378,12684107832),(379,12550758539),(389,102814673100915),(390,1171591),(395,247603725516224686323537100806),(397,131951932448859),(398,276899572657911084732245871725231149004965029429477410),(400,846823530906563873359207784503),(402,2515266397298923014271456770277404),(407,563016481593057340),(412,16174629009),(418,129205167005838),(421,562985691509047338),(425,74960485203562972303597626),(429,11585037196439035723821),(430,5111781310923889613348691241279543),(435,13356005718149585920045),(436,76170960229920369703084087),(442,9298276032309361516649),(443,8670987648570161209459),(459,846779546363838579),(462,1053962719663906930),(466,70730646814484620961644594),(467,869297544567668850),(478,1139513521673158771),(480,8892123369431062618246),(483,75264635254997320633229446),(484,9298240006267967209642),(492,116010557792371),(506,121510666264714),(509,9298244509318241452204),(528,13577366650333239451665),(531,896338109720888330699430953002),(537,14295900304),(550,1121524964773806215),(562,136347495137296),(619,1139535512979595432),(621,120960977551507),(660,193519885615129),(695,13282196226605859799080),(701,136353804386393),(710,12618090917005437362198),(733,13873086586885323587700),(762,100953940049995807582715918),(784,13724918087124272185396),(839,14315123789751604543522),(843,15089887040847405711394),(844,1630361895557537869),(846,3547451),(848,14499591230488700059682),(850,9335151511563211866284),(857,3186971),(862,14794739135668052885538),(865,102816485294234),(883,3547447),(892,1035908187906162790),(897,3547457),(898,1540278906014588953),(918,3514703),(920,1441220604597854264),(926,3514711),(928,129206173704365),(933,3514715),(941,864774697177841687),(946,13872496536164938293303),(955,3416427),(956,3481963),(969,3449203),(986,9335174029561348718773),(989,11437526296992653131814),(998,8634112156672665083962),(1005,70730646931632092510421006),(1023,193522167414871),(1058,1053962721878532243),(1061,981864992377716826),(1077,32040223802813787805122570),(1105,1117010367815032890),(1127,12987642871351694524560),(1200,3481959),(1208,1080983767806247005),(1220,124806650757288),(1254,136352327991353),(1263,120409073827982),(1264,102814740168794),(1279,8486340029205837258813),(1291,1117024661869035577),(1292,1035945574924869696),(1294,1053962723422060682),(1296,1116998822876577960),(1309,8053899350),(1310,9150639008432972570679),(1315,12765664863547799822362),(1316,11806479223652350386231),(1318,1116976274834137143),(1320,1139547609687875765),(1325,132506990543017),(1326,129207784136843),(1336,131954280898624),(1350,11585073225236054728730),(1367,3449191),(1376,8634112159971199967296),(1392,120409141239986),(1428,23624032348),(1431,8043483057952845250653),(1432,1540278906819895321),(1446,66524816007216),(1452,1657393389933256808),(1457,68723839295536),(1488,123616834470152191827386402),(1497,193522167373904),(1532,128108541042822),(1548,98416425255046),(1560,11437499272096421175334),(1562,1085473625619234989),(1566,120410684416142),(1586,9298280541963685331113),(1587,120409074057386),(1598,864790096045736000),(1627,1139547610761617589),(1631,1558304301117038618),(1632,139100838273117),(1657,11437499272096421175318),(1658,1139513522210095258),(1668,1504258906229186574),(1688,3383355),(1693,76169411027718040785748122),(1706,9187577559522083152025),(1711,35738087718941),(1714,6789090952341407989849),(1719,12987642871347533709399),(1720,16107307089),(1724,1116971876787626000),(1735,203417369329699),(1736,517946946456313882),(1744,594245071879327059109264850984),(1757,1116994972370542650),(1760,1135043455740772441),(1763,1135039057962598493),(1765,1135024764043100249),(1777,981870490338172944),(1790,1117024663345430617),(1796,579393721486876025016562384936),(1800,193521630535709),(1802,981890282352779328),(1804,138549002207256),(1807,9335137990317962666160),(1809,1135012669683376192),(1820,11437733490063571353655),(1858,105562780606528),(1862,9298023770806375309376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457737 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x23fc00b80891c31 0x9e00783691242 0x9c21080a70539 0xda4065878502c2) (w 0x6400a802300ce 0x5a013c01d001e 0x9c49788f90636 0x54011806706d2)) (q (w 0x5e00e800f0032 0x1bec08182db1b21 0x3c024869d0196 0xa043f2401984a6) (w 0x26c077401d9232 0x5c31c8015002e 0x4cc02880ee8047 0x22bc0118017002a))) (q (q (w 0x9c31c8016804f 0x2934183816a804f 0x14f404982ab0032 0x5c01386390063) (w 0x2e41a940178046 0x32c00a889f1166 0x9e00b813c8047 0x1882011c8af0046)) (q (w 0x804060403788da 0x5445e88c11192 0x5c06040518cc2 0x1194111824280b3) (w 0xae202ec12b0292 0x20c418382d9029e 0x32c37d806d00ba 0x14402c80150046)))) (q (q (q (w 0x5c0aa4051802e 0xfac23781ca80b3 0x2ecc3b2814100bb 0x1640128dfd0ffe) (w 0x2d3408181ef0606 0x246c462892d142e 0x1bec011805110b2 0x5406587a10ea2)) (q (w 0x6d2028c017036a 0x9c0284067802e 0x24541ba821e804f 0x5c1ae801b0e62) (w 0x32c37d800702c2 0x6e00a8023001e 0x232c464855916b1 0x1c175801b1182))) (q (q (w 0x9c06586fb0f0a 0x1e0338015001e 0x5243fd8a71020d 0x1d443d88287103a) (w 0x231401180170196 0x9c465800f1186 0xe442a5401b802a 0x38242e889190322)) (q (w 0x194279886b0006 0x58414e8219009a 0x50c55780490d3a 0x1ec4184823716c6) (w 0x1bec39882a70542 0x88c01c40038196 0x5240a780350fda 0x119c1054039802a))))) (q (q (q (q (w 0x1ac1598b310a52 0xe401788111b96 0x6c0118059004a 0x1cf406587510df6) (w 0x24bc48a8865008e 0xa24094402f804e 0xaec2e887631232 0xc0268ba100ca)) (q (w 0x2abc024869d02c2 0xc2411b8b630286 0x1bec39882a10f62 0x11b46d040038196) (w 0x19bc10b83ad0846 0x371c3f3822104e6 0x1ec40a4814f105a 0xa9c1508b630612))) (q (q (w 0x202c06586fb0e62 0x6c017800302b2 0x8c01380070c8a 0x6c2001c00f002e) (w 0x1e13184a1093e 0x38e2001c0670005 0x1a40a781df139a 0x54001889f001e)) (q (w 0x71418782e6802f 0x2304560810e8037 0x9424e8641074a 0x31420e8bb3038e) (w 0x34c43a8825319e6 0x2abc02486e7113e 0x5400781430f26 0x1924320823c8047)))) (q (q (q (w 0x10745d981c7004a 0x34c43a888c90046 0x1b9c00b87d7113e 0xc01d800f0092) (w 0x53c7424017802a 0x83c03880788047 0x8c4e687fb0eb6 0x11c373873d0132)) (q (w 0x9446084a30092 0x232400b8155036a 0x108c0e84017802a 0x95c34b81f9032a) (w 0x52412787d51036 0x12a425687bb029e 0x77c16e818b1b76 0x1bec373821503de))) (q (q (w 0x32c0248b4d052a 0x3c00180170076 0x4cc45988a7107a 0x8540ef4023802a) (w 0x1eec5a680278316 0xc740d6402f801e 0x249c430891f0a3a 0x173400c8305005e)) (q (w 0x1b9c00b803b0cc2 0x5143bb8aaf0092 0x94c0a187930066 0xc4001800f0046) (w 0x2eca011c023002e 0x228c0df402f881a 0x5c00a88b30266 0x17aa01cc02302aa)))))) (q (q (q (q (q (w 0x77c0488bf9005e 0x32c5a68751042a 0x940da803b001e 0x5c001802302aa) (w 0x1c140a4880e805f 0xbc39e891f0726 0x55401281b5008e 0x128c16e402f8046)) (q (w 0xaac0018b4d042a 0x13e4063404d804a 0x152c0e881c709ea 0x53c6bc818b083a) (w 0x85415c829503be 0x357c18386fb155e 0x20c406581430726 0xe4017804d123e))) (q (q (w 0xec2e6800f002a 0x55401281b5002e 0x6fa00bc0230006 0x93c19240238946) (w 0x62c0cf80e10342 0x8540f781df0122 0x1984007829504a2 0x227c453883d0076)) (q (w 0x1243738003002a 0x5243fc82a9027a 0x4ac00a889f002e 0x15ba017c0170c72) (w 0x12c0d083ab007e 0x2440c5819f03ca 0xc6418a821503be 0xec2e6829504a2)))) (q (q (q (w 0x22b4453883d0c8a 0x2abc4558015113e 0x5c007813d0286 0x85c3ea40398006) (w 0x1fe418c814f03ce 0x1f3401c82a9063a 0x50c5578793027a 0x19842e6800f1156)) (q (w 0x229c41e80170c8a 0x206c0018015113e 0xbe00b8639005e 0x524679875b0319) (w 0x2840844039802a 0xa412c84cb003e 0x1e6435986bd038a 0xa8c15681310f2e))) (q (q (w 0x4ac0a487fb0072 0x12437386450cc2 0x17f446188410066 0x94c00780151582) (w 0x7e00b81430f26 0x9940d387970261 0x77c0408c7d0426 0x33cc0c58191013e)) (q (w 0x191401d86611862 0x5143bb80490dce 0x5400788c31082 0x50c3c982530bfa) (w 0x1af2014c0170006 0x69409887990036 0x7c40e802904da 0x230c1d288c11582))))) (q (q (q (q (w 0x198400780151082 0x2abc024869d0c8a 0x50c3c982530066 0xc7200dc02f002e) (w 0x9c128401f86b6 0x1b9c01d800f1862 0xf2013c0030092 0x3c0d588091abe)) (q (w 0x94c01980490d3a 0xa615481430f26 0x1a7428e813b003d 0x5143bb8aaf0092) (w 0x50c3c982530066 0x34c071401f854e 0x1a3c0c581a71476 0x85410b80fd03be))) (q (q (w 0x27fc6af8a8d0576 0x53c3f181491052 0x1734007801f100e 0x1b9c322803b0cc2) (w 0x94c01980490d3a 0xc00b81430f26 0x9c15382a90542 0x38c31d80b28073)) (q (w 0x57c6c78851039a 0x6c01380290072 0x1e4c02486e704a6 0x4f400b802f0286) (w 0x5e00b8639002e 0x4746dd81490215 0x6e00b80151166 0x9e4648e8d0749)))) (q (q (q (w 0xc2401a81171269 0x6c12980270032 0x5c00a80030b9a 0x2ca42f44019801e) (w 0x70c06f859d0cd2 0x94410a8c65047e 0x32c3a886fb015e 0xaa401587f88037)) (q (w 0x227c45588b50036 0x3c00b8015115a 0x248200dc0030032 0x8fa00fc865003e) (w 0xd2c10a81c318ca 0xc5a00fc01f16c6 0x6440c7809f0426 0xd9c4208c3119e6))) (q (q (w 0x5c00a88c31196 0x2840bb4027801e 0x2104129802d0576 0x1a641244029802a) (w 0xa4333806b0a2a 0x1a5c3b780e70322 0x69415f81750d42 0x18641b385fd004e)) (q (w 0xe944608ac11196 0x1d442e688411186 0x12434e86e70196 0x19140a28777155e) (w 0x50c3c982530066 0xc00b80190036 0x6b2013c015001e 0x1bec398809310ca))))))) (q (q (q (q (q (q (w 0xcc0a287770196 0x7c0a1879304a6 0x6c129802706d2 0x3c00b80030b9a) (w 0x502001c0190c8a 0x5246dd81d30cce 0x22cc0998103006a 0x5444f80cb0df6)) (q (w 0x4f400cc017116a 0xc05e401b8006 0x5c00a88cb117a 0x7c09e88c8803f) (w 0x1aa00fc003002a 0x16ec10781c700ba 0xd418181491b82 0x24d41558103060a))) (q (q (w 0x1bec00a88651242 0x6c00b80cb0f42 0x1c0124027803e 0xdc33784f702aa) (w 0x1fac10b86bd0f32 0xa84153814f0326 0x2d8c39888610572 0x9c18482371492)) (q (w 0x1bec001801505d6 0x3c00b80cb0f62 0xc09e801f0036 0x388c20e808a8007) (w 0x32c3a880990ffe 0xc32080251192 0x6d2003c017002a 0xc00380190062)))) (q (q (q (w 0xe15780030c72 0x201a003c58d1095 0x201a007c7c91a12 0x287200ac8010b1a) (w 0x1b0c17f830b07b2 0x96c00140178006 0x6e0f480028033 0xa00fc3310005)) (q (w 0x974001402783b2 0xae09180028053 0xa016c11f0005 0x46c001402f8222) (w 0xce17c80028063 0xa01ac2fd0005 0xbfc001403785f6 0xee02a80028073))) (q (q (w 0xa01ec2f70005 0xcd4001403f8652 0x13619980028097 0xa028c2f30005) (w 0x2944001405593c2 0x1764ef800280b3 0xa032c30b0005 0xb540014067811e)) (q (w 0x14e029800280d3 0xa038ccb70005 0x254001407999ea 0x22661a800280f7) (w 0xa045c09d0005 0xe5c001408f9a76 0x24e0e780028123 0xa03bc0770005))))) (q (q (q (q (w 0x21140014095819a 0x26606a8002812f 0xa04dc3450005 0x15c001406f80de) (w 0x27626b800280af 0xa04fcae10005 0xe9c00140a1877a 0x29e0b880028147)) (q (w 0xa056c1870005 0x5cc00140af82f6 0x2ce36180028163 0xa05cc1990005) (w 0x45400140bb98ce 0x3061698002817b 0xa063c1d70005 0x8a400140a5814a))) (q (q (w 0x600080028193 0xa066c1db0005 0x41400140218042 0x3460c08002819f) (w 0x42001c1270005 0x460598053011a 0x179c26d83f705e1 0x4c04085771c3e)) (q (w 0xdc09e863b00f2 0x20652e806680a7 0xb94040806500cd 0xaac381806e80cb) (w 0x24d446580498092 0x12445d4067913a 0xaac011404991fa 0xfea037c8fd1176)))) (q (q (q (w 0x1ea055c0c70156 0x233a009c0130096 0xb82025c15102a6 0xc34068407b8192) (w 0x8a053c009014e 0x8e49388c3147a 0x128c2bd80050005 0x2ea001c02b0192)) (q (w 0x22c161830d02d2 0x139c06284df00ba 0xe74001806b04ee 0x29c06480250056) (w 0x1a0a001c07b0056 0x26242e0874107ea 0x274019801b04e2 0x25842a6891e8037))) (q (q (w 0x9140ad84a3090e 0x2bc0248067026e 0x26c0c5801b05a2 0x146c0b6830d00d2) (w 0xbc018805b0102 0x9c00480a701f6 0x1ec0648025055e 0xbd401b40098006)) (q (w 0x3fc249824b1432 0x51c2bd89cd018a 0x1cf4012830d000a 0x2a00dc0c9008e) (w 0x78c20d859d14b6 0xb24011806f081a 0x30405e80790026 0x324012801b0052)))))) (q (q (q (q (q (w 0x33c004800300f6 0x3852014c03d0386 0x2c418087ff0206 0x6c01480a5017a) (w 0x33c001807b004a 0xabc06587510df6 0x330465f40298192 0x144011806f03c6)) (q (w 0x11c3a580250386 0x1b4190402381f6 0xa2c70a8339029e 0x32c3a884a30ffe) (w 0x32fa019c0470e7a 0x23f4493883109de 0x3ec01780230066 0x11c3a582af0052))) (q (q (w 0x2400180c9004a 0x40c1204009819e 0x35c06040238946 0x2c415c81470053) (w 0x29418080230172 0x12c37d807b0036 0x240658751004a 0x1aa00dc0030192)) (q (w 0x35bc168814f0af6 0x94157801b005e 0xc00480cb0ea2 0x10cc11940038192) (w 0x19e409f850d0792 0x25404c84df01e2 0xb941bb807d07b2 0x34403b80930166)))) (q (q (q (w 0xc0648027014e 0xf2c20340098056 0x35c402180d909b6 0xc00f80530026) (w 0xac04b81bd08a2 0x30f403980b5013e 0x1141be80748027 0x9ec0bf849d01f2)) (q (w 0x52409c8013011e 0xabc598800f02a2 0x2a461e81bd00e6 0x287404b8435016a) (w 0x5c066803b0182 0x1cb401580250006 0x2406480470e7a 0x1132009c003027a))) (q (q (w 0xc00480130056 0x4e03280a68013 0xa4423b83c701f1 0x88c6f1401b8152) (w 0x742ee8515084e 0x155c2bb800b1ae2 0x49405b80f50382 0x5240a3807300f2)) (q (w 0x35c2005c1390386 0x762fa860f1aaa 0x92c00c82b5024a 0x1fc09c801b0016) (w 0x32401d80c100c6 0x1f40398003019e 0x7415a400b828e 0x2cc050824b01e2))))) (q (q (q (q (w 0xa2c24e800b0072 0x1d4401280030292 0x11c39680cb0f0a 0x24009815b0ef2) (w 0x51c03e80730192 0x66252819a8017 0x2c039807d001d 0x64023872d028e)) (q (w 0x2e06480250012 0x306400a80290071 0x1cf4066800b018a 0x940048019008e) (w 0xf0405f400b8192 0x30403f8139024a 0x85407487da8037 0x31c119801b0156))) (q (q (w 0x7442068d7101ca 0x52413d82d1093a 0x1f40b1800f02a2 0x1cb4001814700e6) (w 0x240098019008e 0x2e00580c9004a 0x53402f80070df1 0x31400a80d70182)) (q (w 0x1cf401280190016 0x4f400480c9008e 0x6400a40078006 0x51c062813d0017) (w 0x1c39e830d000a 0x3240128003008e 0x19409e40058012 0x291a003c0090006)))) (q (q (q (w 0xbc07d8055165e 0xa2a007c031005a 0x53c09c80411aca 0x1fbc70888008027) (w 0x30c00980158106 0xbc3da86a5001a 0x4e02880cb0ea2 0x1674123810111ed)) (q (w 0x6e02c807109ce 0x2e06280db0015 0x6c00980dd0019 0x6407d81c30076) (w 0x1d2c007800b061a 0x32401280470e7a 0x88c04280908017 0x139c6f1897100b2))) (q (q (w 0x52006cd7103a2 0x32c3a8800d029e 0x57402b8166801b 0xce402d81af011a) (w 0x95400580a1001a 0x3ec0188003019e 0x3c1868019005e 0x1400380470e96)) (q (w 0x1e06480250012 0x91c20e82031001 0x6400382d103a2 0xbc07d8009004a) (w 0xc09e80c9000a 0x227408c88968007 0x832002c89b112a 0x12003c1fb0aa6)))))))) (q (q (q (w 0xc0405c821b0206 0x2062002c0350022 0x2644d889d010e 0x2e465832f1175) (w 0x2e00582ab0529 0xa006c1b50005 0x40da400f8c72 0x4e001803b0023)) (q (w 0x840cb803f0455 0xc00981ed001a 0x4051400d8192 0x6001800d0306) (w 0x28405680070121 0xc00980c90042 0x32c37d8004800f 0x840508001000e))) (q (q (w 0x6d400180130192 0x60c00840018006 0x5e2000c0030002 0xb4001803b009e) (w 0x400880058062 0x600186390006 0x3c0be8a210111 0x82003c0010306)) (q (w 0x22006c0c900c2 0xd4180804d0016 0x2e400680170142 0x324010803b0472) (w 0x84002800f000e 0x6d400080c90006 0x6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h23 h39 h48 h55 h59 h61 h64 h79 h80 h91 h95 h97 h111 h112 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2457737 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3930,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1126,(R u39 Z1959 39),(R u123 Z2941 123)⟩,⟨⟨(R u79 Z343 79),(R Z4032 u23 23),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1332 82),(R u98 Z2161 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z626,Z4141,Z626,Z626⟩,Z1500,Z2362,Z3618⟩,⟨(R u82 Z909 82),(R u98 Z1737 98),Z2719,Z3817⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3950,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1201,(R u48 Z2025 48),Z2989⟩,⟨⟨(R u1 Z424 1),Z4051,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1395,(R u48 Z2228 48),Z3361⟩,⟨⟨(R u79 Z659 79),Z4157,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1520,Z2513,Z3672⟩,⟨Z970,(R (R Z1794 u97 97) u103 103),Z2756,Z3858⟩⟩,⟨⟨⟨Z175,Z3987,Z175,Z175⟩,Z1226,Z2076,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R Z507 u66 66),Z4073,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1432,(R Z2272 u112 112),Z3493⟩,⟨(R u80 (R u79 Z751 79) 80),Z1545,Z2598,Z3726⟩,⟨Z1021,(R u98 Z1838 98),Z2788,Z3883⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4013,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1283 u91 91),(R Z2115 u97 97),Z3177⟩,⟨⟨(R u79 Z556 79),Z4116,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1455,(R (R Z2326 u111 111) u125 125),Z3572⟩,⟨(R u18 (R u1 Z836 1) 18),Z1643,Z2656,Z3773⟩,⟨Z1071,Z1905,Z2901,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3935,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1167,(R (R (R u39 Z1983 39) u47 47) u55 55),(R u123 Z2953 123)⟩,⟨⟨Z359,(R Z4036 u91 91),Z359,Z359⟩,Z1343,Z2174,Z3318⟩,⟨⟨(R Z640 u15 15),Z4145,(R Z640 u15 15),(R Z640 u15 15)⟩,Z1504,Z2375,Z3633⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2726 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3955,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1210,(R u48 Z2031 48),Z2997⟩,⟨⟨(R u65 Z441 65),Z4058,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1400,(R u48 Z2235 48),Z3397⟩,⟨⟨Z669,Z4161,Z669,Z669⟩,Z1528,(R Z2539 u97 97),Z3683⟩,⟨(R u18 Z974 18),(R u34 Z1801 34),Z2763,Z3863⟩⟩,⟨⟨⟨Z194,Z3997,Z194,Z194⟩,Z1234,Z2086,Z3087⟩,⟨⟨Z516,Z4077,Z516,Z516⟩,Z1438,Z2285,Z3500⟩,⟨(R u80 (R u79 Z804 79) 80),Z1552,(R (R Z2616 u55 55) u59 59),Z3738⟩,⟨(R Z1044 u23 23),Z1850,Z2804,Z3895⟩⟩,⟨⟨⟨Z249,(R (R Z4017 u23 23) u91 91),Z249,Z249⟩,(R u18 Z1293 18),(R u34 Z2125 34),Z3197⟩,⟨⟨Z575,Z4120,Z575,Z575⟩,(R Z1470 u61 61),(R u48 Z2330 48),Z3582⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1654 u95 95) u128 128),Z2666,Z3787⟩,⟨(R u18 Z1077 18),(R u34 Z1912 34),(R (R Z2909 u119 119) u128 128),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3939,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1180 u95 95) u119 119),(R u39 Z2014 39),Z2966⟩,⟨⟨(R Z379 u16 16),(R Z4043 u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1352,(R (R Z2193 u47 47) u59 59),Z3324⟩,⟨⟨(R u79 Z647 79),Z4149,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1509,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3641⟩,⟨Z937,Z1756,Z2745,Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3959,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1215,(R (R Z2061 u103 103) u112 112),Z3013⟩,⟨⟨(R u65 Z449 65),Z4062,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1404,(R u48 Z2242 48),Z3439⟩,⟨⟨Z691,Z4165,Z691,Z691⟩,Z1533,(R u34 (R u18 Z2560 18) 34),Z3703⟩,⟨(R u82 Z997 82),(R u34 Z1813 34),Z2773,Z3873⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4005,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1247,Z2097,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z528,Z4088,Z528,Z528⟩,(R Z1442 u91 91),(R (R Z2300 u47 47) u61 61),Z3521⟩,⟨(R u80 (R u79 Z809 79) 80),(R (R Z1574 u15 15) u23 23),(R u123 Z2629 123),Z3758⟩,⟨Z1053,(R u39 Z1866 39),Z2872,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4023 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1306 18),Z2140,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z591 u16 16),Z4125,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1479,Z2339,Z3602⟩,⟨(R u18 Z891 18),(R u34 (R u1 Z1669 1) 34),Z2678,Z3799⟩,⟨(R u18 Z1089 18),Z1929,Z2921,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3944 u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1197,(R u39 Z2018 39),Z2972⟩,⟨⟨(R u1 Z415 1),(R Z4047 u91 91),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1365 u59 59),(R u123 Z2206 123),Z3333⟩,⟨⟨Z654,Z4153,Z654,Z654⟩,Z1514,(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3656⟩,⟨Z950,Z1770,(R (R Z2750 u119 119) u125 125),Z3847⟩⟩,⟨⟨⟨Z146,(R Z3983 u91 91),Z146,Z146⟩,Z1222,Z2067,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z460,Z4068,Z460,Z460⟩,Z1412,Z2258,Z3458⟩,⟨(R Z695 u16 16),Z1538,(R u98 (R u82 Z2586 82) 98),Z3718⟩,⟨(R u82 Z1008 82),(R u98 Z1828 98),Z2781,Z3878⟩⟩,⟨⟨⟨Z218,Z4009,Z218,Z218⟩,Z1260,Z2109,(R u123 Z3105 123)⟩,⟨⟨Z542,Z4097,Z542,Z542⟩,Z1447,Z2311,Z3546⟩,⟨(R u80 Z817 80),(R (R Z1629 u16 16) u64 64),Z2652,Z3762⟩,⟨Z1064,Z1886,(R (R Z2881 u55 55) u64 64),Z3904⟩⟩,⟨⟨⟨(R (R Z321 u15 15) u23 23),(R Z4028 u23 23),(R (R Z321 u15 15) u23 23),(R (R Z321 u15 15) u23 23)⟩,(R u82 Z1323 82),(R u98 Z2152 98),Z3223⟩,⟨⟨Z615,Z4129,Z615,Z615⟩,(R (R Z1495 u95 95) u125 125),(R u48 Z2344 48),Z3613⟩,⟨(R u82 Z902 82),(R u34 Z1724 34),Z2697,Z3806⟩,⟨(R u82 Z1109 82),(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3932,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1156,(R u39 Z1971 39),(R u123 Z2942 123)⟩,⟨⟨(R Z349 u103 103),(R Z4033 u23 23),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u82 Z1334 82),(R u98 Z2163 98),(R Z3228 u125 125)⟩,⟨⟨Z627,Z4142,Z627,Z627⟩,Z1501,Z2363,Z3619⟩,⟨(R u82 Z910 82),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1202,(R u48 Z2026 48),Z2990⟩,⟨⟨(R u1 Z426 1),Z4054,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1397,(R u48 Z2229 48),Z3384⟩,⟨⟨(R u79 Z660 79),Z4158,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1521,Z2525,Z3675⟩,⟨(R u18 Z971 18),(R (R Z1795 u97 97) u103 103),Z2757,Z3859⟩⟩,⟨⟨⟨Z187,Z3988,Z187,Z187⟩,Z1227,Z2077,(R u123 (R Z3068 u91 91) 123)⟩,⟨⟨(R Z510 u66 66),Z4074,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1433,(R Z2274 u112 112),Z3495⟩,⟨(R u80 (R u79 Z752 79) 80),Z1546,Z2604,Z3733⟩,⟨Z1023,(R u98 Z1839 98),Z2793,Z3884⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4014,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1285 u91 91),Z2117,Z3194⟩,⟨⟨(R Z562 u91 91),Z4117,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1459,(R Z2327 u125 125),Z3575⟩,⟨(R u18 (R u1 Z838 1) 18),(R u80 Z1644 80),Z2657,Z3774⟩,⟨Z1072,(R u34 Z1906 34),Z2904,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1176 u95 95),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u123 Z2954 123)⟩,⟨⟨Z365,(R Z4039 u91 91),Z365,Z365⟩,Z1344,Z2179,Z3319⟩,⟨⟨(R Z644 u15 15),Z4146,(R Z644 u15 15),(R Z644 u15 15)⟩,Z1506,(R Z2377 u112 112),Z3635⟩,⟨Z917,Z1746,Z2732,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3956,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1211,Z2053,Z2998⟩,⟨⟨(R u65 Z443 65),Z4059,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1401,(R u48 Z2236 48),Z3399⟩,⟨⟨Z671,Z4162,Z671,Z671⟩,Z1529,Z2541,Z3684⟩,⟨(R u18 Z981 18),(R u34 Z1802 34),Z2767,Z3864⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3998,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1235,Z2089,Z3091⟩,⟨⟨Z520,Z4078,Z520,Z520⟩,Z1439,Z2294,Z3503⟩,⟨(R u80 (R u79 Z805 79) 80),(R u63 Z1557 63),(R (R Z2619 u55 55) u59 59),Z3739⟩,⟨(R Z1045 u23 23),Z1852,Z2805,Z3896⟩⟩,⟨⟨⟨Z261,(R Z4018 u23 23),Z261,Z261⟩,(R u18 Z1299 18),(R u34 Z2128 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z587 u16 16),Z4121,(R Z587 u16 16),(R Z587 u16 16)⟩,(R Z1471 u61 61),(R u48 Z2331 48),Z3589⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1663 1) 34),Z2670,Z3789⟩,⟨(R u18 Z1081 18),(R u34 Z1916 34),(R (R Z2910 u119 119) u128 128),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1181 u95 95) u119 119),(R u39 Z2015 39),Z2968⟩,⟨⟨(R u80 Z388 80),(R Z4044 u91 91),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1358,(R (R Z2195 u47 47) u59 59),Z3325⟩,⟨⟨(R u79 Z648 79),Z4150,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1510,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3644⟩,⟨(R Z938 u23 23),(R u39 Z1763 39),(R (R Z2747 u119 119) u125 125),Z3837⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3960,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1216,(R (R Z2062 u103 103) u112 112),Z3015⟩,⟨⟨(R u65 Z450 65),Z4063,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1406,Z2243,Z3441⟩,⟨⟨(R Z692 u16 16),Z4166,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1534,(R u34 (R u18 Z2561 18) 34),Z3706⟩,⟨(R u82 Z998 82),(R u34 Z1815 34),Z2776,Z3874⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4006,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1248,Z2102,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z532,Z4091,Z532,Z532⟩,(R Z1443 u91 91),(R (R Z2302 u47 47) u61 61),Z3522⟩,⟨(R u80 (R u79 Z811 79) 80),Z1606,(R u123 Z2635 123),Z3759⟩,⟨Z1057,(R u39 Z1867 39),Z2875,(R Z3901 u91 91)⟩⟩,⟨⟨⟨Z300,(R Z4024 u23 23),Z300,Z300⟩,(R u18 Z1308 18),(R u98 Z2145 98),Z3220⟩,⟨⟨(R u80 Z597 80),Z4126,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1481,(R u48 Z2341 48),Z3604⟩,⟨(R u18 Z894 18),(R u34 Z1719 34),Z2680,Z3800⟩,⟨(R u18 Z1094 18),(R u98 Z1932 98),Z2922,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3945,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1198,(R u48 (R u39 Z2019 39) 48),Z2977⟩,⟨⟨(R u1 Z417 1),(R Z4048 u91 91),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1366 u59 59),(R Z2218 u111 111),Z3335⟩,⟨⟨(R u79 Z656 79),Z4154,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1515,Z2488,Z3661⟩,⟨Z962,Z1781,(R (R Z2752 u119 119) u125 125),Z3848⟩⟩,⟨⟨⟨Z158,(R Z3984 u91 91),Z158,Z158⟩,Z1223,Z2070,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z471,Z4069,Z471,Z471⟩,Z1413,Z2265,Z3488⟩,⟨(R Z697 u16 16),Z1539,(R u98 (R u82 Z2587 82) 98),Z3719⟩,⟨(R u82 Z1009 82),(R u98 Z1829 98),Z2782,Z3880⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4010,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1267,(R Z2111 u97 97),(R u123 Z3106 123)⟩,⟨⟨(R u79 Z543 79),Z4099,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1448,(R (R Z2323 u111 111) u125 125),Z3553⟩,⟨(R u80 Z820 80),(R (R Z1630 u16 16) u64 64),Z2653,Z3763⟩,⟨Z1065,Z1898,(R (R Z2883 u55 55) u64 64),Z3907⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z4029 u23 23),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u82 Z1325 82),(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,(R (R Z1496 u95 95) u125 125),(R u48 Z2345 48),Z3614⟩,⟨(R u82 Z903 82),(R u34 (R Z1729 u2 2) 34),Z2699,Z3808⟩,⟨(R u82 Z1113 82),(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3933,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1158,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2947⟩,⟨⟨Z353,(R Z4034 u91 91),Z353,Z353⟩,Z1337,Z2170,(R (R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z628,Z4143,Z628,Z628⟩,Z1502,Z2365,Z3620⟩,⟨(R u82 Z912 82),(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3826⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3953,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1203 u23 23),(R u48 Z2028 48),Z2991⟩,⟨⟨(R u65 Z437 65),Z4055,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1398,(R u48 Z2230 48),Z3392⟩,⟨⟨Z663,Z4159,Z663,Z663⟩,Z1525,(R Z2537 u97 97),Z3680⟩,⟨(R u18 Z972 18),Z1799,Z2761,Z3860⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3995,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1228,Z2080,Z3071⟩,⟨⟨Z512,Z4075,Z512,Z512⟩,Z1436,Z2276,Z3496⟩,⟨(R u80 (R u79 Z755 79) 80),Z1547,Z2610,Z3735⟩,⟨Z1032,(R u98 Z1840 98),Z2794,Z3885⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4015,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1288,(R u34 Z2119 34),Z3195⟩,⟨⟨Z567,Z4118,Z567,Z567⟩,Z1464,(R (R Z2328 u111 111) u125 125),Z3578⟩,⟨(R u18 (R u1 Z840 1) 18),(R u80 Z1646 80),Z2664,Z3784⟩,⟨Z1074,(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3937,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1177 u95 95) u119 119),Z2011,(R Z2963 u125 125)⟩,⟨⟨(R Z375 u16 16),(R Z4040 u91 91),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1347,Z2185,Z3321⟩,⟨⟨(R u79 Z645 79),Z4147,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1507,(R Z2381 u112 112),Z3637⟩,⟨Z925,(R u39 Z1751 39),Z2733,Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3957,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1212,Z2056,Z3003⟩,⟨⟨(R u65 Z446 65),Z4060,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1402,(R u48 Z2240 48),Z3427⟩,⟨⟨Z677,Z4163,Z677,Z677⟩,Z1530,(R u34 (R u18 Z2551 18) 34),Z3686⟩,⟨(R u18 Z983 18),(R u34 Z1810 34),Z2768,Z3866⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4002,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1236,Z2091,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z521,Z4081,Z521,Z521⟩,Z1440,(R (R Z2297 u47 47) u61 61),Z3505⟩,⟨(R u80 (R u79 Z806 79) 80),(R u63 Z1560 63),(R (R Z2620 u55 55) u59 59),Z3745⟩,⟨(R Z1046 u23 23),(R u39 Z1854 39),Z2859,Z3898⟩⟩,⟨⟨⟨Z262,(R Z4019 u23 23),Z262,Z262⟩,(R u18 Z1303 18),(R u34 Z2131 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z588 u16 16),Z4122,(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1473 u61 61),(R u48 Z2332 48),Z3591⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1666 1) 34),Z2671,Z3791⟩,⟨(R u18 Z1083 18),(R u34 Z1917 34),Z2912,Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3942,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1182,(R u48 (R u39 Z2016 39) 48),Z2969⟩,⟨⟨Z402,(R Z4045 u91 91),Z402,Z402⟩,(R Z1363 u59 59),(R (R Z2196 u47 47) u59 59),Z3327⟩,⟨⟨Z650,Z4151,Z650,Z650⟩,Z1512,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3652⟩,⟨(R Z940 u23 23),(R u39 Z1764 39),(R (R Z2748 u119 119) u125 125),Z3840⟩⟩,⟨⟨⟨Z139,(R Z3981 u23 23),Z139,Z139⟩,Z1217,Z2064,Z3016⟩,⟨⟨(R u65 Z452 65),Z4064,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1407,Z2247,Z3445⟩,⟨⟨(R Z693 u16 16),Z4167,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1535,(R u98 (R u82 Z2577 82) 98),Z3708⟩,⟨(R u82 Z1000 82),Z1824,Z2778,Z3875⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4007,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1251,Z2103,(R u123 Z3099 123)⟩,⟨⟨(R Z533 u15 15),Z4093,(R Z533 u15 15),(R Z533 u15 15)⟩,(R Z1444 u91 91),Z2307,Z3524⟩,⟨(R u80 Z814 80),Z1617,(R Z2643 u119 119),Z3760⟩,⟨Z1058,(R u39 Z1868 39),Z2878,Z3902⟩⟩,⟨⟨⟨(R u39 Z304 39),(R Z4026 u23 23),(R u39 Z304 39),(R u39 Z304 39)⟩,(R u82 Z1316 82),(R u98 Z2148 98),Z3221⟩,⟨⟨(R u80 Z602 80),Z4127,(R u80 Z602 80),(R u80 Z602 80)⟩,Z1490,(R u48 Z2342 48),Z3606⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1720 34),Z2690,Z3801⟩,⟨(R u82 Z1103 82),(R u98 Z1936 98),Z2932,(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3946,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1199,(R u48 (R u39 Z2020 39) 48),Z2978⟩,⟨⟨(R u1 Z420 1),(R Z4049 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1367 u59 59),Z2223,Z3339⟩,⟨⟨(R u79 Z657 79),Z4155,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1516,Z2499,Z3665⟩,⟨(R Z965 u91 91),Z1782,Z2753,Z3849⟩⟩,⟨⟨⟨Z159,Z3985,Z159,Z159⟩,Z1224,Z2071,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z472,Z4071,Z472,Z472⟩,Z1414,Z2269,Z3489⟩,⟨(R u80 Z701 80),Z1541,Z2594,Z3722⟩,⟨(R u82 Z1011 82),(R u98 Z1836 98),Z2783,Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4011,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1268,(R Z2112 u97 97),(R u123 Z3107 123)⟩,⟨⟨Z547,Z4101,Z547,Z547⟩,Z1450,(R Z2324 u111 111),Z3559⟩,⟨(R (R u80 Z829 80) u112 112),(R (R Z1631 u16 16) u64 64),Z2654,Z3764⟩,⟨Z1069,(R (R Z1900 u97 97) u103 103),(R (R Z2884 u55 55) u64 64),Z3908⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z4030 u23 23),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1329 82),(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z624,Z4131,Z624,Z624⟩,(R (R Z1497 u95 95) u125 125),Z2354,Z3615⟩,⟨(R u82 Z906 82),(R u98 Z1735 98),Z2700,Z3813⟩,⟨(R u82 Z1115 82),(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3934,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1161,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2948⟩,⟨⟨Z354,(R Z4035 u91 91),Z354,Z354⟩,Z1342,Z2172,Z3317⟩,⟨⟨(R Z639 u15 15),Z4144,(R Z639 u15 15),(R Z639 u15 15)⟩,Z1503,Z2374,Z3632⟩,⟨(R u82 Z914 82),(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61),Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3954,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1205 u23 23),(R u48 Z2029 48),Z2992⟩,⟨⟨(R u65 Z440 65),Z4057,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1399,Z2233,Z3395⟩,⟨⟨Z664,Z4160,Z664,Z664⟩,Z1527,(R Z2538 u97 97),Z3682⟩,⟨(R u18 Z973 18),(R u34 Z1800 34),Z2762,Z3861⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3996,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1231,Z2083,Z3085⟩,⟨⟨Z515,Z4076,Z515,Z515⟩,Z1437,Z2281,Z3498⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1551,(R (R Z2615 u55 55) u59 59),Z3737⟩,⟨Z1043,(R u98 Z1841 98),Z2802,Z3886⟩⟩,⟨⟨⟨Z244,Z4016,Z244,Z244⟩,(R u18 Z1290 18),(R u34 Z2122 34),Z3196⟩,⟨⟨Z574,Z4119,Z574,Z574⟩,(R Z1469 u61 61),Z2329,Z3579⟩,⟨(R u82 (R u65 Z859 65) 82),(R u80 Z1649 80),Z2665,Z3786⟩,⟨Z1076,(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3938,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1179 u95 95) u119 119),(R u48 (R u39 Z2013 39) 48),Z2965⟩,⟨⟨(R Z378 u16 16),(R Z4042 u91 91),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1349,(R (R Z2191 u47 47) u59 59),Z3323⟩,⟨⟨(R u79 Z646 79),Z4148,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1508,(R u48 Z2446 48),Z3639⟩,⟨Z926,(R u39 Z1752 39),Z2736,Z3833⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3958,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1213,(R (R Z2059 u103 103) u112 112),Z3004⟩,⟨⟨(R u65 Z447 65),Z4061,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1403,(R u48 Z2241 48),Z3430⟩,⟨⟨Z681,Z4164,Z681,Z681⟩,Z1532,(R u34 (R u18 Z2557 18) 34),Z3697⟩,⟨(R u18 Z985 18),(R u34 Z1811 34),Z2769,Z3868⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4004,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1239,Z2096,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z522,Z4083,Z522,Z522⟩,(R Z1441 u91 91),(R (R Z2299 u47 47) u61 61),Z3517⟩,⟨(R u80 (R u79 Z808 79) 80),(R u63 Z1566 63),Z2624,Z3756⟩,⟨Z1051,(R u39 Z1855 39),Z2871,Z3899⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4020 u23 23),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1305 18),(R u34 Z2134 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z590 u16 16),Z4123,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1478,(R u48 Z2333 48),Z3596⟩,⟨(R u18 Z885 18),(R u34 (R u1 Z1668 1) 34),Z2673,Z3794⟩,⟨(R u18 Z1087 18),(R u34 Z1922 34),Z2920,Z3918⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3943 u23 23),Z88,Z88⟩,Z1196,(R u39 Z2017 39),Z2971⟩,⟨⟨Z406,(R Z4046 u91 91),Z406,Z406⟩,(R Z1364 u59 59),(R u123 Z2204 123),Z3328⟩,⟨⟨Z652,Z4152,Z652,Z652⟩,Z1513,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3654⟩,⟨Z949,(R u39 Z1765 39),(R Z2749 u119 119),Z3842⟩⟩,⟨⟨⟨Z141,(R Z3982 u23 23),Z141,Z141⟩,Z1218,Z2065,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z455,Z4065,Z455,Z455⟩,Z1410,Z2253,Z3446⟩,⟨(R Z694 u16 16),Z1536,(R u98 (R u82 Z2583 82) 98),Z3716⟩,⟨(R u82 Z1007 82),(R u98 Z1826 98),Z2779,Z3876⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4008,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1256,Z2106,(R u123 Z3101 123)⟩,⟨⟨(R u79 Z539 79),Z4095,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1445 u91 91),Z2309,Z3525⟩,⟨(R u80 Z815 80),(R Z1628 u64 64),Z2647,Z3761⟩,⟨Z1063,Z1877,(R (R Z2880 u55 55) u64 64),Z3903⟩⟩,⟨⟨⟨(R u39 Z307 39),(R Z4027 u23 23),(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1319 82),(R u98 Z2151 98),Z3222⟩,⟨⟨(R u80 Z603 80),Z4128,(R u80 Z603 80),(R u80 Z603 80)⟩,(R Z1494 u95 95),(R u48 Z2343 48),Z3610⟩,⟨(R u82 Z901 82),(R u34 Z1723 34),Z2691,Z3803⟩,⟨(R u82 Z1107 82),(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61),(R Z3923 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3947,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1200,(R u39 Z2021 39),Z2984⟩,⟨⟨(R u1 Z421 1),Z4050,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1394,(R u48 Z2224 48),Z3341⟩,⟨⟨(R u79 Z658 79),Z4156,(R u79 Z658 79),(R u79 Z658 79)⟩,Z1519,Z2511,Z3670⟩,⟨(R Z967 u91 91),(R (R Z1793 u97 97) u103 103),Z2755,Z3854⟩⟩,⟨⟨⟨Z174,Z3986,Z174,Z174⟩,Z1225,Z2074,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z488,Z4072,Z488,Z488⟩,Z1420,(R Z2270 u112 112),Z3491⟩,⟨(R u80 Z713 80),Z1542,Z2597,Z3724⟩,⟨(R u82 Z1012 82),(R u98 Z1837 98),Z2787,Z3882⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4012,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1280,(R Z2114 u97 97),(R Z3123 u128 128)⟩,⟨⟨(R u79 Z551 79),Z4114,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1452,(R (R Z2325 u111 111) u125 125),Z3560⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1632 u16 16) u64 64),Z2655,Z3765⟩,⟨Z1070,(R (R Z1901 u97 97) u103 103),Z2898,Z3910⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z4031 u23 23),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u82 Z1331 82),(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z625,Z4132,Z625,Z625⟩,(R (R Z1499 u95 95) u125 125),Z2361,Z3616⟩,⟨(R u82 Z907 82),(R u98 Z1736 98),Z2710,Z3816⟩,⟨(R u82 Z1120 82),(R u98 Z1949 98),(R u123 Z2940 123),Z3929⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
