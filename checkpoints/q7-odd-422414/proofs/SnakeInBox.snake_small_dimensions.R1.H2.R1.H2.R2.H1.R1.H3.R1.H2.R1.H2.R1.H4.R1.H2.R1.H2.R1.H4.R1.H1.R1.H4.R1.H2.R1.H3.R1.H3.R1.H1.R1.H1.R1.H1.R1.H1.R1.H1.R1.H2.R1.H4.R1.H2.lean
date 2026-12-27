import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2082322 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1482805) (lf 129758144512202) (lf 9518817198302440800262)) (node (lf 12013756563) (lf 68723839311917) (lf 136905641074869) (lf 12013756563)) (node (lf 811043) (lf 15906480269) (lf 3522863) (lf 811043)) (node (lf 129204361715851) (lf 16980353229) (lf 3449251) (lf 129204361715851))) (node (node (lf 13356032135) (lf 1396146674501828630) (lf 139104127639725) (lf 13356032135)) (node (lf 101715094462613) (lf 680003) (lf 136904768684216) (lf 101715094462613)) (node (lf 1368103) (lf 114912656949392) (lf 3547567) (lf 1368103)) (node (lf 15906218125) (lf 1089997568963535010) (lf 9664200720) (lf 15906218125))) (node (node (lf 13624500363) (lf 66524279136297) (lf 132506990739632) (lf 13624500363)) (node (lf 12550627475) (lf 7047028807) (lf 8658067521) (lf 12550627475)) (node (lf 127005338427527) (lf 16443449557) (lf 3244381) (lf 127005338427527)) (node (lf 35737416622121) (lf 128108608643239) (lf 12214337590) (lf 35737416622121))) (node (node (lf 79174434898054) (lf 32439015923739) (lf 134156727763122) (lf 79174434898054)) (node (lf 532509) (lf 13758980235) (lf 3514795) (lf 532509)) (node (lf 15637881001) (lf 136903761928345) (lf 3506539) (lf 15637881001)) (node (lf 32439284441139) (lf 136904835915945) (lf 16912449600) (lf 32439284441139)))) (node (node (node (lf 1204363) (lf 12685058227) (lf 129207784521898) (lf 1204363)) (node (lf 86321931657363) (lf 139100906021037) (lf 9298276040562678857908) (lf 86321931657363)) (node (lf 1859747) (lf 183623811121166) (lf 3408183) (lf 1859747)) (node (lf 8633913990596238000266) (lf 139103053652125) (lf 3375485) (lf 8633913990596238000266))) (node (node (lf 110511187435657) (lf 101717107957911) (lf 132507057627309) (lf 110511187435657)) (node (lf 972878684850667656) (lf 1876169) (lf 14020102025498824900668) (lf 972878684850667656)) (node (lf 56628540203047) (lf 12470512450370236071954) (lf 3293509) (lf 56628540203047)) (node (lf 26941189316623) (lf 893029) (lf 10201333784) (lf 26941189316623))) (node (node (lf 95118293082253) (lf 136901614297269) (lf 1990771) (lf 95118293082253)) (node (lf 990878240020267148) (lf 14027399367) (lf 8657969249) (lf 990878240020267148)) (node (lf 8486322021408760414342) (lf 1540279456911474758) (lf 3514795) (lf 8486322021408760414342)) (node (lf 62126769446953) (lf 127008761233574) (lf 12483035194) (lf 62126769446953))) (node (node (lf 792713258540826760) (lf 1414162721943142426) (lf 66528306159669) (lf 792713258540826760)) (node (lf 794649) (lf 5436448843) (lf 3408159) (lf 794649)) (node (lf 58827026571307) (lf 1810587) (lf 3285391) (lf 58827026571307)) (node (lf 102816619602099) (lf 8855486620552901755048) (lf 1876064) (lf 102816619602099)))) (node (node (node (lf 1105927) (lf 16443187381) (lf 68727060930605) (lf 1105927)) (node (lf 1237015) (lf 1135011022429913260) (lf 13872528070710125199416) (lf 1237015)) (node (lf 1482915) (lf 6510223433) (lf 3522871) (lf 1482915)) (node (lf 11879686315) (lf 8657838169) (lf 3383707) (lf 11879686315))) (node (node (lf 9597722763) (lf 101167352037526) (lf 9298240007367613317292) (lf 9597722763)) (node (lf 3959644179) (lf 125358554317000) (lf 139104597410012) (lf 3959644179)) (node (lf 100617059377319) (lf 1744981) (lf 3490127) (lf 100617059377319)) (node (lf 1360112928808026126) (lf 1941733) (lf 524323) (lf 1360112928808026126))) (node (node (lf 139279) (lf 136901614280857) (lf 1666395641519816786) (lf 139279)) (node (lf 990895282651824268) (lf 14564335817) (lf 3187075) (lf 990895282651824268)) (node (lf 7046766631) (lf 1777753) (lf 3457383) (lf 7046766631)) (node (lf 132503030849709) (lf 66528037642313) (lf 786496) (lf 132503030849709))) (node (node (lf 3422773267) (lf 103366643826842) (lf 139104933028083) (lf 3422773267)) (node (lf 6509797401) (lf 7315628109) (lf 3195173) (lf 6509797401)) (node (lf 58827026554891) (lf 1663131) (lf 3391859) (lf 58827026554891)) (node (lf 133603213615283) (lf 59930564976683) (lf 16241279072) (lf 133603213615283)))) (node (node (node (lf 11208351879) (lf 1499191) (lf 139104396091627) (lf 11208351879)) (node (lf 100615582834835) (lf 4362575921) (lf 136904835801273) (lf 100615582834835)) (node (lf 1482925) (lf 101553901350691461164236816) (lf 3522875) (lf 1482925)) (node (lf 12685025453) (lf 63229100089443) (lf 3506559) (lf 12685025453))) (node (node (lf 11476787339) (lf 31339772813337) (lf 13577380161132188794928) (lf 11476787339)) (node (lf 10537361555) (lf 5839052807) (lf 3129472) (lf 10537361555)) (node (lf 127005875314855) (lf 7852499029) (lf 3424599) (lf 127005875314855)) (node (lf 96768768655502) (lf 1612345848116297798) (lf 15435874339) (lf 96768768655502))) (node (node (lf 3154239495) (lf 1116994424494424216) (lf 134706483585203) (lf 3154239495)) (node (lf 1812127759) (lf 1663051) (lf 3326211) (lf 1812127759)) (node (lf 11342766217) (lf 66526963769431) (lf 3359083) (lf 11342766217)) (node (lf 132503030833297) (lf 136905372803303) (lf 15704342592) (lf 132503030833297))) (node (node (lf 12013707411) (lf 68723839311931) (lf 139104664576181) (lf 12013707411)) (node (lf 6510092313) (lf 14832771277) (lf 3260711) (lf 6510092313)) (node (lf 102815948431499) (lf 68725987057741) (lf 3342709) (lf 102815948431499)) (node (lf 133603213598867) (lf 1630361895557480490) (lf 136355548954736) (lf 133603213598867))))) (node (node (node (node (lf 1138823) (lf 4094107701) (lf 129758144512170) (lf 1138823)) (node (lf 14161240211) (lf 103916399665309) (lf 9298276040563618513108) (lf 14161240211)) (node (lf 1368227) (lf 5436432455) (lf 3178801) (lf 1368227)) (node (lf 129205167022219) (lf 14832738461) (lf 3539321) (lf 129205167022219))) (node (node (lf 7305658333200028598407) (lf 1396146674501730326) (lf 130307900154029) (lf 7305658333200028598407)) (node (lf 119307280507029) (lf 811075) (lf 2072701) (lf 119307280507029)) (node (lf 30239724216359) (lf 1728595) (lf 3178821) (lf 30239724216359)) (node (lf 8707709976289488486540) (lf 1089999767986790562) (lf 9664462864) (lf 8707709976289488486540))) (node (node (lf 7453250302387237781643) (lf 66524816023605) (lf 132506990543024) (lf 7453250302387237781643)) (node (lf 12550627467) (lf 5973352521) (lf 8658034801) (lf 12550627467)) (node (lf 127005875298439) (lf 14564368533) (lf 3318163) (lf 127005875298439)) (node (lf 62125695688745) (lf 127558852821190) (lf 12214599734) (lf 62125695688745))) (node (node (lf 95667176464522) (lf 1414163272303001642) (lf 133605831098546) (lf 95667176464522)) (node (lf 794653) (lf 15772246155) (lf 3547567) (lf 794653)) (node (lf 15637749897) (lf 119311240331416) (lf 3539307) (lf 15637749897)) (node (lf 32439284424723) (lf 136905372803273) (lf 786499) (lf 32439284424723)))) (node (node (node (lf 1335435) (lf 12148170901) (lf 1941613) (lf 1335435)) (node (lf 99516339658901) (lf 139100906021021) (lf 2039929) (lf 99516339658901)) (node (lf 10773348927599370633250) (lf 183623408467982) (lf 3424567) (lf 10773348927599370633250)) (node (lf 1417261) (lf 6510321753) (lf 3391869) (lf 1417261))) (node (node (lf 1138699) (lf 100617327796375) (lf 139104127393965) (lf 1138699)) (node (lf 972878684850651272) (lf 1745101) (lf 14020102025498824769596) (lf 972878684850651272)) (node (lf 56628003266567) (lf 16309199059) (lf 3342661) (lf 56628003266567)) (node (lf 1360113478899417126) (lf 958565) (lf 10469507100) (lf 1360113478899417126))) (node (node (lf 112710479126669) (lf 101717107875993) (lf 64329148555315) (lf 112710479126669)) (node (lf 990895282651873428) (lf 14564270279) (lf 8657969217) (lf 990895282651873428)) (node (lf 1384489) (lf 1540279456911474710) (lf 3162467) (lf 1384489)) (node (lf 91882494582086001678942224) (lf 1908841) (lf 136351925076026) (lf 91882494582086001678942224))) (node (node (lf 936845489248256140) (lf 103916399648939) (lf 68727597867061) (lf 936845489248256140)) (node (lf 532497) (lf 7315497035) (lf 3490079) (lf 532497)) (node (lf 58827831877675) (lf 14832787659) (lf 3375473) (lf 58827831877675)) (node (lf 100617462112403) (lf 9150634525732254580904) (lf 15435874400) (lf 100617462112403)))) (node (node (node (lf 11208302727) (lf 16443220149) (lf 68726792233005) (lf 11208302727)) (node (lf 5838659603) (lf 1135011022027194524) (lf 13872528070710125068344) (lf 5838659603)) (node (lf 1417385) (lf 7584096337) (lf 3211577) (lf 1417385)) (node (lf 12684992683) (lf 8657838161) (lf 3408255) (lf 12684992683))) (node (node (lf 10403029131) (lf 100617260679318) (lf 1974385) (lf 10403029131)) (node (lf 3959644171) (lf 1630279) (lf 139104597409980) (lf 3959644171)) (node (lf 96218610196615) (lf 5973385299) (lf 3244369) (lf 96218610196615)) (node (lf 97318524477583) (lf 2007269) (lf 1335360) (lf 97318524477583))) (node (node (lf 3154255887) (lf 136901614182553) (lf 1666395641519816754) (lf 3154255887)) (node (lf 221207) (lf 15638077641) (lf 3195139) (lf 221207)) (node (lf 7046832169) (lf 53332287348821) (lf 3506535) (lf 7046832169)) (node (lf 97318524493969) (lf 108807456308923179341512744) (lf 827456) (lf 97318524493969))) (node (node (lf 5570256915) (lf 103366643761306) (lf 136905641320661) (lf 5570256915)) (node (lf 4362313745) (lf 14027432139) (lf 3309861) (lf 4362313745)) (node (lf 102816082665643) (lf 120960373571738) (lf 3424627) (lf 102816082665643)) (node (lf 102816619585683) (lf 58830516477995) (lf 16643981408) (lf 102816619585683)))) (node (node (node (lf 13355835527) (lf 31339772796967) (lf 132507057873101) (lf 13355835527)) (node (lf 100615582834823) (lf 4362543153) (lf 136905574121688) (lf 100615582834823)) (node (lf 1876141) (lf 132505178579089) (lf 3350935) (lf 1876141)) (node (lf 15906250925) (lf 106993846205060452603936802) (lf 3539327) (lf 15906250925))) (node (node (lf 13624270987) (lf 35737953558569) (lf 13577380161131920359472) (lf 13624270987)) (node (lf 102814874558603) (lf 15436677319) (lf 8658067577) (lf 102814874558603)) (node (lf 127004935774343) (lf 14564368595) (lf 3473751) (lf 127004935774343)) (node (lf 96218677297294) (lf 1612345848116297766) (lf 15436374118) (lf 96218677297294))) (node (node (lf 385039) (lf 1531963) (lf 133605898215603) (lf 385039)) (node (lf 157231907782670) (lf 7181279307) (lf 3350935) (lf 157231907782670)) (node (lf 15637749927) (lf 66526426882121) (lf 3391851) (lf 15637749927)) (node (lf 132503030800529) (lf 132506789404873) (lf 16107044928) (lf 132503030800529))) (node (node (lf 10403111059) (lf 68723570860085) (lf 134706483601589) (lf 10403111059)) (node (lf 6510092305) (lf 15906513101) (lf 3359023) (lf 6510092305)) (node (lf 129205167038635) (lf 12839366271999003951132) (lf 3252619) (lf 129205167038635)) (node (lf 6863008549520194945170) (lf 130307900334283) (lf 138555109113976) (lf 6863008549520194945170))))) (node (node (node (node (lf 1204359) (lf 7852204085) (lf 129758144315562) (lf 1204359)) (node (lf 14161436819) (lf 139100906021045) (lf 9150688575524852891828) (lf 14161436819)) (node (lf 1400995) (lf 183623811153990) (lf 3211569) (lf 1400995)) (node (lf 6862972516324592599178) (lf 16980353181) (lf 3187075) (lf 6862972516324592599178))) (node (node (lf 84122371432583) (lf 1396146124410372118) (lf 139104396091597) (lf 84122371432583)) (node (lf 828746454143238280) (lf 11953940565911115726914) (lf 68726792364093) (lf 828746454143238280)) (node (lf 56628003282983) (lf 63227757764691) (lf 3227973) (lf 56628003282983)) (node (lf 1433647) (lf 827491) (lf 85772107743256) (lf 1433647))) (node (node (lf 86321394720907) (lf 94300641436780481642561560) (lf 132506722107568) (lf 86321394720907)) (node (lf 1286173) (lf 7047094345) (lf 8658034785) (lf 1286173)) (node (lf 6715398561535624495238) (lf 16443416725) (lf 3375457) (lf 6715398561535624495238)) (node (lf 62126769446959) (lf 127558852821158) (lf 12482773050) (lf 62126769446959))) (node (node (lf 97316511015053) (lf 1414163272303001626) (lf 2007157) (lf 97316511015053)) (node (lf 204817) (lf 128656552321162) (lf 3383707) (lf 204817)) (node (lf 1400875) (lf 1810643) (lf 3309933) (lf 1400875)) (node (lf 63225878470707) (lf 136905372803241) (lf 786518) (lf 63225878470707)))) (node (node (node (lf 1335443) (lf 16443154611) (lf 68727060930667) (lf 1335443)) (node (lf 117108525703317) (lf 139100905971869) (lf 66528306077785) (lf 117108525703317)) (node (lf 1384611) (lf 1712209) (lf 3473719) (lf 1384611)) (node (lf 4094042157) (lf 6510321745) (lf 3416479) (lf 4094042157))) (node (node (lf 2885902347) (lf 101167352135846) (lf 8855504637150434525356) (lf 2885902347)) (node (lf 1269787) (lf 1876173) (lf 14020102025498287898684) (lf 1269787)) (node (lf 56628540137479) (lf 16309182611) (lf 3359055) (lf 56628540137479)) (node (lf 1360113478899417102) (lf 1876195) (lf 10469769244) (lf 1360113478899417102))) (node (node (lf 918828891648401546) (lf 136901614297257) (lf 64329148424243) (lf 918828891648401546)) (node (lf 990895282651873420) (lf 15638012103) (lf 8657838145) (lf 990895282651873420)) (node (lf 3288670247) (lf 1540279456911376406) (lf 3342691) (lf 3288670247)) (node (lf 91882494649641645356941328) (lf 66528037642343) (lf 548928) (lf 91882494649641645356941328))) (node (node (lf 936845489248256136) (lf 102816351084699) (lf 112434528969722038816768052) (lf 936845489248256136)) (node (lf 794641) (lf 6241787981) (lf 3522847) (lf 794641)) (node (lf 32438747488267) (lf 1728715) (lf 3457393) (lf 32438747488267)) (node (lf 133602945179827) (lf 9150666052578913616040) (lf 15704342624) (lf 133602945179827)))) (node (node (node (lf 13355786375) (lf 16443154581) (lf 110016382146554406048989228) (lf 13355786375)) (node (lf 5838659591) (lf 35738222010417) (lf 13872528070709319761976) (lf 5838659591)) (node (lf 1482921) (lf 6510223377) (lf 3277113) (lf 1482921)) (node (lf 11611234445) (lf 12987084341976316444752) (lf 3441023) (lf 11611234445))) (node (node (lf 11476770955) (lf 1515577) (lf 13577380161132188991568) (lf 11476770955)) (node (lf 10404224881745549475850) (lf 5839069255) (lf 139104597278908) (lf 10404224881745549475850)) (node (lf 127005338443943) (lf 7852433491) (lf 3342675) (lf 127005338443943)) (node (lf 96768768688294) (lf 1892455) (lf 786467) (lf 96768768688294))) (node (node (lf 3154239499) (lf 833265998702641304) (lf 1666395090623021106) (lf 3154239499)) (node (lf 221199) (lf 15638143177) (lf 3227907) (lf 221199)) (node (lf 11879653543) (lf 66526426882133) (lf 3309929) (lf 11879653543)) (node (lf 132503030849705) (lf 108807751456828358694338600) (lf 1876032) (lf 132503030849705))) (node (node (lf 10134659219) (lf 102816283967642) (lf 136905641320629) (lf 10134659219)) (node (lf 4362280977) (lf 14832738507) (lf 3326245) (lf 4362280977)) (node (lf 96218878664843) (lf 1810525) (lf 3539315) (lf 96218878664843)) (node (lf 133603213631667) (lf 1630362445917470794) (lf 16912449632) (lf 133603213631667)))) (node (node (node (lf 11208417415) (lf 30239992635415) (lf 132507057873069) (lf 11208417415)) (node (lf 83573018345606) (lf 11806492703664571351088) (lf 136905574121656) (lf 83573018345606)) (node (lf 1876149) (lf 132505178546321) (lf 3375425) (lf 1876149)) (node (lf 12684992653) (lf 133606435250403) (lf 83572547584016) (lf 12684992653))) (node (node (lf 11476885643) (lf 66524816023607) (lf 132507057856721) (lf 11476885643)) (node (lf 10537361547) (lf 13423403142) (lf 8658067569) (lf 10537361547)) (node (lf 100617059360903) (lf 16443416787) (lf 3490135) (lf 100617059360903)) (node (lf 1450033) (lf 1612345848116068390) (lf 11677466670) (lf 1450033))) (node (node (lf 96216999387275) (lf 33539064487963) (lf 134156727894226) (lf 96216999387275)) (node (lf 237593) (lf 7181262859) (lf 3449251) (lf 237593)) (node (lf 12416589993) (lf 66526426882073) (lf 3441003) (lf 12416589993)) (node (lf 1080961228892078224) (lf 132506789404841) (lf 16241279040) (lf 1080961228892078224))) (node (node (lf 12013723795) (lf 68723570860077) (lf 139104933028053) (lf 12013723795)) (node (lf 319523) (lf 15906611405) (lf 3457327) (lf 319523)) (node (lf 102816082649227) (lf 16980353237) (lf 3375481) (lf 102816082649227)) (node (lf 8929043885775664726162) (lf 130307900137643) (lf 8929043885775664726162) (lf 8929043885775664726162))))) (node (node (node (node (lf 1335431) (lf 12416622771) (lf 1062978719843958954) (lf 1335431)) (node (lf 7748434236364146507923) (lf 103916399599773) (lf 9298262528114529304756) (lf 7748434236364146507923)) (node (lf 1466531) (lf 183623811153934) (lf 3359031) (lf 1466531)) (node (lf 8633859947400709554314) (lf 139103053717661) (lf 3219847) (lf 8633859947400709554314))) (node (node (lf 92919001391241) (lf 101717107957927) (lf 139104396091565) (lf 92919001391241)) (node (lf 972878684850667668) (lf 1679561) (lf 14020102025498824900700) (lf 972878684850667668)) (node (lf 30239724199943) (lf 63227757748243) (lf 3260741) (lf 30239724199943)) (node (lf 26941189349415) (lf 860261) (lf 10201071640) (lf 26941189349415))) (node (node (lf 112710479093899) (lf 101717107974297) (lf 1085497268139327664) (lf 112710479093899)) (node (lf 846763051944411276) (lf 7047159881) (lf 8658034753) (lf 846763051944411276)) (node (lf 8486285992611741450374) (lf 48934106488855) (lf 3490145) (lf 8486285992611741450374)) (node (lf 62126769446957) (lf 127558852591782) (lf 12482953274) (lf 62126769446957))) (node (node (lf 97316511015049) (lf 1414163272302936090) (lf 68727597867123) (lf 97316511015049)) (node (lf 532505) (lf 1679437) (lf 3244315) (lf 532505)) (node (lf 32438747504683) (lf 1810635) (lf 3342701) (lf 32438747504683)) (node (lf 63225610002451) (lf 136904835670185) (lf 827488) (lf 63225610002451)))) (node (node (node (lf 89070240874630) (lf 12685090997) (lf 68726792478765) (lf 89070240874630)) (node (lf 954862087519248530) (lf 139100905906333) (lf 13872528070710125199448) (lf 954862087519248530)) (node (lf 1417379) (lf 6510223437) (lf 3506487) (lf 1417379)) (node (lf 7315365933) (lf 6510288977) (lf 3359103) (lf 7315365933))) (node (node (lf 5033385995) (lf 101167352135830) (lf 9298226494919463764140) (lf 5033385995)) (node (lf 3959660571) (lf 1876181) (lf 139104664527037) (lf 3959660571)) (node (lf 88859811084653856798556166) (lf 133055135768722) (lf 3457359) (lf 88859811084653856798556166)) (node (lf 1360113478899384334) (lf 1908965) (lf 131951865233436) (lf 1360113478899384334))) (node (node (lf 1171471) (lf 136901614297241) (lf 63228563054643) (lf 1171471)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 3162371) (lf 8117414155484147122316)) (node (lf 3825541159) (lf 1540278906820018198) (lf 3424615) (lf 3825541159)) (node (lf 97318524526737) (lf 62129454243913) (lf 704576) (lf 97318524526737))) (node (node (lf 936845489248239752) (lf 103366643826858) (lf 112434676557187076642734132) (lf 936845489248239752)) (node (lf 794689) (lf 7315529805) (lf 3178789) (lf 794689)) (node (lf 58827831894059) (lf 1728667) (lf 3482023) (lf 58827831894059)) (node (lf 102816485367955) (lf 1925227) (lf 16107044960) (lf 102816485367955)))) (node (node (node (lf 10134610055) (lf 9002857885867424759956) (lf 110016824881924623227781164) (lf 10134610055)) (node (lf 5838921751) (lf 4362575929) (lf 136905641238713) (lf 5838921751)) (node (lf 1876137) (lf 7583965201) (lf 3391803) (lf 1876137)) (node (lf 15906218155) (lf 1859683) (lf 3473791) (lf 15906218155))) (node (node (lf 10403045515) (lf 35737953558581) (lf 13577380161132188991536) (lf 10403045515)) (node (lf 102814874558611) (lf 6912925767) (lf 139104060407996) (lf 102814874558611)) (node (lf 100616656707719) (lf 6241853525) (lf 3359063) (lf 100616656707719)) (node (lf 96768768688270) (lf 57731273482311) (lf 1335392) (lf 96768768688270))) (node (node (lf 122891) (lf 1116994424628740264) (lf 134706483716275) (lf 122891)) (node (lf 188431) (lf 15638012041) (lf 3293443) (lf 188431)) (node (lf 12416524455) (lf 53332287348809) (lf 3342697) (lf 12416524455)) (node (lf 132503030849681) (lf 108807751488355205353373736) (lf 15435874368) (lf 132503030849681))) (node (node (lf 10403094675) (lf 1548349) (lf 139104664576213) (lf 10403094675)) (node (lf 6509764625) (lf 15906480331) (lf 3211559) (lf 6509764625)) (node (lf 129204361732267) (lf 68725987057749) (lf 3309941) (lf 129204361732267)) (node (lf 133602945163411) (lf 1630362445917470762) (lf 131957099724906) (lf 133602945163411)))) (node (node (node (lf 13355901063) (lf 1396146674501828646) (lf 139104127639757) (lf 13355901063)) (node (lf 1253401) (lf 581699) (lf 136905573990584) (lf 1253401)) (node (lf 1026919682631073954) (lf 131955422757064) (lf 3522881) (lf 1026919682631073954)) (node (lf 15906349229) (lf 1053968771944571042) (lf 85771570872336) (lf 15906349229))) (node (node (lf 13624369291) (lf 31339772715033) (lf 132506990739664) (lf 13624369291)) (node (lf 12550643867) (lf 5436416071) (lf 8658067553) (lf 12550643867)) (node (lf 127005875364007) (lf 14832836821) (lf 3539287) (lf 127005875364007)) (node (lf 35737416622125) (lf 1612345298024710182) (lf 11677728814) (lf 35737416622125))) (node (node (lf 96216999387271) (lf 33539064422427) (lf 134156727894194) (lf 96216999387271)) (node (lf 237585) (lf 15772262603) (lf 3482023) (lf 237585)) (node (lf 15637815465) (lf 136903762026649) (lf 3457387) (lf 15637815465)) (node (lf 1466419) (lf 136904835915977) (lf 16643981376) (lf 1466419))) (node (node (lf 14161207443) (lf 68723570860061) (lf 139104933028021) (lf 14161207443)) (node (lf 352291) (lf 14832738445) (lf 3506479) (lf 352291)) (node (lf 129205167055019) (lf 14832803997) (lf 3424633) (lf 129205167055019)) (node (lf 8929061900174174208146) (lf 129207851638955) (lf 8929061900174174208146) (lf 8929061900174174208146))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac2182c3130609 0xf342f945fd85a2 0x1ec13845ff8bd6 0x147e271851e8c03) (w 0xf0a2bfc5810afd 0x164427d4603873a 0x18161e6848e89f7 0x12e2303c5990971)) (q (w 0x15f4272c4e50b1e 0x182e2c8857c8c13 0x12e42a285910b1d 0x14a42a184f28b1f) (w 0x124a306c2a50216 0x137c2a8460f8c12 0x141a308c3bf0aa3 0xbcc2fe45078c16))) (q (q (w 0x18562c8856a8c27 0x6ea276c4e309d9 0x4f4118461782fe 0x13ec2b546198136) (w 0x12e4271859a89f7 0x1876048822e8c37 0x6b22cac5950971 0x3ac2d1461f82de)) (q (w 0x7e4007462181de 0x9e414e41f9820e 0x11ac13d84a88c47 0x81c0fd446b8976) (w 0x64c0cb84b28c4b 0x18a620c843e8c4f 0xa942a0857b0a49 0x4fc1e2437b86f6)))) (q (q (q (w 0x178414585c48a83 0x151e2a485468c57 0x892316c56f0a5d 0x1524298462f84c2) (w 0x137626e850a8a63 0x13a4285c58d0a2d 0x172414585f489d3 0x18ce26085f48c63)) (q (w 0x3a2d9c5b3001d 0x186c28845b78b6e 0x18d609f81b48c37 0x88a31bc4df09f9) (w 0x160429c45078a0e 0x14de2c885368a73 0x12e427e856f0b2d 0x138c28044fd835e))) (q (q (w 0x18e60ba81b68a03 0xac231dc13f0465 0x16342c5463d8702 0x138627084ea8c7f) (w 0x17ca275c15b023d 0x19062e185d1047a 0x42c289858709e1 0x190e29182a48a27)) (q (w 0x19161d883b30965 0x136e08584db09e9 0x3c27ac0370375 0x9cc1378081044e) (w 0x11c424f464782e6 0xecc23a84ea8c93 0x13ae081849f0942 0x9ba325c3b308bd))))) (q (q (q (q (w 0x6d2326c271007a 0x11c422f464f82fe 0x194e1ce84028ca3 0x126a32ac5910a59) (w 0x12ec2f9465788e2 0x13242f94659897e 0x13142ef465b8986 0x131c2f9465d8ba2)) (q (w 0xf1a32ec65d099a 0x4fc0dd465f827e 0x198e1e683bc8cc3 0x13d60be84f504e5) (w 0x23a332c3990bd9 0xe0c064408f8416 0x19a60be81b68ccf 0x11120a3c103028d))) (q (q (w 0xb4c1f5466b82b6 0x16621f5c4430882 0x13142fc45998a92 0x12722fcc65b0bde) (w 0x8ba32dc3af0766 0x1112336c09903e6 0x15b2337c2d105aa 0x67c20244df89be)) (q (w 0x16442ac46718326 0x164627d84368ab3 0x1a2339c5810ae5 0x110201ac0350072) (w 0xec421746758816 0x81c1078270885f 0x19e62c284ce8cef 0x19ee085800109de)))) (q (q (q (w 0x15c20b4c16902e2 0x133c00045718b1a 0x6440c444cf89a2 0x138e271851889a3) (w 0xefa28cc4670955 0xeb41d0467d8252 0xfc20443a18212 0x1064201403f807a)) (q (w 0x10ec30a852c8cff 0x1a060b281ba8c2b 0x6b231ec37d0c79 0x15bc2af45918b22) (w 0x12dc10984b08abf 0x1a160f282648d07 0x14242adc58d0ab5 0x1a2619e832e8d0f))) (q (q (w 0x15762b985810ab9 0x10fa2b9c4e304c5 0x13ec0d6468b87b6 0x1a3620684ac89f7) (w 0x10e229bc5370ad5 0x16042a7468f881a 0x141e28384908a9f 0x962296c60b0a59)) (q (w 0xf2c25045818226 0x433c85228c17 0x78c33d4523854a 0x1a46093867983c2) (w 0x8ca086c10d001d 0x7d413a469383ea 0xe7e1d6839e8d2b 0x1a5e25f84cd0bc1)))))) (q (q (q (q (q (w 0x127a34cc2cb0579 0x118a34dc49b02c2 0x7ac117469d83ea 0x1a86233860e8d3f) (w 0x1a8e16982c9078d 0x12c2352c39d08b9 0x116424246a7833e 0x10341fa4459841a)) (q (w 0x1aa61ec8444890b 0x15bc2cbc5970971 0x834109826e8adf 0x1ab611a84928d57) (w 0x1002357c5930971 0x182424a46b1883e 0x1ace0fa845e8c13 0x88235ac2e30811))) (q (q (w 0x3bc2de461b8c36 0x15bc29746b78b7e 0x10d235cc30b0a5f 0x11402146bb8626) (w 0x1afe2c686ae8d7b 0x1b0e25486c18b16 0xd3425c85990a79 0x129a362c2b70b33)) (q (w 0x92c11846c78d82 0x16342c94137826e 0x14ac152458b8b16 0x16361cb84088a57) (w 0x10d42b6c56f0ad9 0x14f62a4853c8adf 0x12b22a4c0970b31 0x162e13c84b90b16)))) (q (q (q (w 0x166a2c9c18303f1 0x9a625c826909c6 0xe52288c5210a21 0x25c11045218b1e) (w 0x8bc00e81468b1f 0x14dc1a44599845a 0x132418982b7086a 0x1b261e683b88a6f)) (q (w 0xf841e281570941 0xf8409c83c48d97 0x11d40f6845e8d9b 0x149629282a48d9f) (w 0x1b461e280210579 0x1afc28b46d38786 0x9c2133c2670a2f 0xf6424d46bf8426))) (q (q (w 0x1b5e23884b08dab 0xa9236cc15b07d1 0x83424445298a52 0x110a36dc45d08c6) (w 0x145c13246dd8636 0xdf61be84b08a2f 0xc1236fc3750729 0xf6421f46e1856e)) (q (w 0x8bc00e822c8dc7 0x23e03c808e8dcb 0x7fa1cfc109073d 0x40c0a241ff820e) (w 0x120e1d98482828b 0xe8a243c3b3090d 0x41c0fe43a38212 0x616082818483fb))))) (q (q (q (q (w 0x61a0c4c1050311 0x40c0a44187820a 0x7ee08381fa8293 0x10b2244c3b30911) (w 0xebc1f4442d8762 0xfb61d783ec87d3 0x1892218c3b10861 0x4142684625820e)) (q (w 0x11661d9845889a3 0xf4a302c4c30c09 0xe9c1ea43d3874e 0xf5e1d383d687ab) (w 0x11b2237c3ab08dd 0xea420b446d8756 0x10561d48414882f 0x4ba194c2a10651))) (q (q (w 0x4041cd412f81fa 0x4de04d81368737 0x191a0b4c0ff02d1 0x135c0004647821e) (w 0x136626c800089af 0x2269c4d30001 0x13bc085400189aa 0x13be278810a89ab)) (q (w 0xa92085c4f30215 0x166c25c42a58a4e 0x13c62c2854a8973 0x13ba269c58709a5) (w 0x15ec00044ef8b0e 0x13ce2bd85248003 0xa9227cc56909f1 0x150c26b42a58ad2)))) (q (q (q (w 0x14962a1852889af 0x3a26cc51b09b1 0x44400741038206 0x426084800e8223) (w 0x3a082c105001d 0x43c0074107820e 0x3e2dd800e821f 0x47a003c007023d)) (q (w 0x3408f400b8016 0xe94151839a801b 0xa8e1d683a2823f 0x188a1cdc33d08b1) (w 0x1c08343a38982 0xbf422143a58016 0x146e272851c88b3 0x99221cc56d0871))) (q (q (w 0xadc1a44265815e 0x117c19e84628a3b 0x149e23986d4867b 0x8b20b5c16b0c19) (w 0x10e2294c49d0782 0x1b042554439881a 0x152e20584008a87 0x15a620481970861)) (q (w 0x18722bdc0190205 0x14f41a5458583be 0x155629285548b0f 0x15922cdc4d90aad) (w 0x63e0c784150a4a 0x11022b2c40d0869 0xc4c29045bb883a 0xe1c1c482b08a43))))))) (q (q (q (q (q (q (w 0x159a306c4b7070f 0x834138461d89b6 0x110c16984408c47 0x1b6e1ce86da8dab) (w 0x117a373c39d0801 0xacc1e146e988f2 0xb9617b82e48dd7 0x1002376c1990881)) (q (w 0x155a377c41b05be 0xb8c1b946f189b6 0xb341e246f38186 0x2fc13842cd8792) (w 0x9cc10481fc8deb 0x77c11046f784ea 0x1bee05d82728df3 0x1baa043c089010d))) (q (q (w 0x5ec21846eb8796 0x183a37ec4090802 0x7d411646ff88ca 0x19d60de86748e03) (w 0xac2381c16504c5 0x12721c1c38306fe 0xf52382c23508ca 0x840a247078aaa)) (q (w 0x7fa010c3c50786 0x1c261198231040e 0xd3a385c2df0561 0xac2386c3270126) (w 0xd4c1ca470f87c6 0xb2c369471186ee 0xd7c15847138786 0xbe42fe471586c2)))) (q (q (q (w 0x19c425b433f867e 0x92424e45fd8842 0xb7c358471788fe 0x11fc14284b48d63) (w 0x9cc04081fc8e33 0x152a38ec26f0e37 0xc34354454b85b2 0x1c86124849e8e3f)) (q (w 0x1c8e14181e904e1 0x1c96210828f096d 0x2a2393c24d0941 0xc342224729804e) (w 0x1cb600f86988e57 0x82390c4750e41 0xcb4231472f8d96 0x1cce31e86d68e63))) (q (q (w 0x111e21481d9088d 0x12b239ac19f0969 0x7d4138473786ea 0x159618985648e73) (w 0x12ca39dc04900d1 0x109436b473d884e 0x1cfe195863d0562 0xac23a0c1f50b31)) (q (w 0x65c0c247438836 0x1d1e240849e8e8b 0x72e0e584ef0a09 0x13be1f283d9028d) (w 0x110a282c47d0561 0x1cba3a4c41d03b2 0x1afa397c4a1049e 0x72426d46bf841a))))) (q (q (q (q (w 0x15dc23641c7838e 0x8ec08541c98a4a 0x1d2e239845c8aef 0x1182195c32b08b9) (w 0xf64397474d88ca 0xf8412984a08e9f 0x1d4e0fc82708ea3 0x126a3aac1df0459)) (q (w 0x121a3abc4b1067e 0x1d6e24e87598682 0x6b23aec6410921 0x5fc13a475f82ca) (w 0x1d8e1ce84088ec3 0x13623b2c51b0745 0x17023b3c0b10166 0x2fc139476981de))) (q (q (w 0xd0419d845c8ed7 0x1db602f81b88677 0x9ca3b7c1810085 0xe7419d477182fe) (w 0x1dd60e881b68ee7 0x6ea3bbc2090969 0x342268c1b909a2 0x52203bc0cd00ee)) (q (w 0xe742b4477982b6 0xb5415845698dce 0x7c423a845e8ef7 0x1dfe09a81b48efb) (w 0x1e06139808104dd 0x114a3c1c1990885 0x7441f5478583ca 0x5bc27d47878226)))) (q (q (q (w 0xbcc19044fb8d1e 0xa4e104829285e7 0x7ea347c07d020d 0x1e26231845d041a) (w 0x1bda207c40f0951 0x4fc118478b82fa 0x41408181ba8f1b 0x1e460cb84408f1f)) (q (w 0xf0c1e4815b0289 0x10243a28400828b 0x4ac092867a8e8b 0x1e4e0f2821e8cf7) (w 0xf223cac2d907f1 0x1d523cbc0190036 0x6ac13187558242 0xf123ccc50109c6))) (q (q (w 0x9ec131479b87b2 0x10ac25b479d83c2 0x5bc1cc83f68857 0x1d0e33787428f3f) (w 0x10fa3d0c4710d65 0x1dec24e47a387c6 0x1dee0fd8625023a 0x824203826b03f5)) (q (w 0x107c25884b305ea 0xdac13584068f4b 0x12d21b5c4b10966 0xdb4204826b06ca) (w 0xac416a849d0c4a 0x117c22e80850f4a 0x7ea3d2c33b08e2 0x1e9408e83b106d6)))))) (q (q (q (q (q (w 0x11c422f845d010a 0x108414484b286d7 0x189410383af074a 0xdac24f869b0936) (w 0x11c422f845d010a 0x100c17b840886d7 0x132c0e2859085ef 0x174429b85d68b23)) (q (w 0x16ba29bc5910b9e 0x14da2c8c5ef01c6 0x28c063859100b6 0xaec03780630046) (w 0x102c18086b706c6 0xf2c1a883230802 0x1b6422e833b0562 0xfa40af8163075e))) (q (q (w 0xadc184402385aa 0x1be18b843a80c7 0x164c13582df0045 0x5940bf818304da) (w 0x7ec1d7833b0562 0x21416a83e9022a 0xd2a011c45f08ba 0x3b42d04163812e)) (q (w 0xbda076c6210ba2 0xcec16a82b10046 0x5ec2034023875e 0xd8c12983a50846) (w 0x81c15382ad05be 0x17a407785d48307 0x60c1b686fc855b 0x1274312833b06d6)))) (q (q (q (w 0x117c22e80850046 0xc34c81448047 0x540524183830a 0x41c0a083c9003e) (w 0x7c410581830302 0x12641f08363074a 0x1c4c1d88423054e 0xdb437385690812)) (q (w 0x117c22e808506d6 0xbec18f40158676 0xb4422e836d0802 0x127200ac0150046) (w 0xac41f3866f02ba 0x1df40bd83b1074a 0xdb43bd84010812 0x21419d80150dde))) (q (q (w 0x100a00ac45f08ba 0xdb422e4023883a 0xe94312817b0812 0xebc34d849f040e) (w 0x117404280150936 0xc4c183401588be 0xa9e26486ba8307 0x9e415dc5730971)) (q (w 0x41408181b48677 0x15ea203c00b000e 0x108e0db81b5006e 0x3420344998f02) (w 0x126624c8272880f 0x1c005800d0b65 0x26c11945378baa 0xbec2174569827a))))) (q (q (q (q (w 0x15ce2208445085f 0x15ee13a819304e1 0x55c103822704ad 0x164616682bc84af) (w 0x164e2eb82b70b9d 0x9ba2d7c39d0789 0x55c0da466f841e 0x1cd4258469982ba)) (q (w 0x6ec0bb84d08d77 0x5dc21084028db3 0x19be103866e8dcf 0x110237ec1030465) (w 0x11c425947358832 0x10b617e842c8ef7 0x12d23bec17f0811 0x6e2216c4b3085a))) (q (q (w 0x1db23d2c7970282 0x10f418f41338266 0x6e218fc2fb05a6 0x1a3c21ec017003a) (w 0x1ea6118822d0f4f 0x9c2011c1770045 0x83410986ab007a 0x6e401c81888f57)) (q (w 0x55c08986990f5b 0xa2c3b547af82ba 0x1ec631e84b68ed7 0x12ca3d9c3d90881) (w 0x12ca3dac47f050a 0xc7415847b78832 0x12f4206856e8f73 0x1eee14684b48adf)))) (q (q (q (w 0x180a3dec16f07ed 0x1282165c2d50596 0x1efe1ef82cd044e 0x1f0620d83db0561) (w 0x19642fa84c50bf5 0x1a5c31985d08bf7 0xe6430885968c67 0x196601c81b48c23)) (q (w 0x8c4116807d03fd 0x196632c81b88d2f 0x12dc01983010099 0x1d0a019c0cb01a2) (w 0x12842b9849d0682 0x57c0ad81b88603 0x1d0e1f285728683 0x126a0f7c1ef04e1))) (q (q (w 0xecc15783af06c6 0x5f434742a98552 0x1c1a157c27104e6 0xa7e1d3829f056a) (w 0x2a21b1c4810561 0x22c05547078122 0xdf23e1c71504a2 0xc6c223437d88ee)) (q (w 0xe9600683a4888f 0x1a3223bc4bb0a31 0xec43e04519897a 0x7261d581c88d1b) (w 0x1d0a2b2c4c90ac9 0xadc14f47438226 0x47608e87c2853f 0x1482350c4bb0d41)))))))) (q (q (q (q (q (q (q (w 0x3f433d45218992 0x12fe25f87108cf7 0x1e2a388c11b0f0d 0x130419d47878012) (w 0x13ee25e84fa8677 0xadc18a80530611 0xcf4244845e8f17 0x1f0609e8708867b)) (q (w 0x180e301839d0da1 0x62217dc2fb0641 0xc860da8659032e 0x51e0ff8005028d) (w 0x1b461d783b10881 0x43a041c08308c5 0x7b40fb853702ea 0xf601e84228f87))) (q (q (w 0xfb61e282cd07d9 0x1f161e582b30cbd 0x100c20080410309 0xf5637883d4830b) (w 0x1bc624e820d045d 0xbde20182f70861 0xf22218c00d0f1d 0x109c25b45918b22)) (q (w 0xcf409c839e8f8f 0x9ba3e4c1f50e02 0x55438047cb832e 0x3408447cd8e82) (w 0xeb61d680070016 0x40a3e7c1e90749 0xf3424847d1801a 0x12660bf8498879b)))) (q (q (q (w 0x9ca3e9c53d069d 0x6da3eac7cf050e 0x1f5413a47d783ae 0x1f6602f81ba8fab) (w 0x1f6e00c80170461 0xb4616982d10941 0x19623eec13d0375 0x15ac21b47df8332)) (q (w 0xbdc0cd84028fc3 0x1f9609f822c8fc7 0x8bc11881390f9d 0x1fa609c85908fcf) (w 0x12ee25d86c108ed 0x882360c0c10845 0x1a641d647eb83ca 0x9341d647ed8cde))) (q (q (w 0x4c411847ef8492 0x5cc3c047f18496 0x3400381048f03 0x1ef42ae84528fe7) (w 0x822aec1e50732 0x11c424e402187b2 0x1fde18d82b08feb 0x4a43de8687043d)) (q (w 0x1552343c1e50732 0x54c1eb82eb066a 0xfe422a84530582 0x1a1c0d583bb077e) (w 0x154431b839902de 0x14242b8850d0abe 0x87e09481e5043e 0x2c00680070b6d))))) (q (q (q (q (w 0x640c481b685d7 0x17a417545098006 0x1436039845485d7 0xc2a2aac4bd0b2d) (w 0x88a343c2b700b6 0x39c2e847f9812e 0xefc16c858c8ff7 0x19723fec2b70d0e)) (q (w 0x17c23ffc63308fe 0x181a400c5f508f2 0x180408148038ffe 0x8bc00e82130f56) (w 0x761068211045a 0x194a300c4750be1 0x97c2f684a90816 0x6c406d816502de))) (q (q (w 0x1394280858900b6 0x11e42fa85fb0972 0x244116812108ca 0x17ee108820d045e) (w 0x32c1c2837f0905 0x36c05680af0b5a 0x85410985fb00b6 0x844106822f0122)) (q (w 0xdd413c85428907 0x16b406585d10ffe 0x16c06d80ad015e 0x150e10a821308ca) (w 0x17d22fdc2ff0195 0x1384241847f0a86 0x24400e85c91006 0x83408a822f0b32)))) (q (q (q (w 0x186a241c5bf0422 0x20162e187ff0c82 0x11e423f85f103ca 0x181a403c4830b86) (w 0x17d42a184e10c66 0x150e2df8091100e 0x16c06d84e11005 0x150c2e48271015a)) (q (w 0x2442df8213041a 0x200e0f286008a87 0x124c24882c707a5 0xc02163c5f30c82) (w 0xb1c23f87b307b2 0x136c2f785eb0aae 0x5340df81c50252 0x17a40d681b1037a))) (q (q (w 0x80408c85b50bce 0x17442df821108ca 0x16542bf84b90a02 0xb1e24185c30ffe) (w 0x88c11288030c81 0x114c30043d38b86 0x15340f1811f100a 0x59c08584db09ae)) (q (w 0x179c2f1816d02de 0x19cc23282010b6a 0x4a409381230b2a 0x1ffc25c851107a6) (w 0x79419d44918b86 0x11fc23a85f50be2 0x1fac1d188008aaf 0xb1c0d485570c82)))))) (q (q (q (q (q (w 0x147c28883d30922 0x120c2e185bf0972 0x16a21e9c7ff0ba2 0xd44053849181ce) (w 0x11942f986410c1e 0x150c2418211042a 0x135a053c7ff0ba2 0xa04085805580aa)) (q (w 0x48c09381a9053a 0x178c30d822303ce 0x144428f85b50bce 0x104421b41e78972) (w 0x15342f783cb09b6 0xe5c08f8021078a 0x4a410d85eb08a6 0x16d42f381ab0242))) (q (q (w 0x170c2df8201022a 0x165c26f84b90a02 0x1052108c5950ce6 0x12ac254856705e2) (w 0x6fc0e2829509b6 0x16240f3823b0422 0x17d42f884e5058e 0xfbc053847f08ea)) (q (w 0x1eac3558165030e 0x16d42f383d30b92 0x16fc23282010232 0x1ffc2e884830b86) (w 0x79e04b85e4814f 0x29e24185c3014e 0x8461d983af0935 0x1ef210ac4c10ec9)))) (q (q (q (w 0x7d42304281881a 0xb1e08c8580852b 0x14921e9c0ef0bc9 0x5fc3b5441186ee) (w 0xde41bb852a882b 0xde61bc841086ef 0x50e0a1809b0461 0xfb2208c4490d2d)) (q (w 0xfda1a0c3c50682 0x6040db44838d02 0x174022876e8937 0x19a226bc0bd05c6) (w 0x157c1fb454380ba 0x155e3cb85908a9b 0x159e153854b0305 0x12722c0c0b3099d))) (q (q (w 0x15342aa45bf87b2 0xb7c202454d881a 0x48411246018836 0x13a627480da8cd3) (w 0xac2340c7670a55 0xc6c18e87150a4e 0xf7439a46ab8d52 0x12dc36a83868ecb)) (q (w 0x643bc476f884e 0x97612e861a8ef3 0x85a19ac33508dd 0x1c5425042178116) (w 0x94c21283e508df 0x200e23884b49003 0xf32402c1e50a2d 0xc3437143cd8986))))) (q (q (q (q (w 0xf4c2e744c38816 0x85410d81aa87a7 0xcec26084b90a02 0x6c406c82248357) (w 0x86e058858081b3 0x49c091858189aa 0x98c3ce80d904fa 0x138c288850104d2)) (q (w 0x48c33c40d98972 0x201e0b3816d024e 0x1cca15dc16f0575 0x1cce1b08715083e) (w 0x47c229833508a9 0x135426d84f10af2 0xcd61ce836a823f 0x1521b5c1bd035d))) (q (q (w 0x2140fd405580b2 0x7ee20c844280b3 0x164226ac51b0539 0x66c20244db873a) (w 0x10a438744f18322 0x1ee2214c443088a 0x10a6214851b8636 0x1e3411686590f4d)) (q (w 0x19643d4470f827e 0x1ea636a87b08f4f 0xe1a3dcc1210641 0x19243fa880305aa) (w 0x1ba60f686e885ab 0x105a345c31d0d15 0xc7422244178c3a 0x1a2c306431d87b6)))) (q (q (q (w 0xf7c1b084a087b7 0x156c1fc460d849e 0x182c21d461d8d5e 0x8b2305c56b06a2) (w 0x1a5a345c209041e 0x22c14848098262 0xc0618084409017 0xf1a37dc17d0df5)) (q (w 0x2c37e480d8566 0x1bf63e7800d000e 0x600084e70169 0x67c05ac19704e5) (w 0x6a40dc86b689cf 0x6a60de804f0242 0x19f2407c32f06e5 0xf94180467d856e))) (q (q (w 0xa4c13a481183b6 0x1f62149c17f04e6 0x6643d947d982fe 0x1eac0054813833e) (w 0xb640b2858c8f57 0xadc34381b1077e 0xf841e3458d8252 0x205e3ad84a0902b)) (q (w 0x20660b981cf036d 0x6e240dc05d036d 0x1fca40ec1d30262 0x94424f47f38016) (w 0x1934082481f88fe 0x1c52326c6e504de 0x4a427e4821883e 0x92c12386fc89fb))))))) (q (q (q (q (q (q (w 0x1f2e14487ca8dfb 0x1c6a37ec6fd045d 0x110238dc119032e 0x100a411c3e503b6) (w 0x1d42412c3ad0fe6 0xa2405a482786a2 0x9cc0c887a8816b 0x1f1a3d4c289016a)) (q (w 0x200441147c78512 0x1ea41b487c69053 0x1041fe81868f8f 0x12dc1cd80b506e6) (w 0xa2c05f84b504e2 0x1caa05ac76b070a 0xff417241878796 0x12dc34483730082))) (q (q (w 0xa2c05f84b51006 0x1012020c76b070a 0x40c11642e585c6 0xff6003800b0737) (w 0x17b2344c0530b41 0xe8415b86110d6a 0x8c43f381210bd6 0x188a395c5f10bd2)) (q (w 0x1fcc13a46238506 0xc3c291476b874a 0x200421382ea9057 0x19ac118482d8bd2) (w 0x1bf2335c24b03b6 0x207c29b46fd8f9e 0x1cf417e88010e2a 0xbf62ea84b50966)))) (q (q (q (w 0x1eca16ac65b05a9 0xe9c24742fb85f6 0x1ccc32443ab8756 0x7ec36a82f28e67) (w 0x9ca0fdc419080a 0xbbc0c7475f8ebe 0x1fca0c7c4a70956 0xe92177c26f0f96)) (q (w 0xbbe32282ef0e36 0xbbc412817b0e39 0xbbc25b4335866a 0x188c24f42ef9006) (w 0x127c17f8714894f 0xa0c31180cb018e 0x1d6217fc08b04a2 0x16fc25083610c06))) (q (q (w 0x554034460387b2 0x5e41394623804e 0x1c6e02480cc8c8b 0x2a40528343011d) (w 0x1240c88068811f 0xe431143438faa 0x9c413a82870fe6 0x11439181f50e02)) (q (w 0x1f6c1a180068073 0xd0e3918025026e 0xbba311c2870c89 0xa243b542ef8e32) (w 0x8341d24285850a 0x8c4009808e8c8b 0x1c9a047c09b0dca 0x9c01a815f0eb6))))) (q (q (q (q (w 0x93c32d81790016 0x2c010800e8e33 0x3e003800d075a 0x1c540148363093d) (w 0x7642dd4363823a 0x1d6604682b08b77 0xa341b183890969 0x1c6a1b1c25108fe)) (q (w 0xf8c250471b851e 0x12823adc7150562 0x202c064476b87ca 0xe942cc47cb819a) (w 0x93c32d860d07ce 0xdfc04680c887cf 0xdfe04580a4811b 0xb5c2cc822b0151))) (q (q (w 0x127c23e82b10c1a 0x93c32d87150942 0xa3c1c4842a85af 0xb5416b86968857) (w 0x464089828f0856 0xf9c28242d5849e 0x1c5440f84a1093e 0x1a5a1f3c24f0cb6)) (q (w 0x1416250864902b6 0xce045828d0065 0x1a5c00580070205 0x141632d86490a0a) (w 0x1fd21fec3a507f9 0x8bc11881ff02b6 0x43402380c90146 0x196c28283fd026e)))) (q (q (q (w 0x292023c389049e 0x264006823102b2 0xdfa023c0470112 0x4dc11880070026) (w 0x41c1cd41598136 0xdfe05e80b902b7 0x11e127865b008d 0xdfc02383630065)) (q (w 0x196c16a83e702b2 0x1a5a019c385049e 0x128424f84ef08e6 0x196c08c842906be) (w 0x1c7c1834047849e 0xb561ee844482b3 0xe2637e824b0fcd 0x7221cdc24b0e51))) (q (q (w 0x209c0b141c9858a 0x4143807305d6 0x49c0b2802d04e6 0x13f40d781ad0bd6) (w 0x16b412d85e30b6a 0x36c25c85010a7a 0xff604b860709c2 0x42f5802f02b1)) (q (w 0x17bc03881270252 0xa6c0e2861b0ff2 0x144406d83fd037a 0x181c25c84e10a62) (w 0x1adc05f82ff00b6 0x96c2f485e30b6a 0x25c07085ad0be6 0xe1417741598bca)))))) (q (q (q (q (q (w 0x132c14585ef1052 0x17a42e181590c66 0x3842d686210be6 0x28c395415981de) (w 0x127c38a86670c66 0xe40468719090e 0xd0c2db8623008a 0x19b402080bf05fe)) (q (w 0x18842d68159049e 0x17942f485f301c2 0xc3416a40a381de 0x6f40e283070bde) (w 0x17ac14e82eb005e 0x9dc14382830002 0x9c403881270252 0x14440ef80db0ff2))) (q (q (w 0x186c27085310a3e 0x2fc02d86070972 0x1adc2e18641012e 0x122c12d85e30b6a) (w 0x16b42f280a3098e 0x16620acc0ef01c2 0xa643af42d5848e 0xd6c1bd42ef84ee)) (q (w 0x12a430782f1066e 0x6b423384bb0536 0x9cc0fa81650be2 0x16242f185e704e2) (w 0x12e428082ef09ca 0x1fa42f54337898e 0x1bcc16c82a30d0e 0xcbc25d837506e6)))) (q (q (q (w 0x11401c808d0be2 0x92c09b866d0b6e 0xbbc19b828705d6 0x181c25c85310a02) (w 0x2fc02d85f50e46 0x18842d68159016a 0x28c24584c701c2 0x3bc2f285e90d6e)) (q (w 0x1542bb82228073 0x78c0f0880701b6 0x145c270851102ce 0x130430384b904ce) (w 0x49c2c0405584f2 0x8ec051c23702ce 0x56610a81ab035e 0x7043fc86910c35))) (q (q (w 0x2cc0ac829b037e 0x12e402a85010a22 0x16d42f386330bea 0x6b202ac0970bc6) (w 0x19cc15d811f02ce 0xa5c11d82370a02 0x186c25c859509fa 0x17bc0f284cb038a)) (q (w 0xd8c401882d0be2 0x17a42da85e70916 0x19e208fc4b70946 0x49c091829d037e) (w 0x36c3fc80b304ba 0x186c270851f0a22 0x197432086070972 0x25c2f185b50bce))))) (q (q (q (q (w 0x28c0d741278b86 0x140406d829d035a 0x181c25c84e10a3e 0x20a42f784cb038a) (w 0x9dc14782eb0296 0xe140938363023e 0x38431085ad00aa 0x16d42f385c3012e)) (q (w 0x15602d85e90bc6 0xb94066840b0e6d 0x26c347837f008a 0x17b4090822d0462) (w 0x1e6430f81af02ca 0x161406d40a38a02 0x47e30384e10a2e 0x50c1ec80470601))) (q (q (w 0x14cc18c4047849e 0xba419982c309e6 0x1a1c031834d069e 0x17bc02385eb056e) (w 0x178c2f381bd038a 0x11e35b805b0bd2 0x1a3c148819f05c9 0x8b4118868b0136)) (q (w 0x28c0b285ed0242 0x1e6430f81af0147 0x93c08f80d3008e 0x3ac2f2805500b6) (w 0x9e407085ad0c42 0x14c401c85c90bea 0x12e428086070a7a 0x3bc31984e50b12)))) (q (q (q (w 0x8d405140478d6e 0x85430f81ad035e 0x14042e485f504f2 0x18cc27285890972) (w 0x34e3aa81b08147 0x12e4280816f0576 0x34e0698262824f 0x334065804b0eb1)) (q (w 0x1ff42f5831d0706 0x17b40698165034e 0x17a408f80ad024e 0x1404303853100b6) (w 0x165c2a884b909c6 0x10742f64159837a 0x6ae0b2816f0346 0x48406380a10465))) (q (q (w 0x98c0d880ad03be 0xbac02481ab04ce 0x16c0ac824b048e 0x6f425c84e30a02) (w 0x19c4046870a8143 0x2642db41598092 0x1f2c1048045045e 0xc741c181590522)) (q (w 0x69c3fe85eb0286 0x34c05685ed02ca 0x16c2f4811f024e 0x138c28086070a62) (w 0x6f42cb85510972 0x5662e486330142 0x2341a380ad01b5 0xf2c18482b1092a))))))))) (q (q (q (q (q (q (q (q (w 0x110436a830d0636 0xbac024819f0886 0x2840ac824b048e 0x6f414d81c50bde) (w 0x15f402385f30146 0x139413c84e10a62 0x17a431985f50c0e 0xe42e4805500b6)) (q (w 0x16b431086b70bca 0xe6a023c0ef01c2 0x36c1a882eb0122 0x17b412f860f0e4a) (w 0x187c0d68465014e 0x9dc14b8299096a 0x3842d686210d6e 0x12e4280860709c2))) (q (q (w 0x1d8c14681fe8147 0x11417185eb019a 0x26c04c868f0cf6 0x8b411880ad0162) (w 0x5b40b38121023e 0x8d412185ed02ca 0xa7430f81ad035e 0xe142e485e30bce)) (q (w 0x29e25c85010a3e 0x69c3b287fd0bd5 0x49c06985ed02ca 0xa3c14682eb0496) (w 0x6f40e285ef0142 0x138c2a880a3014e 0x12e42cb85310a02 0xe1432e85f30c0e)))) (q (q (q (w 0x15402d80470066 0x1adc2f280390b92 0x3bc07085ad0c42 0x11e07085ac8073) (w 0x207a02ac7130e9d 0x12d2050c7b51042 0x28e1ba838b0dfe 0x127a053c2530ed5)) (q (w 0x1b72058c25108ea 0xadc1df40d38836 0x13943058520823f 0x196c40841598626) (w 0x180c1ec86f082cf 0xa440ce80c882db 0x100c0c98184833b 0x117c0428624830b))) (q (q (w 0x16422f408588ba 0xf6402a405988ba 0x101413b870280ab 0x128416886130f62) (w 0x100a0d5c75708fa 0x204c29b41bf833e 0x11c4128825305fa 0x1d5c31441c18fea)) (q (w 0xbca0e2c3d90832 0x4842dd84f10d46 0x8d41298793001e 0xf641da81e50356) (w 0x6ae20c86e30f66 0xed400782890669 0x19f41f981b0801f 0x14c4094805b0d0e))))) (q (q (q (q (w 0x154425c85010c0e 0x173c2de85d90b2e 0xc8c3e9850e842b 0x11c40ef845d044a) (w 0x8542eb42378ca2 0x90e02d858c842b 0x12e428086070a62 0x175c2e085970aa2)) (q (w 0xb640c185da84bb 0x173a12fc4090cfe 0x1544121425d84ba 0x14fc29d85010c5a) (w 0x16f412e82148487 0x168210ac0390b82 0xc3418a844303b2 0x14c41c9806284bb))) (q (q (w 0x17741cc867d0aa6 0x173c2c98097046e 0x18cc2eb812900b6 0xe7c2ec85d10cba) (w 0x8de28982448253 0xd32094c1290b81 0x164c04b82430722 0x17442e085d70b9e)) (q (w 0xe42de82150252 0x1c6c09d85368253 0xe141b181450792 0xc242d580ad0566) (w 0x14c407180ed01b6 0x16c2ea860709c2 0x17042e780970b7a 0x4a402a85db0626)))) (q (q (q (w 0x18aa10ac0390ba2 0x1b5c401840b0f7a 0x157c07185ab070a 0x90e25185bd0b2e) (w 0xa8a148c2530a6d 0x174410a83970486 0x1b210ac0390bb2 0x1e5c009812106d6)) (q (w 0x14da009c1450792 0x1ec438d84b10426 0xe1409d82d3063e 0xf241e18013015a) (w 0xacc06d85ab028a 0x138428080e301da 0x175430384b90a92 0x25c2de805b0ba2))) (q (q (w 0x1682036c5c10b9e 0xacc18683150026 0x173c1ac806c8027 0x1e52036c5d10bbe) (w 0xe142e2837302de 0x16ac0568323016a 0x157c07180db0696 0x181c2cb84e10a7a)) (q (w 0x173c1ac85bd00b6 0x1b41cb80b58bbe 0x174410a85cf012e 0xe42ec81290b82) (w 0x15bc375830880db 0x181c2ed85310626 0x16c09485d100aa 0xc1a09dc0390b7a)))))) (q (q (q (q (q (w 0x4e2de830b0026 0xc0c19186df06e5 0x36c2a4834b015a 0xb642e7809706b2) (w 0x14f42a385010026 0x181c25c84e10a62 0x17042e8813b0bbe 0xe42de805b0252)) (q (w 0xfd426185da8277 0x14c42af8183060e 0x17120a2c6070b2e 0x76430f853705fe) (w 0x175435581bd03b6 0xc240e1829e83b7 0xc4c2b78439097e 0x51416d81db0bb6))) (q (q (w 0x181c2a385310916 0xdca0a2c4b90a02 0xe540edc2d906ea 0x5c40004215860e) (w 0x85418183f902de 0xd2c15c832300e6 0x5142ef83590a92 0x3b406d85ab015a)) (q (w 0x14f42a3855f01c6 0x181c2cb84e10a62 0xe5c15185cf012e 0x16c03685e10276) (w 0x17042e885cd0b62 0xe42de85d90252 0x4c2a582a680db 0x139429885010ad6)))) (q (q (q (w 0x1cba09dc6070972 0xf2c09d41458e26 0x174402a85db028a 0x16f402d806d0252) (w 0x6ac2e241718072 0x90e2e085d5001e 0x5ec23287850b89 0x60c16c84050c4e)) (q (w 0x14dc21082430bb6 0x1d442e085d1103e 0xb7c19183728487 0x90c1a887150696) (w 0x16c09485d5070a 0x17042e780970b7a 0x1c1422942438072 0x180a14cc1e50fd6))) (q (q (w 0xa642e282ff0522 0xa462ea83d90b76 0x8d41bb81a702b1 0x1fac3b3822501b2) (w 0x36625c851103ca 0x36400080710a19 0xc2401782b9056a 0xa442ed83130306)) (q (w 0x2b42d582430bc2 0x25c06d80e301da 0x144427186730b9e 0x165427085310a7a) (w 0x16c42e986070972 0x16f402d85d10b9a 0x5c41ce85dd072e 0xe42e0806d0252))))) (q (q (q (q (w 0x3c41480ec805f 0xcac2ee400f8142 0x634254846508ce 0x14dc29282010216) (w 0x1a341ee85e10662 0x176c18783110832 0xf2c159813b0612 0x48409183c50792)) (q (w 0x102c0cb81ad0362 0xb64204840102ca 0x17342d885d30026 0x181c29885c10b7a) (w 0x13942c484b90a02 0xc3c340862a8027 0xc942d5821507b6 0x2b415c82b50646))) (q (q (w 0x15241a580e301da 0x173c04b835901b6 0x16c42e985d50832 0x13842ef85d10b9a) (w 0x181c2a3853d0a62 0x852038c4a30bba 0x36c1a580ad0646 0xc4c2e7809706b2)) (q (w 0x16c2e880710bb6 0x14c427085df0b7a 0x1c630385470a7a 0x854189838d031d) (w 0x36c2a480ad056a 0x173c04b8359064a 0x178423384510646 0xe5c1ce85dd00e2)))) (q (q (q (w 0x151c2c486730026 0x13942ca84e10a62 0x17442e685d30c0e 0x16f402d83ef0b82) (w 0x4a401c802f0bbe 0xf640e0401380da 0x20040aa87b2805f 0x861ec8021078a)) (q (w 0x15d428884e30355 0x841cb81e508a6 0x1712036c1c508ca 0x7143ff806d001e) (w 0xbc2ee80210546 0x18cc32e84c90bb6 0x17542e081290026 0xf5a007c0390ba2))) (q (q (w 0xc4409581510b36 0x1c3430883b905ba 0xe6415b868700c6 0x14e42cb85510c5a) (w 0x16c421985cf0b2a 0x16c24585d10b9a 0x173a009c0390b7a 0x176c189802180c6)) (q (w 0x16c2cb862d0026 0x4e01c85bd0ba2 0x36a036c05b0b79 0x8c428180910436) (w 0x4840958125039a 0x49c30f81b1031a 0x13842cb863702de 0x1d0c3a040718c0e))))))) (q (q (q (q (q (q (w 0x1c42e287cd0f42 0x18c3c583130bb6 0xe7c2ec85cd0b62 0x16f42eb85970c5a) (w 0x4c2ee806d0b9e 0x175c00785d1049e 0x148a009c0390bb2 0xc4409580a1864a)) (q (w 0x18441a482dd05b6 0xd6434380630e1a 0x14e42cb862d056e 0x174c02d85cf0b2a) (w 0x3662de85cd0b62 0x171423286ad00e1 0xc4c191869d08ba 0x14e4184878b0692))) (q (q (w 0x165c2ca857d0c5a 0xadc2e685b109ca 0x3642ee806d06b2 0x177c007839f0ba2) (w 0x175c2de85d90026 0x4e01c85cf0072 0x1c543ad87470a6d 0x107420d841902ce)) (q (w 0x168418984010bb6 0x1a1c3c5830905b2 0x14bc038c2b70baa 0x3c2de824f0ba2) (w 0x175c03685cf0072 0x1b61d080390026 0x136437e802b0e89 0x176c295841d0cd6)))) (q (q (q (w 0x24404a83250802 0xc34189830f0622 0xd341a482d90b42 0x1a1c3c583090e1a) (w 0x165c2ca862d0a72 0x17342d885d30baa 0xd6402d82b70b7a 0xe842ee85d70b7a)) (q (w 0x174403685cf0bbe 0x1b601c8013001e 0xf2c11684570939 0xe5c1df83b90242) (w 0x93c316855100e2 0x173c2e88597056e 0x3c01c85bd00b6 0x14dc0f682d480e3))) (q (q (w 0x2442ed87490cd6 0xd342d0830d0626 0x18b429c878b00c6 0xadc2de85970b2a) (w 0x59412f40d98bae 0x48e31b862d0362 0x614092c367096d 0xd6406c41298802)) (q (w 0x1c402d85df0ba2 0x3c2eb801300da 0xe42e780390b7a 0x1b607185aa8027) (w 0x203a019c25b0066 0xaac1c082e10186 0x1f1c04783e70b66 0xcc2e2866d0082))))) (q (q (q (q (w 0x197412786330baa 0x4c26485db001e 0x1172019c0390ba2 0x192423883610e7e) (w 0x93c31985d50066 0x13242ed800f0cba 0xe7c01c85d10026 0x1ac40bd83e68067)) (q (w 0x1ccc1d0867f0252 0x17540198419049e 0x174426485db0c66 0x3c009865d0072) (w 0x6c41f881828027 0x484280862d054e 0x165c2b585db0796 0x1540a285910972))) (q (q (w 0x17642de82a309ca 0x3b41b185aa8067 0x1aec1f0853701c6 0x175431e84710fea) (w 0x111c07640418ba2 0x11d438a81390a6e 0xf642df84a1078e 0x3c12780130baa)) (q (w 0xf2c2b740718072 0xa7a047c313028a 0xc2425f856505b6 0x14c42a3856b0306) (w 0xa040e185610ab2 0x1eaa06cc31309f6 0x30c24e827502f2 0x1c042d981390782)))) (q (q (q (w 0x3642e281f50cda 0x1c42ed808f072e 0x16c01980410bc2 0x17442ea82bd0b9e) (w 0x50c306848b0b7a 0x17640078013049e 0xa8c02a40338072 0x18cc26485db005e)) (q (w 0x4c01c85d10066 0xce127816c805f 0x1ac436682d70b21 0x12da020c24f0286) (w 0xf9c29b841f0412 0xf8434782e30bfa 0x50c1e38231045a 0x1754306863d049e))) (q (q (w 0x1c5c2fe853680e3 0x4e416b83c105be 0xaf431e804100e2 0x93c0a1860d0baa) (w 0x176c1e585668083 0x6c202ac055028a 0x114c2e280db04c2 0x119400e80910242)) (q (w 0x16fc3018033078e 0x183415e85bd07b2 0x14a2019c24f0286 0x114422a846503be) (w 0xe0c1bf83730646 0x60c16c80e30b56 0x1541cb80330bb6 0x19cc28084ed0c5a)))))) (q (q (q (q (q (w 0x165425c85970ad6 0x18342ea85dd09ca 0x16f402d824f0286 0x15ac31680548067) (w 0xcc1ce84e50b2e 0x16f42e8805b0082 0x3c0098039005e 0xcc02086328067)) (q (w 0xe40078013005e 0x30c1428272805f 0x5bc2e2866d0b66 0x12e428081b102ca) (w 0x1fa42c8812100b6 0x176432e85d50546 0x50c01c802f0b7a 0x1dba019c00f0026))) (q (q (w 0x16ac0ec816f0c56 0x140407180ed0362 0x174425185d50972 0x16ac1bf871a8083) (w 0x148407180ed06ea 0x176c02ac5d106b2 0x164429b81210082 0x50c2e787e90dd2)) (q (w 0x10429b407180b6 0x8c40f681210272 0x24405a4041845e 0x176c02a8536811f) (w 0x8c402081ed0272 0x1c41cb808f045e 0x17440a1803300b6 0x176432e8013001e)))) (q (q (q (w 0xbc2ef85cf0b7a 0x54c0b440338072 0x16c04a81b1035e 0xacc1a68349064e) (w 0xf2c1e283c30242 0x14e42808469092a 0x165425c860f0afa 0x174c2ee82a309ca)) (q (w 0xf12020c5d90b9a 0x125422f83cb044e 0x1394307857d08ca 0x1bb439e4071846a) (w 0x1a9c051408f884e 0x23c2ed852106ea 0x15f423284950796 0x14dc047c4e50c1e))) (q (q (w 0xcc11a824b048e 0x3c2e885cf06b2 0xe401785df0cba 0xb3c383834c8067) (w 0x1c4c36983c30566 0xa8c233848f0796 0xcf2051c5cf0bba 0x17140fa86b3003a)) (q (w 0x164409081b102de 0x5bc000401d8b7a 0x38c03982b90056 0xd3406d81110362) (w 0x24404c81210696 0x16c40f6822f045a 0x14042ca85390b9a 0x16f402d84b909da))))) (q (q (q (q (w 0x9f415c85808003 0xaec1a680db04f6 0x8b42e2809103be 0x52c09c87c90462) (w 0x14e42e685b10ba6 0x178425c84ed0b2a 0x9741ca402b8bb2 0x1ef42ed840b094a)) (q (w 0x13942a281270502 0x9d2039c6af0ab6 0x19342d981930186 0x1cc2e281f50cda) (w 0xe5c000802b0a6e 0x50c02d80a3003a 0x17441ac8013001e 0x165429c84e50afa))) (q (q (w 0x177c2e784b90a02 0x1784017865d0b7a 0x601c85d90066 0x187c3de86750bb5) (w 0xdbc2bd401d8502 0x742e281f5052a 0x11941e5839700b6 0x183c24a853700e2)) (q (w 0x8d412582470082 0x15f42ad85010002 0xd6427286af0972 0x4c00785d10b9e) (w 0x16f401785df0cba 0xe42ec80330bc2 0x7604785e08003 0xb8c2d5838506e5)))) (q (q (q (w 0x16cc0718323015a 0x24404c834b01b6 0x165429c85bd00b6 0x1dda015c4b909da) (w 0x154290853706ea 0x114c39a84650bb6 0x6bc1cb83c1037a 0x77c09081390246)) (q (w 0x4015822f0462 0x177c2e783590bba 0x50c2de805b0ba2 0x19cc2cb800f0026) (w 0x197425c85010b2a 0x852015c02f0072 0xad4056802d1056 0xc8c19383250572))) (q (q (w 0xd2c1a680db0362 0x8bc11680910242 0x165429c84e50a8a 0x18b425c84ed0a02) (w 0xb3c054402d8b2e 0xf0c36987130456 0x77c22983970b22 0x119c24783cb005a)) (q (w 0x15f4339802b0bc2 0x16c42e984e50b2a 0xd642ee865d0b9a 0x174401785df0b9e) (w 0x50c01c85bd00b6 0x14da015c00f0026 0x92c12386a1003a 0x173c1ac802b046a)))))))) (q (q (q (q (q (q (q (w 0x177c32e800f0ba2 0x7601780390bba 0xb8c23181f7020d 0x6c40b2876306da) (w 0x16f425c850100b6 0x48401c802f0cba 0xe7400781430b22 0x1c40098001003a)) (q (w 0x3c2e885cf06b2 0xe401785df0cba 0x4009801d073a 0x3e05d85b28003) (w 0x117a009c1910fe5 0x40a00ec2090426 0x8bc11686e50132 0x46423c842c8057))) (q (q (w 0xbe04b86f8805b 0x3bc019c0e90b4d 0x1060d280010073 0x1a4a02ac3a50ca1) (w 0x1c3e8405b802e 0x8340ff40718016 0x23e1ee857280e7 0x1ba051c0990d3d)) (q (w 0x51c34b406f8ada 0x103436340a98b32 0x4e40af83c4816b 0x36636883ea8177) (w 0x1ea2074c3a707a9 0x44c0b341238236 0x4a61d48416824f 0x10e208dc11b0851)))) (q (q (q (w 0x76408d412b897a 0x4ee08382748237 0x17b20a2c1970fe5 0x7cc0834147881a) (w 0x54609f83ec8297 0x5562e383590b91 0x9920acc1151011 0x1eb40da416784fe)) (q (w 0x5b60aa85ca82d3 0x126a0b7c1310cb1 0x3bc2ed417180ba 0x16ac05b800e82f3) (w 0x224052400f81c6 0x38e0c086b4814b 0x5ee0bf81f304e9 0x175a036c0ef00d9))) (q (q (w 0x3bc2d9418381de 0x3e077800e830b 0x1cc20c6c0270149 0x1743eb418f83ee) (w 0x5ec0bf813a832f 0x5be0ea816e8277 0x5ee0ea81310369 0x1c420d3c247045d)) (q (w 0x1e7c2ee41ab883a 0x6b62ec85d70b8a 0x1672040c0810105 0x14da041c0fb01f2) (w 0xa43fb40f981de 0x17401a808d00d6 0xa60eb8197008a 0x9d201ac3270141))))) (q (q (q (q (w 0x3842cf406b82fa 0x3bc2ec408d81d6 0x174207dc5ed0143 0x3742d3417d8922) (w 0x39c2d240dd8b56 0x16a407a85a281cf 0xbe422c40838106 0x1c9a07ac2f509e2)) (q (w 0x3bc2f0419787ca 0x12342b741af8bea 0x6c61898521016a 0x17ca070c0e101cd) (w 0x17ba073c5df01de 0x11c2e84147828e 0x75c0dc404780da 0x70e0eb831c8383))) (q (q (w 0x176a0e2c05d0309 0x11020e6c4c9099a 0x38406e41d98642 0x37e06f85a081bb) (w 0x3860f881730749 0x1d4a047c113011d 0x3bc2e442158df6 0x384138421b8b8a)) (q (w 0x5043b640e184e6 0x90e0e780ec844f 0x9ba12dc1351029 0x8540fc80b7020a) (w 0x51c2fa40b78df6 0x5f601c817c828f 0x5e42f742158002 0x97e0c185ea84bb)))) (q (q (q (w 0x3b2130c0330ba1 0xeb402a426583a6 0x1a603480ec80ab 0x8ac08380170375) (w 0x5c3ee427383e6 0x9ee3ef84f484eb 0x13c02981b70d6d 0x9fe07285a080a7)) (q (w 0x18a0a4c0190291 0x68a140c30d009e 0x5dc15141a382e6 0x73c11381b50b22) (w 0xa4607785dc850b 0x68e14380490345 0x56214cc1a1019d 0x2404e429b82ba))) (q (q (w 0x109c3c1409d8006 0x1b8c0cd86a8853f 0xf6004803c854f 0x108427881990249) (w 0x96633b8258824b 0x169a155c05d1031 0x75c2ed40e581ca 0xaee09f83c8856b)) (q (w 0x2a2020c0410ba1 0xf9424b853703a2 0x11fc22186e3087e 0x1adc344861e8153) (w 0x65c0de853703a2 0x146c3d8833f0daa 0x17440e685d50152 0x12cc23e847f096e)))))) (q (q (q (q (q (w 0xaf62e2865d0c66 0x14dc12a81d10001 0x1ec436a82d102ba 0xb0e259847f0baa) (w 0x169c11c823f0251 0x410f81ad0253 0x62c0e885d90d6e 0xac429b82e701ea)) (q (w 0x10fc3d185d707ca 0x170416184430dc6 0x174c2ea84a30916 0x13242ee85cd0b62) (w 0x11fc25b85d1039a 0x197431984b308fa 0x1e2c2e741ad8b8a 0xaf42eb84ff0a62))) (q (q (w 0xb2415185d90786 0x11f4169851b0b42 0x65c29b81d10d6e 0x1b5423f84b7067e) (w 0x12cc0d680a90f62 0x7342ea86330cba 0x65c29b81250ba2 0x2a43d8833f0daa)) (q (w 0x17440e685d5035a 0x12dc32e84b308fe 0x1a2418341ad8c66 0x74427886b705b2) (w 0x65c15e85370bb2 0xcfc28085310daa 0x1584186851b0f62 0x17540d680a90ac6)))) (q (q (q (w 0x12dc3bd85d1039a 0x18cc259847d08fe 0x1e8c31e40a98cba 0x17440e684b70baa) (w 0x48a0d6c65d0c66 0xcfc0cb853706d2 0x7342ea80a9035a 0x12cc23f84b70ba2)) (q (w 0x1572054c65d0c66 0x17642e2821f0252 0x3d438e86b70002 0xb9c0c5819103a2) (w 0x175c1f282b10a6e 0x110c371843f0f46 0x11f405485c10586 0x12dc2ee846508fe))) (q (q (w 0x1974245877b0966 0x174c2ea86330946 0x73426485cd0b62 0xcfc24f40a98ba2) (w 0x3d6109820f0d06 0x75400080f70b4d 0xf9441184410b42 0x3de2e881cd0cba)) (q (w 0x15d427180af0d09 0x7942ec839908a6 0x11c428d85dd03f6 0x18cc32e846508fa) (w 0x48e2e881cd0baa 0x43ba87790369 0x12c419f849f04aa 0x3d413b82190246))))) (q (q (q (q (w 0x11040c981130baa 0x175c14485c50332 0x19742e881cd1026 0x18cc054828f0b56) (w 0x93c07885a68247 0x1754258833f093e 0xa3c2d5865d0ba2 0x48c2e086330152)) (q (w 0x154c298802081e3 0x14c2ec83990776 0x1a5c2d081fb0242 0x11c424b851b0bba) (w 0x48c2e080f108fa 0x204c22085d70796 0x7340c981990512 0x2a407a830d0ba2))) (q (q (w 0x8632e86330baa 0x3d401080f70a6d 0x2a42ea86330cba 0x14dc31e86828043) (w 0x10fc3d1829f07ca 0x17440e680a90042 0x86319865d0baa 0x18cc2f4863d0961)) (q (w 0x133426585ef0f46 0x16b2029c65d0042 0x46c21585a301e6 0x11fc23e82eb0562) (w 0x10fc3d183e500a6 0x17bc2f486330cba 0x14e01084cd0996 0x19743ff80f50965)))) (q (q (q (w 0x8426685e90c66 0x404140a980a6 0xf94411844103aa 0x20e26684cb0bde) (w 0x17a423e851b01d9 0x18cc02984cb0bde 0x14e01084cd0cba 0x14c259828f008d)) (q (w 0x1334054808305d6 0x86319865d0042 0x1c54053881f05d5 0x17bc21384250922) (w 0x841d885d10996 0xe2029c65d0c66 0x20e029865d04a2 0x20c24f87150065))) (q (q (w 0x10941d8865d0ffe 0x13343198021039a 0x27c01c403380a6 0x1c54053408380a6) (w 0x29c04185a6814f 0x109c21280330a6e 0xec402981cd099a 0x8632e86330042)) (q (w 0x10c2019c0df0b55 0x1dd2029c00b000e 0x1fca041c1d10f22 0x11a054c25304a2) (w 0x1ec2d940df8516 0x3ce01c87fa81e3 0x1e9a07ac02109c9 0x48e12680f78262))))))) (q (q (q (q (q (w 0xe22094c1770fe5 0x8435741978132 0x7360108606835b 0x11820fdc0210c35) (w 0x6fa109c2130412 0x1cb425041bf82ee 0x13840e642198462 0x8e604480c8843f)) (q (w 0x8fe20684bd0d85 0x74138836f08c5 0x66c24c428983e2 0x5240da429f833e) (w 0x5fc33f4149836e 0xb0e01084b8857b 0x1982164c0210b29 0x1740ee42cf8f2e))) (q (q (w 0x9ca168c6590376 0x9ce11581bb006e 0x1dfa169c1e504d1 0x2bc27442d583aa) (w 0xce423640af82ce 0x162413c858b0952 0x3bc2db416789ca 0x57c09142d78b66)) (q (w 0x8a40f481f5102e 0xb960e883a485c3 0x5ee0f4817b036a 0x196c0f4827b0749) (w 0x7a6170822b0452 0x1b12114c3130255 0x26c0be422b8042 0x19942f5414b8296)))) (q (q (q (w 0x7a60f4814a84f7 0x1adc0a586fb008d 0x37e35b81e901be 0x37e06f81a50429) (w 0x52e32d824f0551 0x11720f4c17f0805 0x7b40d342a986ca 0x16fc1af8254834f)) (q (w 0x46408d84730a4e 0xc5c18442558226 0x55c33b87f285c3 0x92423a85be85cf) (w 0xc3cb86d885df 0x10d2179c13f0b22 0x5a215fc2bf0582 0x8c2160c4070262))) (q (q (w 0x8426a40df81be 0x6600c805a85eb 0x192a02dc35d0c11 0x1a540c982e7075a) (w 0x1ce4107815703ea 0x55e0fa822f0466 0xb32117c3590c09 0x37c11642cd8282)) (q (w 0x5161d8814481bf 0x1bd2173c7e50001 0x23401942f98516 0x236238845c8067) (w 0x28a079c09f01e5 0x45c05340a3848e 0x45e14f81e8814f 0x2d20f4c26d04e5))))) (q (q (q (q (w 0xa8401a40b5897a 0x6c626281b0806b 0x162a139c17f036d 0x2f4014429f8982) (w 0x2f616c83048053 0x1ecc3548255085d 0x1ae061806a84ab 0x6da061c27d081d)) (q (w 0x67406542a18fc6 0xbf614580b6833b 0x18217fc1770291 0x1d72180c0050012) (w 0x17e42f785f30bfe 0x402f88188607 0x15ec007803901da 0x200c0cf86d6801f))) (q (q (w 0xc160e78170833f 0x1eea186c1d30265 0x754172430f88f2 0x10040a2840885cb) (w 0xb4e01082d28623 0x91c051861902b5 0xe7436583108147 0x11d43678014862b)) (q (w 0xb460c082d08633 0xdea07bc1d501ed 0x9439d42f185e2 0x842cb402580be) (w 0xadc1cc86c88637 0xc7e238869a863b 0x1bf20a1c24f0285 0x83c02a43258fe2)))) (q (q (q (w 0x200c324831f0422 0x7dc03d863a80ab 0x216042849e841f 0x14da108c1490001) (w 0x7e43b0431f848e 0x87e10f80da8657 0xac202ac19f00a9 0x7e2165c7730596)) (q (w 0x5843e741338266 0x8c61d782310466 0xd02002c0050f81 0x12119c7970282) (w 0x45c17b40058136 0x1c41d6879a85ef 0x6cc4068308865f 0x15e40b341b3809e))) (q (q (w 0xcec0e3844b02cf 0x157c206879d07ee 0x8fc25c84e30aaa 0x71c0b3430984f2) (w 0x112c0e4843682cf 0x1e741fb833b0612 0x138c2aa855f09be 0x9e411f83390972)) (q (w 0x71e206829f05da 0xbb40e382c502d5 0xe8c09584370476 0x12e428f855509be) (w 0xa7c13c823f0672 0x16b881a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425561),(2,8929061901823173140615),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,102816283992161),(9,1026919682966642856),(10,9187577560622870315190),(12,1094477526070321287),(14,133605830926517),(16,129),(17,1085496717980590253),(18,53199193202678539496857735),(20,72846193135295276053045387),(21,828762948696744074),(22,9335147007963584495797),(23,1396214296614469687),(25,1278096),(26,2332724718724998253256490438705158),(28,1245281),(30,96768768565387),(31,129207784136843),(32,524335),(35,156),(41,8412526041763293757582),(42,1139547611231650008),(44,9003105606937009897652),(45,4722911475605000618009),(49,1504258906229702670),(52,96766553849992),(53,102816284008587),(54,1278049),(55,576522881690107921),(56,1026919682631073959),(57,1103514962096447634),(59,990895282651816076),(64,133605830647955),(65,1085495065290580110),(66,75264635376617605148655798),(67,63475173277808086433841299),(70,1139547611231699154),(71,9298244509318174343337),(78,10201784459),(80,15704342625),(81,824258249356419210),(82,6789108968389319221384),(83,1121528812057993369),(84,9187505471138766872729),(87,4611951758295139794958),(88,1121529912375025817),(90,563013732679901276),(91,8965964399368870273158),(93,1040455771018895529),(94,1504313883556061254),(97,114852675792886373519155245),(105,1085496716571312273),(108,9150670557827942449320),(110,1278104),(111,1121499123901980838),(112,73450656103665879947215002),(113,129207784300683),(114,10201071633),(115,2031736),(116,297137347494716228791800496162),(118,144),(120,698140964632444992),(121,25),(122,413),(123,1085468677548400809),(124,98967590600801),(125,1917034),(129,91819019944070),(130,94018043199622),(131,98416089710726),(132,124804368777350),(133,14905419600110310195234),(134,92918531571846),(135,95117554827398),(136,99515601338502),(139,1058470169796796589),(141,1121528812594897041),(142,9187397382547679944840),(143,1612345298024849446),(145,1121496924341788841),(146,139103992946861),(147,9298280541960329830545),(148,8670996634326321684648),(149,563012083009585200),(151,10847144907794660253702),(153,601695382979488905655938588810),(155,100616656593031),(157,71031291808897980798419078),(161,1121523313090437255),(162,130304208887976),(163,1135039063197065312),(164,8486322025807343861928),(165,16711983287),(168,74962256293718160435437736),(170,102262702284858),(171,1094477526070411414),(172,8929061902373466005673),(173,828762946549137542),(177,1540279456911474743),(179,1427417853830152761565665606005765183031877666),(180,8633913992795529773222),(181,11693407058576445147532184591507060052734196973602),(182,136351924822074),(183,1085468127255666827),(184,1058442681200550027),(188,16107044961),(189,596756014607177867081553363110),(190,152),(193,15435874401),(194,80273610948705),(195,132502963167313),(196,1053944578930204810),(198,55616823408919120069157009),(199,133605830877331),(203,69823878640316193571020947),(206,76170444040882567483965588),(207,1139547611231649965),(209,71333523232276441975726225),(211,1094475326912929942),(212,3288653839),(213,9150670557278186627245),(214,416),(215,2064508),(216,4612231016111888146524),(217,100953866267500569766781008),(223,1058470169931014317),(224,1085463728604979342),(225,1085494517279613073),(226,6457018031068129837153),(229,2271877479334687806636249575604240),(230,428),(236,72846414752945283790135462),(237,115459056443467),(243,6442901527),(244,6899906540717217112215),(247,846779546430816403),(252,1094477525801844870),(253,30790016974870),(254,1089971177462849682),(255,1089973376486105234),(263,8966158051953823932563),(264,8486322025807008301209),(265,133604757184693),(266,174),(267,73751411801025943633633433),(268,9187523493234663153830),(269,1523770),(271,1745010702),(275,1040428282691068039),(276,563012083009724464),(277,56630755123222),(279,113643491678320666228826199),(280,8597025012095827361942),(281,9150666051479267565703),(283,2434136759790973803798492227059736),(284,8117274542246364078220),(287,563013732679901244),(289,11879702701),(298,5111783787710920992413176068178065),(299,136351858450599),(300,9150427335406357004440),(301,1121523314097250473),(302,1966192),(303,1884262),(304,1245248),(306,11879702697),(307,576493741612023834),(308,576493191252230170),(313,1058448728581857422),(314,824254950485975175),(317,1053968764360220768),(319,9664200729),(320,1504317184104259671),(322,8929264559408224190609),(324,133605830910133),(328,16241279073),(329,76170997447705630625464474),(330,1099011913835569335),(332,71636972226331059042861204),(333,8929061901823307538601),(336,76171182131347187582713998),(337,16242262243),(338,14794739153262386675778),(339,1121528813870252205),(340,134156727894237),(341,842269349196734603),(342,229),(343,6936818041062713122950),(346,797233351043711040),(349,1040455772025577647),(350,9335137998015013806255),(351,13577380161132188737607),(352,579424854020289055635369484460),(353,432),(355,136351858401432),(356,420),(357,8966176092744169758924),(358,1040455772226838663),(359,8523413676186657964167),(360,72544219934816898037104779),(361,517946396431958042),(362,1085494515534741673),(363,9799024774),(368,1504264402646474766),(370,8892357563211104788655),(371,1040432681274720409),(373,98967590600800),(375,9187573055923462529205),(376,269901155251897008759276847132),(377,8523413677836462317741),(378,35738154893360),(379,76171182131347188388061354),(380,139100771729565),(381,75264524642100620440240272),(382,9335146978822566682758),(383,71032878224385271357874344),(384,9866182799),(385,113648177709826068980858976),(386,1058442131310518411),(390,96218610016391),(391,1139544311152943261),(392,1058470170803470504),(394,75264598447103409489789108),(396,1121529913650462901),(397,424),(398,108203325485551235583762519),(399,6826119560573618430016),(400,8744810635517526139046),(402,68915671624572380950765718),(404,1522279351851835410),(405,73450914353572713774268550),(407,75264524642111064458494120),(414,9298276039463032750258),(444,122408351372412926619615298),(446,139104530301141),(447,828762947287474310),(449,125359158263965),(451,1139536064882999453),(463,15705358563),(464,16242229475),(465,11806479192865622130736),(466,1026919683100868776),(469,1693423836756484184),(470,124806650757288),(486,13872496542763753201720),(489,86),(500,1080992019110232232),(502,9150666051479267508390),(515,8412526042313250930856),(520,6863017558368784269427),(522,1139539910891790493),(529,792729753094414482),(533,139101979648157),(542,96768768532615),(565,14020088512500382261301),(567,9187523509178923942041),(571,14020088512500852293692),(577,109414243783225349371682914),(578,13356005721448725102666),(580,1135043461982617780),(595,75263602106724806187786394),(615,14351864145614343323654),(616,8633913992245169733770),(617,14499438098204019736582),(619,1058442130236776587),(621,1094503917570801798),(622,3449143),(624,3514655),(625,3547451),(626,3383424),(627,130304678666394),(629,9187573042176412975271),(632,129206173704365),(636,3285287),(643,316949224343213723158590046230),(644,70729023428980979902242951),(645,3416379),(648,3547447),(652,14020088508102268911676),(653,1085492868750647441),(654,1540287703315832914),(655,3547457),(661,15052993570294320398402),(662,3088719),(663,2744448),(664,3514703),(667,98967590600768),(668,3449175),(670,3514711),(672,1044962122311065775),(673,842269899086766219),(676,576509136654090295),(678,563012083009732650),(679,3449191),(683,127008760971407),(685,3416427),(687,3481963),(690,13577366650333239771233),(692,824256600088977543),(695,563012083009781840),(696,3416435),(701,102816283992218),(703,3449209),(707,1932092624492707862),(711,1396163716999209010),(712,127008760971398),(714,3440768),(715,3473536),(727,1094503917638443174),(729,80273610948672),(735,1121530463808970936),(765,7564011833272860573837),(767,1117019159009239136),(768,132506923409578),(770,13872496542763753201752),(771,3506304),(772,576527279736946744),(774,1121523314298642585),(775,576527280542253112),(776,4722884455657577693222),(778,12359895052267089952816),(779,1058448728514674830),(780,828762948495417479),(782,576519582752784426),(790,3481935),(791,93693927983656080322551830),(792,851266649558089786),(794,1040432131049119914),(796,792729753295634571),(797,1040432131183337622),(799,3416445),(800,136351656443961),(801,14315123807345938333762),(802,1103507265045233832),(803,56826413437437686706446470),(807,1058448728581857446),(809,1094504467595583658),(810,3383631),(811,1139547611231748312),(812,96768768655499),(815,1044962120432017583),(816,1040432130981970062),(817,13208413754460270542886),(819,923324245609709708),(820,1396207697397170198),(823,102816753819818),(827,102816753819802),(837,103916131229862),(839,98416425255046),(841,1094477526070509718),(842,1094477526070542490),(844,101716571013289),(846,1094498968359362743),(849,127007620407462),(850,1099011915513651410),(855,3408000),(860,70373710807054),(862,61057026490673648194666635),(863,134702725243034),(864,842269899086971035),(869,1121523315976634537),(871,1121529913046130869),(876,6862977020473640075402),(877,623996742166823858302160109778),(880,12322934004627232448586),(883,1139539913509036205),(887,132506923581645),(891,8929066404872709161106),(895,1103452285570842680),(900,8929061901822569136274),(903,1040432681274704047),(905,127558852821209),(906,1121521666105114777),(912,1121529912375042229),(913,842273747780214938),(914,1139539913106366621),(929,9298280541963685331113),(933,1121529913046376658),(934,133604757094517),(936,1121523315305160857),(944,1058448728716075162),(945,1094503917571096746),(947,15089733922307694616582),(948,12214607926),(952,1058449279075868826),(958,1058470170803527855),(959,1040428282691272873),(960,846779546028318867),(963,8929066404873044705419),(964,8966135548799832473746),(966,1040432681274695830),(967,788210208669253766),(971,127008760782983),(974,11585118260682304167978),(978,1040455770549117063),(979,828762948562706598),(983,1053944579802652841),(987,1139544862318485692),(988,8744810635517526138919),(991,75264155684704996470218931),(993,601694174053664785228046057536),(994,1040432130981437511),(999,8412557571359201657000),(1001,1932092074401251350),(1004,8670811983992216232071),(1005,101167351849095),(1008,15200693639618629533744),(1010,1040432681274720431),(1013,11437499272096421175318),(1014,8375664084311025746090),(1015,1121521114201645228),(1016,824254950418882710),(1017,1026919682631098536),(1020,1396163716999208998),(1026,4722884429816101527578),(1036,842269349196734606),(1037,792729753094332555),(1038,824254950418817166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082322,get4 s2082322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x3fe07f810107ed 0xd320e3c17f05ed 0x1d820e4c2b706b2 0x944237423b8d1e) (w 0x99e0108266853f 0xa62148c2910be1 0x6643f642c5868a 0x1f94337853685db)) (q (w 0x17540bd82d503a2 0x9ba0bdc13f036a 0x4fc0da87e505da 0x169c0e7827e84df) (w 0x177c06f824f0fda 0x1abc2b8845308ce 0x71c1cb826f03be 0x4fc0da80210946))) (q (q (w 0x185213fc17f02f6 0xc5c1e383070796 0x191c16c85a10036 0x1f3c0cc84f1039e) (w 0x13c2ea802102ba 0x4fc0da81bd0c2e 0x5ee0bf817b0bb6 0x1742f0828b0065)) (q (w 0x7a40ad827f0ee2 0xa440bd878d0fb6 0x4fc30b81f303ea 0x9d401f85b28067) (w 0x18ec3b0826f00f6 0x3c2019c17f0066 0x91c04e4037806e 0x18ec2788537007f)))) (q (q (q (w 0x1f9434c813f036a 0x6ca03dc6610076 0x1ec2d9409d8796 0x240e7806080f7) (w 0x37606380dc81e3 0x14dc345806100ca 0x2404c807501e2 0x6d434c803700f6)) (q (w 0x18ec3f2813f0cc2 0x16cc04c817c8013 0x2631d80090302 0xf2c3f7805b0bbd) (w 0xf1c1e485a70b9e 0x7c00b809b0db2 0x1f9411a80090006 0xcc09f80210c76))) (q (q (w 0x16e29782e08013 0x15ac316809d0875 0x6f418b84e50b2e 0x176c33081cf0b42) (w 0x7ac17280130a6e 0xa6c00485d50042 0x16aa03dc5bd0066 0xc42f080af018e)) (q (w 0x19843db804f006e 0x82c048818105a2 0x1c2408381190412 0xa6c03d807303fe) (w 0x240ef85c5027e 0xcc07985a7000a 0x92c09440318b7a 0xc438781b5040e))))) (q (q (q (q (w 0x4fc2ea80f30b4e 0x1f0a018c5bd0012 0x1c3c0da87a502c2 0x66c3294033827e) (w 0xcc0af80130a6e 0x17542d7839d03da 0x16f40188009027e 0xc609f85908013)) (q (w 0x2415187970b7a 0x13440018590806f 0x24151813f006e 0x2ec21e40038b7a) (w 0x9b43e78231055e 0x1754001817304d6 0x241518541027e 0x26416340038b7a))) (q (q (w 0xc201bc189021e 0xc15d863b003e 0xe2de80090546 0x2415182cf0b21) (w 0xe2de813f0006 0x2a00fc7c50699 0x18432c81d1007e 0x14aa00bc0170baa)) (q (w 0x1d9c1ad835505b6 0x173c13486090c3a 0x5943e183970022 0x81c17281b50066) (w 0x1a4c31d85c503be 0x841e58161002e 0x174c2e685b10baa 0x4fc00180090bb2)))) (q (q (q (w 0x4611a85df0b7a 0x2c00bc24701c9 0x1840b7865903a2 0x1754008865f0036) (w 0x462d085bd027e 0x1f9438781ed05c9 0x74435182fa8037 0xbbc126832f054e)) (q (w 0x4fc2ea801b0022 0x1782008c0030b7a 0x115c0c9854d0966 0x18ec1cb83210582) (w 0x16cc21e87a50032 0x17540da865902ca 0x242ec85bd027e 0x1ba018c5db0006))) (q (q (w 0x16842ed80210796 0x197c159805a8067 0x16f401081bd0066 0xce2d080110bb6) (w 0x16cc08c80190311 0xcc0da86590062 0x4fc00183010012 0x16a008c0110b7a)) (q (w 0x57c32f82b30042 0x6442d085db03ba 0x4fc00881b90cc2 0x5c29b40198b7a) (w 0x64400c801b03aa 0x175400886610372 0x168400185bd027e 0x5e0ae831e8023)))))) (q (q (q (q (q (w 0x4600880510b41 0x181c304853d003d 0x169c2ef85cf06ba 0x24411a80170492) (w 0x14dc0f6863b0fca 0x16f401081cf03a6 0xda00bc0110006 0x65406e401984b2)) (q (w 0x1c3c00c87ef0326 0x1d404c8009041e 0x16cc0fb85910c76 0x4fc0da86590006) (w 0x16f40088017044e 0xa541ae86fe8033 0x6412687af0bbe 0x1fc04c85cf0b4e))) (q (q (w 0x8d42d981f70c76 0x5c3878659044e 0x4fc00480030022 0x1912001c0210b7a) (w 0x118c14840098766 0xc8c1cb844f0023 0x661918586802f 0x121200fc5150489)) (q (w 0x14da018c51903b6 0x75c069403383a6 0xce01980ec807f 0x3b429b85430265) (w 0x7e2019c1f10066 0x1b415581cf004a 0x3bc019826101da 0xcc00082608067)))) (q (q (q (w 0x1fc3a6403381de 0x16cc13b80a5047e 0x49c2a180b70bb6 0x94c0e98027061a) (w 0x3bc07d85e10a6e 0xcc076806d001e 0x1b41418216801f 0xcc007825108ea)) (q (w 0x10a007c21502fa 0x5d402e803d06da 0x612019c4630056 0xcc0fb87c31036) (w 0x52c16081230092 0x1b3c036824f0c32 0xce0d28003073e 0xcc0e981cf0a6d))) (q (q (w 0x3bc001839f0d9e 0xe410a81a5001e 0x74c07c403381da 0x13943f04043839e) (w 0x3ec2f085db081a 0x12741e5802101de 0x75c021825108ea 0x85401c80ed037a)) (q (w 0x11cc08d85368073 0xd441a5405188ea 0x16e22e80850646 0xe7c2ca853900a2) (w 0x14601082550e86 0x13c090862f01b5 0x1b60b281b7036a 0x54c1db82bf01d1))))) (q (q (q (q (w 0xe2c095856f0a92 0x119406180b5071a 0x1e742a6839700b6 0x18fc2b584dd00da) (w 0x1654270853d0a16 0x181c20681ad09ca 0x171404b80510bb6 0x3ec2e085b10bc2)) (q (w 0xf4c245803901de 0x8540768033001e 0xa0c1d6400f8042 0x1b6c23d86a48067) (w 0x14612580f68073 0xc6202dc05d0d79 0x7b4148406f873a 0x1d623a829080e7))) (q (q (w 0xa4203dc4790521 0x1184148407f88ba 0x2961ce8290813b 0xa8a057c1f90521) (w 0x116c14840b58892 0x30e010829c8177 0xa42069c44903f9 0x8424940db88e2)) (q (w 0x396196829081bb 0x10da074c0210959 0x8425440f18042 0x3de01084aa81e7) (w 0xa4207cc1f50521 0x7dc148411b88e6 0x4a6010843a824f 0xe82095c4eb0521)))) (q (q (q (w 0x1a7414841338892 0x57601085488297 0xa420afc0210c1d 0x1c84148416186fa) (w 0x5600a829082df 0x18420bac4490f0d 0xcf4148417b8042 0x6463c482908313)) (q (w 0xa420c9c0210d71 0x1d8c14841958d9e 0x6ce01083aa8333 0xa4202cc0590521) (w 0x84402401d803a 0xb6016829083ab 0x5620edc6a50521 0x63c14841598892))) (q (q (w 0x2060408290831f 0xa4205bc0b70521 0x1a5414840e181c2 0x7ae224829a83d3) (w 0xa42046c08d0521 0x112414241ed8cae 0x7ce144829083e3 0xa420fac0210a0d)) (q (w 0x95414841f78426 0x7f6154829083f3 0x1bda0abc1570521 0x1d2c14841ff8892) (w 0x67e0cf8290840f 0xa42104c2fd0521 0xc3c148420f862a 0x85616582908427))))))) (q (q (q (q (q (q (w 0x120b5c02102d5 0x15414840058892 0x85e195829080ab 0x59a042c0850521) (w 0x6c14840218042 0x59e26d82908037 0xa42058c0b10521 0x3c14841a7834e)) (q (w 0xe601c8290801f 0x85a037c06f0521 0x2a0ffc17f03fe 0x3ca005c1d3039e) (w 0x3ce233847705e2 0x272118c7690b85 0x2940fe424983be 0x966191807e84ab))) (q (q (w 0x120a078c56b01e1 0x17c1198141072e 0x5563f5815484c3 0x7b2074c41301d1) (w 0x119412441ed87be 0x82c03c80d28493 0x2d2069c2710196 0x6e40da855702ee)) (q (w 0x82e125813f080e 0x1e3c2c881810169 0xe020800284d3 0x6e40bf80b50aad) (w 0x1f4c0e64041836a 0x6761ba819c84d7 0x32136c2ad0561 0xab4003400d855a)))) (q (q (q (w 0x9be1568382800f 0xe1a13ac2ad0e29 0xab41d2427f855a 0xa261568406850b) (w 0xa2145c2ad0fe5 0xab40704029855a 0x2a615680a881c3 0x14a148c2ad0a35)) (q (w 0xab40cb4053855a 0x4e1568012832f 0x1c214ac2ad0581 0xab41924071855a) (w 0x85615682148537 0xe214ec2ad053d 0xab400d4039855a 0x2e156800a8037))) (q (q (w 0x1532105c2ad0415 0xbc138429f872e 0x68a017c277052e 0x7dc06541a3839e) (w 0x17320fbc0b901ca 0x4a2138c5e301de 0x30408141298626 0x4ee09e80e30276)) (q (w 0x1e0209ec28303dd 0x4f609e8537050e 0x110a019c03301c1 0x120413641ef8522) (w 0xa8e08982fe8523 0x93409c8219078d 0x294365413987c2 0xe403d81da8433))))) (q (q (q (q (w 0x76e12182a28073 0x3f4080811f0b71 0x40ed800e81fb 0x1541b2808c8203) (w 0x40ed839f0202 0x94c095405586a2 0x10c02782890372 0xe3c076818300c6)) (q (w 0xf4c02a831b0c5a 0x1561a880010162 0x1e42018299008d 0x240878177037e) (w 0x46c1368011059a 0xb7c1b3836d06e2 0x294107801501c6 0x5dc37382a0802b))) (q (q (w 0x39403f80110012 0x38c1f680610206 0x82a004c0a50466 0x454000815903d6) (w 0xffc1fc85f680c3 0x3dc1ba837305b2 0x3d418d85890abe 0xd3a03cc165072e)) (q (w 0xa92046c17b043a 0x9c4321410184e2 0x47e13884ce8237 0x1d9a095c27109a5) (w 0x9c41bc41b984e2 0x5ae138816a83b7 0x7ea079c27101e5 0x5a20afc15f0492)))) (q (q (q (w 0x9a403941eb8a12 0x1c3c17380990026 0x4fc09c81430f1a 0x4e000824f0cc2) (w 0x88208dc11f0235 0x37611e80dd089a 0x96208fc05f0381 0x4e6302851d08ca)) (q (w 0x604278805b03b9 0x71602f81c480b7 0x346024828f01a1 0x5720eec3ad0621) (w 0x83e15b820b86b2 0xa5c131421d8462 0xb0c26e84e30fd6 0x64a110c1e50592))) (q (q (w 0x22c1454193856e 0x1a40db80c9004e 0x3b4022805d007a 0x344006403d808e) (w 0x76c085400d8112 0x1a61918010808b 0x32608481070311 0x31e0458283018d)) (q (w 0x145413e80e90201 0x3da068c245046e 0x3460688203040a 0x127a074c677094d) (w 0x5a080c6770d7e 0x640af401783be 0xa1c0704019839a 0x3741a540338066)))))) (q (q (q (q (q (w 0x3762bf84dd0a72 0x862070c7bf04d9 0x42e1f080a50e26 0x81c00880e10029) (w 0xc4416f836d042a 0xf2200ac10b014a 0x5e1cb80170cd2 0x87a070c10105d5)) (q (w 0x13dc09580570166 0x1fac1128241025e 0x15e161851103ca 0x4d40a0813d0205) (w 0xad41e581288167 0x2cc02083c7037a 0x15c10d80bf02ea 0x58c15982b9064e))) (q (q (w 0xc2e0809702ba 0x6941ac80ef0b62 0x11c1da817d0002 0x14f407a856b01da) (w 0x2d202bc3d3039a 0xbac2c880a309ae 0x4fc0f88061000a 0x1642030c17d0002)) (q (w 0x1c8c005809b0212 0x2fc020829b032e 0x409f81f100c2 0xbc079406182fa) (w 0xd5417c80bf035e 0x3740ef816d06b6 0x190404b81fb0fd6 0x17442f380610462)))) (q (q (q (w 0x11c06280ed00ae 0x144407a85890592 0x15e07383d30586 0xe00180ef00c1) (w 0x34429b847f035d 0xd5c1c58751093e 0x5f404f835106a6 0x174c2d8848b07a6)) (q (w 0x81400f4061846a 0x5c097845309f2 0x5740b182b30572 0x4840a781f100c2) (w 0x27c0f287eb044a 0x16241da81a502fa 0x15c40e6853d01ea 0x122c1618511035a))) (q (q (w 0x5e07783d3012e 0xa0c06385fb04e9 0x10402180e90116 0x86c05f81750166) (w 0x5f400080ef002e 0x3b4001823100ae 0x22c3334017808e 0x19c03282eb023a)) (q (w 0x6ec1218265015a 0x594036812103aa 0x1fac1108225052e 0x13840be800103ca) (w 0x25c1618511039a 0x139c0d1401f87a6 0x5f43a880e08083 0x31c12d82ea80c3))))) (q (q (q (q (w 0x9d40ae804b0566 0x2fc020806106a2 0x5c2e8801f0436 0x5f400080030462) (w 0x15c076804707a6 0x1f412b818c8007 0x1d8414981ff0292 0x193c360805f0276)) (q (w 0x5f40bf82bd04e6 0x5e0d581d701c6 0x5f405180510511 0x8ea02bc0e30097) (w 0x4ec14d83710fb2 0x38c0be81170efa 0x75c011805680c3 0x127c1f1829080af))) (q (q (w 0x84414480a9053a 0x5f400080a704ea 0x5f4125815880cb 0x18c0c383bc80cf) (w 0xf2c041407d856e 0xadc03e83bd009e 0x834208404f83a2 0x1f6127822d093a)) (q (w 0xee42f981210796 0x5f415b831d02f6 0x93c06f40838bca 0xc740bd85f30242) (w 0x2f4188409b856e 0x28c15b817900ce 0x3b4071805700c2 0x4cc0be80010306)))) (q (q (q (w 0x76202bc3d30006 0x1f4073409f83ae 0x404f8179063a 0x5ec09080ed02fa) (w 0xc0c183d3056e 0x92c3d3407d8142 0x1c8c02080430a6e 0x48403e80bf01de)) (q (w 0xadc1dc817b0796 0x60c02380ed0732 0xf4c001817d0002 0x14c42a780570142) (w 0x1da021c1cd0592 0xb5c1b381bf0092 0x14033831105d6 0x407180610146))) (q (q (w 0x10c001813302fa 0x17ba002c0ed008e 0x5f40008083013e 0x75c02540578bda) (w 0x2fc12e80410052 0x4841e580570136 0x415b817b0772 0x3b42f683d302fa)) (q (w 0x1413d85eb008e 0xc164854f0086 0x19410580e6800b 0x401181d70dde) (w 0x14118813302fa 0x60c1e982b701da 0x35416940418006 0x10c3be821a8087)))))))) (q (q (q (q (q (q (q (w 0xb64031840902ca 0x1040bc86e10626 0xf4c099817d0002 0x73429880050462) (w 0x1112020c0030306 0x10e0eb81c10502 0xb7401a808d08a9 0x5e437083cf05b6)) (q (w 0x4b41d383cb0086 0xadc0bd83b90242 0xf4c0be800101fa 0x14f429880050462) (w 0x153c0d68571039a 0x60c1cc80ed0592 0xd602080a10006 0x39c00b864102a9))) (q (q (w 0x8c37781d700ca 0x3b4099817d0002 0x1411880970456 0xf4c00180350bd6) (w 0x7c32087ea802f 0x11c16185110ba2 0xf4c01a809701da 0x71a00fc0050462)) (q (w 0x5f40008017082a 0x5e02380030266 0x6bc318838501a5 0xf2c02185ef0062) (w 0x9ec0bd83b90242 0x2fc00b802f0bda 0x9ac191801f0436 0x17440be8001056e)))) (q (q (q (w 0x14c407a85890bd6 0x14440d6855b039a 0xc164854f0586 0xd404b80ed008e) (w 0xe002823107a6 0x1600380710b21 0x4fc12380730459 0x16fa003c00302fa)) (q (w 0xc0be825100ea 0x7e028817c802f 0xa3403d82550059 0x7b2011c0030426) (w 0x67c215827f04ea 0xa8a016c00302fa 0x7f425a402f839e 0xc6001801d00f6))) (q (q (w 0x7ca01ac1d703dd 0xce00181150066 0x41411981d70f49 0x38c1b680e50332) (w 0x400180a50072 0x49c31d404182fa 0x18d401bc10f006e 0x75c08f82950cb2)) (q (w 0x6e09f80030036 0x1e9c31a8227006d 0x5441d681cf0cb2 0x6e001813f0036) (w 0x109c01ac1610069 0xde0be80010006 0x1c3a002c3ad0009 0xdc0fc4043849e))))) (q (q (q (q (w 0x40e780430006 0x59c0b4403782fa 0x44c09a81d3061a 0x10e0be80010006) (w 0x2406786ef0099 0x74071836f06ca 0xc05280390082 0x5f404581190002)) (q (w 0x761c282128013 0x9bc0f581f70221 0x3b401481c303ae 0x4023808b0232) (w 0x61201cc00302fa 0xdd4130803d03ee 0x8a40d8840d037a 0x3b407380a102f2))) (q (q (w 0x8c0d781ad0ab6 0x46400180090072 0x11c0be808b0002 0x5c011800e8073) (w 0xc023803900de 0xe8c01181ae8073 0x4840b481bd03ae 0x3b428f85110ff2)) (q (w 0x11c32080090586 0x170c2e485d10232 0x5f400080070072 0x84078400787a6) (w 0x51c07a83cb035e 0x94424e80230bde 0x122c0378075002e 0x16d42f385c9000e)))) (q (q (q (w 0xc10080390ba2 0x1222003c04702fa 0x100c1b88367058a 0xbcc02c81bf0dce) (w 0xc052831102ee 0x26002817d0002 0x5f4000801b01d9 0x5e02380070012)) (q (w 0x5f400684230199 0x68407684b7028a 0xe1414784b70336 0x8e2006c17d0002) (w 0x70c0c2826f0172 0x3b401280490052 0x11c0be800103a2 0x3fc23580448037))) (q (q (w 0x10340d9815307a2 0xd640d885650452 0x86c07380a102f2 0x15ac2be85890ab6) (w 0x6bc00d80f5035a 0x140c583d3001a 0x6e02380070012 0x942c8829f0395)) (q (w 0x1b4090814d03c2 0xe8c076824301d6 0x6bc0f387f90b1e 0x5c00685c30c82) (w 0xb0c270851f0a22 0x16d42f385c9039a 0x2400d85ed0ba2 0xf4c0be8001034a)))))) (q (q (q (q (q (w 0x1c002818b008e 0xdfc01d83728013 0x9bc09381070176 0x1834179801305ce) (w 0x4001824f0286 0x54007400d82fa 0xc016817d0002 0x240038005008e)) (q (w 0x1e74010816a8027 0xdc03685ef028e 0x144427180ed0486 0x25c0e682c309c2) (w 0x179c2e485ed0b86 0x6bc00985d10b6a 0x122c00a800d005a 0xc00380050012))) (q (q (w 0x11c1e9817d0002 0x261c284b0800f 0x1e003804301d9 0xa140ee836d0021) (w 0x1c94006c003075a 0xc02383850426 0x5c408281b48027 0x3b40be800103a6)) (q (w 0x1fc409b81310132 0x5f40008013002b 0x75c0b8804a8027 0x16c0b840178356) (w 0x28c30c837f05c6 0x6e0be8001048e 0x49c04c80b9010d 0xc1401280c901ca)))) (q (q (q (w 0x5c00d800d039e 0x5f4000804701da 0x540018013000e 0x8c2009c17d0002) (w 0x106401a4015812e 0x5e0be80010006 0x5f400081250545 0x3400e80468037)) (q (w 0x1c009801b0006 0x12bc1fd80588037 0x14b4370401d8006 0xf4c073825f045e) (w 0xb6400b800704ba 0xdcc00e800908ca 0x2e404480cb01ca 0xc0e98171021a))) (q (q (w 0x5f400080ed061a 0x4c00d8115070a 0x6a41854021808e 0x7d428f86550186) (w 0x160c2be8015056e 0x17cc2e186410bfe 0x8418185d10bd6 0xb6400e800908ca)) (q (w 0x224065837304ee 0x39402383850172 0xc340b8825d021a 0x5c00d811503a6) (w 0xf4c0be800101da 0x260018013000e 0x39c118820f04bd 0x5e009800707a6))))) (q (q (q (q (w 0x14d4133812d0371 0xd54194806d0446 0x78c2708511037a 0xb0c17a801904d6) (w 0x5415b81fb039a 0x17cc2e1864104f2 0x17442da85c90bd6 0x4c00481af002e)) (q (w 0xf4c0be80010006 0x18041f44009800e 0xd8413a8181093a 0x4540b780a300ea) (w 0x5f412780010006 0x43c093802a8027 0x5f430c8003060a 0x340e98122802f))) (q (q (w 0x93c0008013002e 0x2400380ed02fa 0x127401f83e8801b 0x1d4128836104ea) (w 0xc0be81150162 0x5e02a822a8027 0xc0be801504be 0x34004800707a6)) (q (w 0xb5c04480aa8033 0xc34013825302e2 0x4c01782eb03a6 0x8ac02380ed06a2) (w 0x3400c85eb002a 0xf4c0be80010012 0x1ee40274009800e 0xf4c0eb829501b2)))) (q (q (q (w 0x2440bc81a7001b 0xd640e4881d0272 0xf4c0be8001038a 0x3b4001839f031e) (w 0x14f4298825f01ce 0x153c07a857d039a 0x4e00380090592 0x1e9a006c01f0019)) (q (w 0x8d430c815b0016 0x17bc33183cd0242 0x1fc0398465001a 0x63c0be80010022) (w 0xf4c15b8003073e 0xb74174811a801b 0xd541ad819300c6 0x147406b8093012a))) (q (q (w 0x179c006832304d6 0x15f42a780fd0026 0x3d416485310a7a 0x97c07d82b7039a) (w 0x241e980ed01ce 0x77c034400d800e 0x19040f381fb04d6 0x97c15b815d06b2)) (q (w 0xc00680e70462 0x1c004839f07a6 0x207431c8052801b 0x18640ad805d0016) (w 0xc1278195031e 0x162005c17d0002 0x4e00180db0062 0x204044819d01ed))))))) (q (q (q (q (w 0x2c4042819108ca 0x57413583510646 0x3c2e881e704f2 0x2c1188013035e) (w 0x97c15b80f50b12 0x3402380ed0436 0xf4c0038009073e 0x7a2003c00302fa)) (q (w 0x424082814b06de 0x3040ab40098006 0x1ac2b480090132 0x5f4000800301f2) (w 0x1b04057857a8013 0xaac40c81cf00be 0x5f4000800302e6 0x119411f80788017))) (q (q (w 0x2740d7808f04ee 0x82405b80fb01ca 0x1dfc16b8591015e 0x74c18685430c9e) (w 0x3b40058005026a 0xc02380bf0066 0x160be8001000e 0x1c004821d07a5)) (q (w 0x622006c00504be 0x2bc1048217073e 0xbac0e9830d0a86 0x3b400580e7001a) (w 0xc02380bf0066 0x140be8001000e 0x8c404b8016801b 0x1c001800907a6)))) (q (w 0x34002825f02fa 0x3941cf80108013 0x150c16b80af042e 0x2417581d3061a) (w 0x2fc0058033000a 0xc003804701da 0x17d0002 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h79 h95 h96 h97 h103 h109 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have good : Claims4 f s2082322 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1288,(R (R Z2747 u119 119) u125 125),(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z449 65),Z1515,Z3007,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),Z3543,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1065,(R u109 Z2363 109),Z3861,Z1065⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1364 u31 31) u59 59),Z2788,(R u65 Z130 65)⟩,⟨Z594,(R u34 (R u1 Z1668 1) 34),(R (R Z3122 u123 123) u128 128),Z594⟩,⟨Z917,(R (R Z2059 u103 103) u112 112),Z3620,Z917⟩,⟨(R u82 Z1121 82),(R Z2538 u97 97),(R Z3903 u96 96),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1403,(R (R Z2907 u119 119) u128 128),(R u65 Z239 65)⟩,⟨(R u109 Z663 109),(R u34 Z1802 34),(R u63 Z3268 63),(R u109 Z663 109)⟩,⟨Z962,(R u98 Z2157 98),Z3745,Z962⟩,⟨Z1187,Z2624,(R Z4035 u96 96),Z1187⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1464,(R (R Z2961 u123 123) u125 125),(R (R Z348 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z780 15) 16),(R u109 Z1887 109),Z3337,(R u16 (R u15 Z780 15) 16)⟩,⟨(R u82 Z1011 82),Z2269,Z3808,(R u82 Z1011 82)⟩,⟨Z1236,Z2682,(R Z4078 u96 96),Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1319 82),(R (R Z2752 u119 119) u125 125),(R u65 Z28 65)⟩,⟨Z486,Z1535,Z3017,Z486⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3574,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1074,Z2375,Z3873,Z1074⟩⟩,⟨⟨Z185,Z1370,Z2795,Z185⟩,⟨(R Z616 u80 80),(R u98 Z1737 98),(R Z3199 u61 61),(R Z616 u80 80)⟩,⟨Z935,(R Z2089 u45 45),Z3639,Z935⟩,⟨Z1135,(R u34 (R u18 Z2560 18) 34),(R Z3931 u112 112),Z1135⟩⟩,⟨⟨Z287,Z1424,Z2912,Z287⟩,⟨(R Z719 u80 80),(R u98 Z1826 98),(R u63 Z3272 63),(R Z719 u80 80)⟩,⟨Z967,(R (R Z2191 u47 47) u59 59),Z3763,Z967⟩,⟨Z1200,(R (R Z2646 u119 119) u123 123),(R Z4056 u112 112),Z1200⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z1473 u31 31) u61 61),Z2969,(R Z400 u80 80)⟩,⟨(R u16 (R u15 Z784 15) 16),(R u34 Z1906 34),Z3462,(R u16 (R u15 Z784 15) 16)⟩,⟨Z1027,(R u111 (R u109 Z2306 109) 111),Z3823,Z1027⟩,⟨Z1262,Z2696,(R Z4134 u112 112),Z1262⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1329 82),Z2768,Z88⟩,⟨Z512,(R Z1548 u96 96),(R Z3093 u59 59),Z512⟩,⟨(R u82 Z903 82),(R u39 Z2016 39),Z3579,(R u82 Z903 82)⟩,⟨(R u82 Z1103 82),(R u16 Z2454 16),Z3881,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1392 u95 95) u123 123),Z2805,(R u65 Z221 65)⟩,⟨(R u15 Z630 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3224 u125 125) u128 128),(R u15 Z630 15)⟩,⟨Z948,Z2117,Z3686,Z948⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 (R u82 Z2586 82) 98),(R Z3987 u96 96),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1436,(R (R Z2933 u59 59) u61 61),(R u39 (R u15 Z309 15) 39)⟩,⟨(R Z723 u80 80),(R u98 Z1836 98),Z3318,(R Z723 u80 80)⟩,⟨(R u18 Z974 18),Z2223,Z3789,(R u18 Z974 18)⟩,⟨Z1212,Z2664,(R (R Z4070 u96 96) u112 112),Z1212⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1496 u95 95) u125 125),Z2992,(R u1 Z423 1)⟩,⟨(R u16 Z790 16),(R u34 Z1922 34),Z3489,(R u16 Z790 16)⟩,⟨Z1039,(R u111 (R u109 Z2317 109) 111),Z3835,Z1039⟩,⟨Z1268,Z2710,(R Z4138 u112 112),Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1341,Z2781,(R u65 Z126 65)⟩,⟨Z541,(R u16 Z1620 16),Z3117,Z541⟩,⟨(R u82 Z910 82),Z2037,Z3596,(R u82 Z910 82)⟩,⟨(R u82 Z1113 82),Z2499,Z3885,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1397,(R Z2883 u55 55),(R u65 Z232 65)⟩,⟨(R u109 Z651 109),(R u39 Z1764 39),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u109 Z651 109)⟩,⟨Z952,(R u34 Z2134 34),Z3719,Z952⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2615 u55 55) u59 59),Z4005,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z317 15),(R Z1446 u96 96),Z2948,(R u15 Z317 15)⟩,⟨(R u15 Z735 15),Z1852,Z3327,(R u15 Z735 15)⟩,⟨(R u82 Z999 82),Z2229,Z3801,(R u82 Z999 82)⟩,⟨Z1224,Z2678,(R Z4074 u96 96),Z1224⟩⟩,⟨⟨(R u65 Z440 65),Z1504,Z2998,(R u65 Z440 65)⟩,⟨(R u16 Z796 16),(R u98 Z1942 98),Z3503,(R u16 Z796 16)⟩,⟨Z1057,Z2343,Z3849,Z1057⟩,⟨Z1280,(R (R Z2726 u55 55) u61 61),Z4163,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1299 18),(R (R Z2748 u119 119) u125 125),(R u65 Z24 65)⟩,⟨(R u65 Z450 65),Z1532,Z3012,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1959 39),Z3545,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1069,(R u109 Z2364 109),Z3864,Z1069⟩⟩,⟨⟨Z139,(R (R Z1366 u31 31) u59 59),Z2789,Z139⟩,⟨Z595,(R u34 (R u1 Z1669 1) 34),Z3177,Z595⟩,⟨Z922,Z2064,Z3632,Z922⟩,⟨Z1126,(R Z2539 u97 97),(R Z3909 u112 112),Z1126⟩⟩,⟨⟨Z244,Z1407,(R (R Z2909 u119 119) u128 128),Z244⟩,⟨(R u109 Z664 109),(R u34 Z1810 34),(R u63 Z3269 63),(R u109 Z664 109)⟩,⟨Z963,(R u98 Z2158 98),Z3756,Z963⟩,⟨Z1189,(R (R Z2641 u119 119) u123 123),(R Z4041 u112 112),Z1189⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1469 u31 31) u61 61),(R (R Z2964 u123 123) u125 125),(R (R Z350 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z781 15) 16),(R u109 Z1898 109),Z3339,(R u16 (R u15 Z781 15) 16)⟩,⟨(R u82 Z1012 82),(R (R Z2271 u107 107) u112 112),Z3809,(R u82 Z1012 82)⟩,⟨Z1247,Z2690,(R Z4085 u112 112),Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1322 82),Z2753,(R u65 Z29 65)⟩,⟨Z497,Z1536,Z3071,Z497⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3575,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1076,(R u16 Z2448 16),Z3874,Z1076⟩⟩,⟨⟨Z194,Z1381,Z2799,Z194⟩,⟨(R Z617 u80 80),(R u98 Z1739 98),(R Z3200 u61 61),(R Z617 u80 80)⟩,⟨Z936,(R u109 Z2096 109),Z3641,Z936⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 (R u18 Z2561 18) 34),(R Z3946 u96 96),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z288,Z1428,Z2921,Z288⟩,⟨(R Z720 u80 80),(R u98 Z1827 98),(R u63 Z3273 63),(R Z720 u80 80)⟩,⟨Z970,(R (R Z2193 u47 47) u59 59),Z3765,Z970⟩,⟨Z1205,Z2647,Z4063,Z1205⟩⟩,⟨⟨(R Z403 u80 80),Z1478,Z2978,(R Z403 u80 80)⟩,⟨(R u16 (R u15 Z785 15) 16),(R u34 Z1911 34),Z3465,(R u16 (R u15 Z785 15) 16)⟩,⟨Z1032,(R u109 Z2307 109),Z3826,Z1032⟩,⟨Z1264,Z2697,(R Z4135 u112 112),Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1332 82),Z2773,(R u65 Z117 65)⟩,⟨(R u15 Z525 15),(R Z1552 u96 96),(R Z3094 u59 59),(R u15 Z525 15)⟩,⟨(R u82 Z906 82),(R u39 Z2019 39),Z3582,(R u82 Z906 82)⟩,⟨(R u82 Z1107 82),(R u16 Z2455 16),Z3882,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1393 u95 95) u123 123),Z2859,(R u65 Z225 65)⟩,⟨(R u15 Z632 15),Z1746,(R (R Z3225 u125 125) u128 128),(R u15 Z632 15)⟩,⟨Z949,(R u34 Z2119 34),Z3691,Z949⟩,⟨Z1161,(R u98 (R u82 Z2587 82) 98),(R Z3988 u96 96),Z1161⟩⟩,⟨⟨(R u39 Z310 39),Z1440,(R (R Z2934 u59 59) u61 61),(R u39 Z310 39)⟩,⟨(R u16 (R u15 Z725 15) 16),(R u98 Z1837 98),Z3319,(R u16 (R u15 Z725 15) 16)⟩,⟨(R u18 Z983 18),Z2224,Z3791,(R u18 Z983 18)⟩,⟨Z1214,Z2670,(R Z4071 u96 96),Z1214⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1497 u95 95) u125 125),Z2994,(R u1 Z424 1)⟩,⟨(R u16 Z791 16),(R u98 Z1932 98),Z3495,(R u16 Z791 16)⟩,⟨Z1051,(R (R u109 Z2327 109) u125 125),Z3837,Z1051⟩,⟨Z1273,Z2719,(R Z4139 u112 112),Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1343,Z2782,(R u65 Z127 65)⟩,⟨Z546,(R u16 Z1623 16),(R (R Z3118 u123 123) u128 128),Z546⟩,⟨(R u82 Z912 82),Z2053,Z3613,(R u82 Z912 82)⟩,⟨(R u82 Z1115 82),Z2511,Z3886,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1399,(R Z2884 u55 55),(R u65 Z233 65)⟩,⟨Z652,(R (R (R Z1793 u97 97) u103 103) u107 107),(R u63 Z3265 63),Z652⟩,⟨Z953,(R u98 Z2145 98),Z3721,Z953⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2616 u55 55) u59 59),Z4006,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1447,Z2958,(R u39 (R u15 Z320 15) 39)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u39 Z1855 39),Z3328,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u82 Z1000 82),Z2231,Z3803,(R u82 Z1000 82)⟩,⟨Z1227,Z2679,(R Z4075 u96 96),Z1227⟩⟩,⟨⟨(R u65 Z443 65),Z1507,Z3001,(R u65 Z443 65)⟩,⟨(R u16 Z797 16),(R u98 Z1943 98),Z3536,(R u16 Z797 16)⟩,⟨Z1058,(R Z2351 u45 45),Z3854,Z1058⟩,⟨Z1282,Z2732,Z4167,Z1282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1303 18),(R (R Z2750 u119 119) u125 125),(R u65 Z25 65)⟩,⟨(R u65 Z452 65),Z1533,Z3015,(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3546,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1070,(R u109 Z2365 109),Z3866,Z1070⟩⟩,⟨⟨Z172,(R (R Z1367 u31 31) u59 59),Z2793,Z172⟩,⟨(R Z612 u80 80),(R u34 (R Z1729 u2 2) 34),Z3197,(R Z612 u80 80)⟩,⟨Z924,Z2067,Z3635,Z924⟩,⟨Z1129,(R u34 (R u18 Z2551 18) 34),Z3918,Z1129⟩⟩,⟨⟨Z275,Z1420,(R (R Z2910 u119 119) u128 128),Z275⟩,⟨Z671,(R u34 Z1811 34),(R u63 Z3270 63),Z671⟩,⟨Z964,(R u98 Z2163 98),Z3758,Z964⟩,⟨Z1191,(R (R Z2642 u119 119) u123 123),(R Z4050 u96 96),Z1191⟩⟩,⟨⟨Z382,(R (R Z1470 u31 31) u61 61),Z2965,Z382⟩,⟨(R u16 (R u15 Z782 15) 16),(R (R Z1901 u97 97) u103 103),Z3341,(R u16 (R u15 Z782 15) 16)⟩,⟨Z1023,(R u111 (R u109 Z2303 109) 111),Z3816,Z1023⟩,⟨Z1248,Z2691,(R (R Z4115 u107 107) u112 112),Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1323 82),Z2755,(R u65 Z31 65)⟩,⟨Z498,Z1545,Z3085,Z498⟩,⟨(R u82 Z901 82),Z2011,Z3577,(R u82 Z901 82)⟩,⟨(R u18 Z1087 18),(R u16 Z2450 16),Z3875,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1389 u95 95) u123 123),Z2802,(R u1 Z211 1)⟩,⟨Z618,(R u98 Z1740 98),(R Z3201 u61 61),Z618⟩,⟨Z937,(R u109 Z2109 109),Z3680,Z937⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 (R u82 Z2577 82) 98),(R Z3952 u112 112),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z296 u66 66),Z1429,Z2922,(R Z296 u66 66)⟩,⟨(R Z721 u80 80),(R u98 Z1828 98),(R u63 Z3274 63),(R Z721 u80 80)⟩,⟨(R u18 Z971 18),(R (R Z2195 u47 47) u59 59),Z3774,(R u18 Z971 18)⟩,⟨Z1208,Z2652,(R Z4065 u96 96),Z1208⟩⟩,⟨⟨(R Z404 u80 80),Z1490,Z2989,(R Z404 u80 80)⟩,⟨(R u16 (R u15 Z786 15) 16),(R u34 Z1916 34),Z3467,(R u16 (R u15 Z786 15) 16)⟩,⟨Z1037,(R u111 (R u109 Z2313 109) 111),Z3829,Z1037⟩,⟨Z1265,Z2699,(R Z4136 u112 112),Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1334 82),Z2776,(R u65 Z118 65)⟩,⟨(R u15 Z530 15),Z1617,(R Z3096 u59 59),(R u15 Z530 15)⟩,⟨(R u82 Z907 82),(R u39 Z2020 39),Z3585,(R u82 Z907 82)⟩,⟨(R u82 Z1108 82),(R Z2456 u47 47),Z3883,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1394,(R Z2880 u55 55),(R u65 Z226 65)⟩,⟨(R Z643 u45 45),(R u39 Z1751 39),(R (R Z3226 u125 125) u128 128),(R Z643 u45 45)⟩,⟨Z950,(R u34 Z2125 34),Z3706,Z950⟩,⟨(R (R Z1177 u95 95) u119 119),Z2594,(R Z3999 u112 112),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z314 15),(R Z1441 u96 96),(R (R Z2938 u59 59) u61 61),(R u15 Z314 15)⟩,⟨(R u16 (R u15 Z726 15) 16),(R u98 Z1839 98),Z3321,(R u16 (R u15 Z726 15) 16)⟩,⟨(R u82 Z997 82),Z2226,Z3799,(R u82 Z997 82)⟩,⟨Z1215,Z2671,(R Z4072 u96 96),Z1215⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1499 u95 95) u125 125),Z2995,(R u65 Z434 65)⟩,⟨(R u16 Z794 16),(R u98 Z1936 98),Z3496,(R u16 Z794 16)⟩,⟨Z1052,Z2329,Z3841,Z1052⟩,⟨Z1274,(R (R Z2721 u55 55) u61 61),(R Z4140 u112 112),Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1355,Z2783,(R u65 Z128 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R Z1628 u31 31),(R (R Z3119 u123 123) u128 128),(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z914 82),Z2056,Z3614,(R u82 Z914 82)⟩,⟨(R u82 Z1119 82),Z2525,Z3895,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1401,Z2897,(R u65 Z237 65)⟩,⟨(R u109 Z653 109),(R (R (R Z1794 u97 97) u103 103) u107 107),(R u63 Z3266 63),(R u109 Z653 109)⟩,⟨Z960,(R u98 Z2151 98),Z3722,Z960⟩,⟨Z1182,(R (R Z2619 u55 55) u59 59),(R Z4019 u96 96),Z1182⟩⟩,⟨⟨Z329,Z1453,(R (R Z2959 u123 123) u125 125),Z329⟩,⟨(R u16 (R u15 Z778 15) 16),(R u39 Z1868 39),Z3333,(R u16 (R u15 Z778 15) 16)⟩,⟨(R u82 Z1007 82),Z2233,Z3805,(R u82 Z1007 82)⟩,⟨(R Z1234 u96 96),Z2680,(R Z4076 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨(R u65 Z446 65),Z1509,Z3003,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),Z3540,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1063,(R u109 Z2361 109),Z3858,Z1063⟩,⟨Z1285,Z2736,Z1285,Z1285⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1316 82),(R Z2751 u125 125),(R u65 Z26 65)⟩,⟨Z455,Z1534,Z3016,Z455⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3572,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1072,Z2374,Z3868,Z1072⟩⟩,⟨⟨Z184,Z1369,Z2794,Z184⟩,⟨(R Z614 u80 80),(R u98 Z1735 98),(R Z3198 u61 61),(R Z614 u80 80)⟩,⟨Z934,Z2080,Z3637,Z934⟩,⟨Z1130,(R u34 (R u18 Z2557 18) 34),(R Z3925 u96 96),Z1130⟩⟩,⟨⟨Z282,Z1423,(R Z2911 u128 128),Z282⟩,⟨(R Z718 u80 80),(R u34 Z1813 34),(R u63 Z3271 63),(R Z718 u80 80)⟩,⟨Z966,Z2179,Z3762,Z966⟩,⟨Z1197,(R (R Z2645 u119 119) u123 123),(R Z4054 u107 107),Z1197⟩⟩,⟨⟨Z385,(R (R Z1471 u31 31) u61 61),Z2966,Z385⟩,⟨(R u16 (R u15 Z783 15) 16),Z1905,Z3445,(R u16 (R u15 Z783 15) 16)⟩,⟨Z1025,(R u111 (R u109 Z2304 109) 111),Z3817,Z1025⟩,⟨Z1251,Z2693,(R Z4133 u112 112),Z1251⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1325 82),Z2762,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z510 u66 66),Z1546,(R Z3092 u59 59),(R Z510 u66 66)⟩,⟨(R u82 Z902 82),(R u39 Z2013 39),Z3578,(R u82 Z902 82)⟩,⟨(R u18 Z1094 18),(R u16 Z2453 16),Z3880,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1390 u95 95) u123 123),Z2804,(R u1 Z212 1)⟩,⟨(R u15 Z621 15),(R u98 Z1742 98),Z3221,(R u15 Z621 15)⟩,⟨Z940,(R (R Z2114 u97 97) u107 107),Z3684,Z940⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 (R u82 Z2583 82) 98),Z3957,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z300,Z1430,Z2932,Z300⟩,⟨Z722,(R u98 Z1829 98),Z3317,Z722⟩,⟨(R u18 Z972 18),(R (R Z2196 u47 47) u59 59),Z3787,(R u18 Z972 18)⟩,⟨Z1211,Z2653,(R (R Z4068 u96 96) u107 107),Z1211⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z1495 u95 95) u125 125),Z2991,(R Z405 u80 80)⟩,⟨(R u16 (R u15 Z787 15) 16),(R u34 Z1917 34),Z3488,(R u16 (R u15 Z787 15) 16)⟩,⟨Z1038,(R u111 (R u109 Z2315 109) 111),Z3830,Z1038⟩,⟨Z1267,Z2700,(R Z4137 u112 112),Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1337,Z2779,(R u65 Z125 65)⟩,⟨(R u15 Z531 15),(R u16 Z1618 16),Z3112,(R u15 Z531 15)⟩,⟨(R u82 Z909 82),(R u39 Z2021 39),Z3591,(R u82 Z909 82)⟩,⟨(R u82 Z1109 82),Z2488,Z3884,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1395,(R Z2881 u55 55),(R u65 Z231 65)⟩,⟨Z650,(R u39 Z1763 39),(R (R Z3227 u125 125) u128 128),Z650⟩,⟨Z951,(R u34 Z2128 34),Z3716,Z951⟩,⟨(R (R Z1179 u95 95) u119 119),Z2597,(R Z4000 u112 112),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z1442 u96 96),Z2947,(R u39 (R u15 Z315 15) 39)⟩,⟨(R u16 (R u15 Z729 15) 16),(R u98 Z1841 98),Z3325,(R u16 (R u15 Z729 15) 16)⟩,⟨(R u82 Z998 82),Z2228,Z3800,(R u82 Z998 82)⟩,⟨Z1218,Z2673,(R Z4073 u96 96),Z1218⟩⟩,⟨⟨(R u65 Z437 65),Z1500,Z2997,(R u65 Z437 65)⟩,⟨(R u16 Z795 16),(R u98 Z1937 98),Z3500,(R u16 Z795 16)⟩,⟨Z1053,Z2341,Z3848,Z1053⟩,⟨Z1277,(R (R Z2722 u55 55) u61 61),Z4158,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1363 u31 31) u59 59),Z2787,(R u65 Z129 65)⟩,⟨Z565,(R u34 (R u1 Z1663 1) 34),(R (R Z3120 u123 123) u128 128),Z565⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2058 u103 103) u112 112),Z3619,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1120 82),(R Z2537 u97 97),Z3896,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1402,(R (R Z2906 u119 119) u128 128),(R u65 Z238 65)⟩,⟨(R u109 Z654 109),(R u34 Z1800 34),(R u63 Z3267 63),(R u109 Z654 109)⟩,⟨Z961,(R u98 Z2154 98),Z3724,Z961⟩,⟨Z1184,(R (R Z2620 u55 55) u59 59),(R Z4025 u112 112),Z1184⟩⟩,⟨⟨Z332,Z1455,(R (R Z2960 u123 123) u125 125),Z332⟩,⟨(R u16 (R u15 Z779 15) 16),(R u109 Z1886 109),Z3335,(R u16 (R u15 Z779 15) 16)⟩,⟨(R u82 Z1009 82),Z2265,Z3806,(R u82 Z1009 82)⟩,⟨Z1235,Z2681,(R Z4077 u96 96),Z1235⟩⟩,⟨⟨(R u65 Z447 65),Z1510,Z3004,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),Z3542,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1064,(R u109 Z2362 109),Z3860,Z1064⟩,⟨Z1286,Z2745,Z1286,Z1286⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
