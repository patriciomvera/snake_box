import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2076223 : Store4 := (node (node (node (node (node (lf 286731) (lf 63225878470707) (lf 1859683) (lf 136349643374616)) (node (lf 11745239183) (lf 1548349) (lf 132507057873101) (lf 128655075131446)) (node (lf 7969714099905612644488) (lf 7315497035) (lf 136905641107641) (lf 7969714099905612644488)) (node (lf 100617059360903) (lf 14832836821) (lf 3211591) (lf 100617059360903))) (node (node (lf 10134560903) (lf 4094107701) (lf 57181517660230) (lf 138548935098396)) (node (lf 1812111379) (lf 16912982172) (lf 132506990739632) (lf 704579)) (node (lf 50031738707979) (lf 1712327) (lf 139104597409980) (lf 50031738707979)) (node (lf 58827831877675) (lf 53332287348809) (lf 3162467) (lf 58827831877675))) (node (node (lf 1812062219) (lf 101167352135830) (lf 13282196226605860028488) (lf 11677319203)) (node (lf 86321931657363) (lf 56630687899719) (lf 134156727894226) (lf 16912449622)) (node (lf 6936696433977169445004) (lf 14027432081) (lf 3162391) (lf 6936696433977169445004)) (node (lf 4094042157) (lf 51133398278171) (lf 85771570872336) (lf 4094042157))) (node (node (lf 112710479093899) (lf 1531963) (lf 130307900334251) (lf 11677679662)) (node (lf 47832446984199) (lf 15638012103) (lf 139104933028083) (lf 15704342629)) (node (lf 417827) (lf 102158438020455122562727954) (lf 3244331) (lf 417827)) (node (lf 96218677297294) (lf 68725987057741) (lf 138548129792016) (lf 96218677297294)))) (node (node (node (lf 1204359) (lf 92487031319405306755432466) (lf 106994141370980030466244642) (lf 95667980976156)) (node (lf 44533509398543) (lf 8389107771) (lf 138554371817676) (lf 138550679928886)) (node (lf 7969822190145161560200) (lf 6241755149) (lf 136904768684216) (lf 7969822190145161560200)) (node (lf 1515687) (lf 14832803989) (lf 3342667) (lf 1515687))) (node (node (lf 13355835527) (lf 1499191) (lf 128108608643271) (lf 12482723870)) (node (lf 3422773267) (lf 491568) (lf 1085497268139327664) (lf 16107044931)) (node (lf 102814874558603) (lf 1663119) (lf 3162371) (lf 102814874558603)) (node (lf 58827831861259) (lf 66526426882073) (lf 3309929) (lf 58827831861259))) (node (node (lf 5033385995) (lf 3825655861) (lf 16712016103) (lf 737315)) (node (lf 1237015) (lf 13490512007) (lf 133605831098546) (lf 15704342618)) (node (lf 8117414155484147122316) (lf 132505178579089) (lf 3326235) (lf 8117414155484147122316)) (node (lf 26941189349415) (lf 50583642390554) (lf 100065222246416) (lf 26941189349415))) (node (node (lf 1171471) (lf 32439015923739) (lf 129758144512170) (lf 128654538260526)) (node (lf 83573018345606) (lf 8560262142083443769480) (lf 136355885498580) (lf 16912449637)) (node (lf 30239724199943) (lf 1744981) (lf 3211577) (lf 30239724199943)) (node (lf 7583703087) (lf 105181121517887267174711324) (lf 95667712540696) (lf 7583703087)))) (node (node (node (lf 1006706695) (lf 133603213598867) (lf 16242262243) (lf 10469687324)) (node (lf 79724190736521) (lf 4094009373) (lf 62129722499121) (lf 12483035194)) (node (lf 50029859676187) (lf 14832771277) (lf 68727329235005) (lf 50029859676187)) (node (lf 1450121) (lf 47834326425623) (lf 3162451) (lf 1450121))) (node (node (lf 7305658333200028598407) (lf 30239992635415) (lf 127558852591782) (lf 786462)) (node (lf 14161191059) (lf 680003) (lf 63779392733266) (lf 737366)) (node (lf 88521223397525) (lf 62128917192781) (lf 3260675) (lf 88521223397525)) (node (lf 129205167055019) (lf 53332287234073) (lf 3342701) (lf 129205167055019))) (node (node (lf 13624254603) (lf 3825639449) (lf 16712016073) (lf 16107044899)) (node (lf 47830433718279) (lf 5436416071) (lf 66528306159669) (lf 16912449626)) (node (lf 2080587790) (lf 50033618231379) (lf 3260709) (lf 2080587790)) (node (lf 26391433527334) (lf 53332555817037) (lf 9664413712) (lf 26391433527334))) (node (node (lf 25840603750411) (lf 32438948806682) (lf 68727060930667) (lf 138550143057966)) (node (lf 1253401) (lf 12175256454401242972170) (lf 66528306077753) (lf 133056611369066)) (node (lf 10846928735012479320070) (lf 6241853525) (lf 3277117) (lf 10846928735012479320070)) (node (lf 11879702673) (lf 121510263619740) (lf 10201251864) (lf 11879702673)))) (node (node (node (lf 4764852231) (lf 133053390676114) (lf 958565) (lf 128653330300956)) (node (lf 7674638247921714299016) (lf 139100906021021) (lf 62129655382064) (lf 131953878499386)) (node (lf 32437673615371) (lf 15906480269) (lf 68726725247036) (lf 32437673615371)) (node (lf 1044936280432230536) (lf 47834259308566) (lf 3211609) (lf 1044936280432230536))) (node (node (lf 10268844169) (lf 30239925518358) (lf 62129454243913) (lf 16107044894)) (node (lf 12013756563) (lf 1745097) (lf 134706483716307) (lf 15704342614)) (node (lf 103914386186389) (lf 53331750363153) (lf 3293449) (lf 103914386186389)) (node (lf 128654538793098) (lf 136903761928345) (lf 3252619) (lf 128654538793098))) (node (node (lf 13624369291) (lf 12416639129) (lf 59380809351210) (lf 100067235512366)) (node (lf 47832446984211) (lf 7047094345) (lf 68727597867061) (lf 16107044960)) (node (lf 10805805200) (lf 50033618214931) (lf 3211559) (lf 10805805200)) (node (lf 96218744414351) (lf 68725718605901) (lf 128652524994576) (lf 96218744414351))) (node (node (lf 96216999387275) (lf 103366643826858) (lf 110016382146554406048989228) (lf 12214550582)) (node (lf 119307817394327) (lf 15772246155) (lf 66528238960696) (lf 138554572243056)) (node (lf 15503581351) (lf 14564368595) (lf 3227973) (lf 15503581351)) (node (lf 32439284441139) (lf 53332488683600) (lf 126454038577176) (lf 32439284441139))))) (node (node (node (node (lf 286739) (lf 63225878437907) (lf 63229100089443) (lf 138548666662936)) (node (lf 11745222795) (lf 4094124085) (lf 139104127639757) (lf 131953610063926)) (node (lf 7969822190145161576596) (lf 6241787981) (lf 136905574121688) (lf 7969822190145161576596)) (node (lf 127005875364007) (lf 16443449557) (lf 3342663) (lf 127005875364007))) (node (node (lf 11208302727) (lf 7852204085) (lf 57181517660198) (lf 286750)) (node (lf 1812127763) (lf 4094107697) (lf 1085497268139327664) (lf 737347)) (node (lf 85232590831888008332066826) (lf 1712271) (lf 139104597278908) (lf 85232590831888008332066826)) (node (lf 32438747488267) (lf 66526963769431) (lf 3309923) (lf 32438747488267))) (node (node (lf 2885804043) (lf 101167352037526) (lf 136905372803303) (lf 12214255651)) (node (lf 117108525703317) (lf 56630687883271) (lf 134156727894194) (lf 786522)) (node (lf 8117288054694580748428) (lf 16174948553) (lf 3293463) (lf 8117288054694580748428)) (node (lf 7315267629) (lf 51133398212635) (lf 9663922192) (lf 7315267629))) (node (node (lf 112710479126669) (lf 33539064487979) (lf 130307900137643) (lf 11677728814)) (node (lf 84023517438318590189256710) (lf 14564335817) (lf 136905641320661) (lf 16107044965)) (node (lf 811043) (lf 133604958691475) (lf 3162419) (lf 811043)) (node (lf 1450033) (lf 53332555702301) (lf 85772107743256) (lf 1450033)))) (node (node (node (lf 1204363) (lf 102816619585683) (lf 133606435250403) (lf 100066027552796)) (node (lf 216182128902242312) (lf 68723570860061) (lf 138554573168844) (lf 12482797626)) (node (lf 1269787) (lf 14832738507) (lf 1121530463204868280) (lf 1269787)) (node (lf 1368201) (lf 16443416725) (lf 3178833) (lf 1368201))) (node (node (lf 11208417415) (lf 31339772796967) (lf 127008828350631) (lf 548894)) (node (lf 5570256915) (lf 458800) (lf 1990771) (lf 16241279043)) (node (lf 85772310036618) (lf 1630351) (lf 3187075) (lf 85772310036618)) (node (lf 90067113590792198824411146) (lf 66526963769429) (lf 3342697) (lf 90067113590792198824411146))) (node (node (lf 5033517067) (lf 3825655833) (lf 136905372803273) (lf 786467)) (node (lf 17044108140563) (lf 15503777927) (lf 2007157) (lf 16107044954)) (node (lf 8117414157133615890572) (lf 132505178546321) (lf 3178789) (lf 8117414157133615890572)) (node (lf 26941189349391) (lf 50033282596890) (lf 102264245534736) (lf 26941189349391))) (node (node (lf 17043571204107) (lf 32989308665898) (lf 129758144315562) (lf 131953073193006)) (node (lf 100065759912082) (lf 1663051) (lf 138554908754132) (lf 131956831289446)) (node (lf 56628540203047) (lf 5973385299) (lf 3277113) (lf 56628540203047)) (node (lf 3288702993) (lf 139103053717661) (lf 100065759117336) (lf 3288702993)))) (node (node (node (lf 4764803079) (lf 102266796662930) (lf 827491) (lf 10469720092)) (node (lf 88520417992841) (lf 8389107757) (lf 62129454063665) (lf 12483076154)) (node (lf 50031738724379) (lf 15906513101) (lf 68727262249052) (lf 50031738724379)) (node (lf 1908913) (lf 48384350765126) (lf 3277139) (lf 1908913))) (node (node (lf 1188989885655097350) (lf 30790016974886) (lf 127008761233574) (lf 827422)) (node (lf 10403111059) (lf 811075) (lf 63779392733234) (lf 786518)) (node (lf 103914654638235) (lf 53331750395921) (lf 3293443) (lf 103914654638235)) (node (lf 129204361715851) (lf 66526963769369) (lf 3285391) (lf 129204361715851))) (node (node (lf 10403045515) (lf 8120639541) (lf 1925227) (lf 16241279011)) (node (lf 47832447000599) (lf 5973286983) (lf 68727329415253) (lf 827488)) (node (lf 2080555022) (lf 63227757764691) (lf 3309861) (lf 2080555022)) (node (lf 26391433527310) (lf 68725987057755) (lf 9664462864) (lf 26391433527310))) (node (node (lf 25840603750407) (lf 103916399648939) (lf 68726792478797) (lf 102266795671606)) (node (lf 396347555212083220) (lf 12175328511995280900106) (lf 66528305946681) (lf 136355146301546)) (node (lf 10847144912192639614982) (lf 7852466261) (lf 3350935) (lf 10847144912192639614982)) (node (lf 16174686383) (lf 138553297895580) (lf 10201284632) (lf 16174686383)))) (node (node (node (lf 2617434119) (lf 3825639475) (lf 1892455) (lf 131951865233436)) (node (lf 7674638256168252850316) (lf 12685099164) (lf 62129386946608) (lf 133053390143546)) (node (lf 50029859659787) (lf 14027415751) (lf 139104664527069) (lf 50029859659787)) (node (lf 1400875) (lf 1777753) (lf 3244381) (lf 1400875))) (node (node (lf 13490135177) (lf 101717107957911) (lf 66527500755017) (lf 16241279006)) (node (lf 14161240211) (lf 1745101) (lf 134706483716275) (lf 16107044950)) (node (lf 103914386186381) (lf 62128917192721) (lf 3211535) (lf 103914386186381)) (node (lf 128655344099466) (lf 136354006204616) (lf 3187075) (lf 128655344099466))) (node (node (lf 13624500363) (lf 16711622839) (lf 59380809154602) (lf 102266258800686)) (node (lf 30238650327047) (lf 5436416009) (lf 112434528969722038816768052) (lf 16241279072)) (node (lf 10805772432) (lf 63227757748243) (lf 3309863) (lf 10805772432)) (node (lf 96768768688294) (lf 68725718605853) (lf 131951059927056) (lf 96768768688294))) (node (node (lf 9731956875) (lf 103366643826842) (lf 110016824868412175078228012) (lf 12214599734)) (node (lf 119307817394325) (lf 128656552321162) (lf 66528238829624) (lf 136355683172466)) (node (lf 12282290311) (lf 14832804051) (lf 3293509) (lf 12282290311)) (node (lf 63225610018867) (lf 6510313560) (lf 128653061865496) (lf 63225610018867))))) (node (node (node (node (lf 9518817198302440800262) (lf 92484965266054652776169490) (lf 106993846205060452603936802) (lf 10469228572)) (node (lf 11745222791) (lf 4094124077) (lf 139104396091597) (lf 133053121708086)) (node (lf 7969822186296669536392) (lf 7315529805) (lf 136905574121656) (lf 7969822186296669536392)) (node (lf 127005875298439) (lf 14564368533) (lf 3162443) (lf 127005875298439))) (node (node (lf 10134610055) (lf 4094074901) (lf 57181517430822) (lf 11677319198)) (node (lf 3422740499) (lf 4026990640) (lf 132506990543024) (lf 786499)) (node (lf 85232590957988797898440714) (lf 1663175) (lf 139104060407996) (lf 85232590957988797898440714)) (node (lf 58827831894059) (lf 53332287348761) (lf 3342691) (lf 58827831894059))) (node (node (lf 5033287691) (lf 100617260679318) (lf 16175145191) (lf 12482723875)) (node (lf 116558434312338) (lf 12027736542807803314182) (lf 134156727763122) (lf 827482)) (node (lf 8117414157133615939732) (lf 14027399313) (lf 3162395) (lf 8117414157133615939732)) (node (lf 7315365933) (lf 50583642456138) (lf 9663963152) (lf 7315365933))) (node (node (lf 112159850864778) (lf 33539064487963) (lf 129207851638955) (lf 11677769774)) (node (lf 100615582834835) (lf 15638077641) (lf 139104664576213) (lf 16241279077)) (node (lf 1315106070263595042) (lf 14228807826) (lf 3277107) (lf 1315106070263595042)) (node (lf 3288719405) (lf 68725987057693) (lf 10200793112) (lf 3288719405)))) (node (node (node (lf 9799024774) (lf 133603213631667) (lf 15705358563) (lf 102265050841116)) (node (lf 360314359609671692) (lf 4094074909) (lf 1974385) (lf 12482953274)) (node (lf 17044376608787) (lf 15906480331) (lf 2072701) (lf 17044376608787)) (node (lf 1908903) (lf 48934106587207) (lf 3211601) (lf 1908903))) (node (node (lf 13355901063) (lf 31339772796951) (lf 127558852821190) (lf 704542)) (node (lf 10403094675) (lf 581699) (lf 64329148555315) (lf 16643981379)) (node (lf 102264984453258) (lf 114362766901390) (lf 3195139) (lf 102264984453258)) (node (lf 90068884478223274941366282) (lf 53332287332377) (lf 3244397) (lf 90068884478223274941366282))) (node (node (lf 10403029131) (lf 8120639543) (lf 16712081641) (lf 15435874339)) (node (lf 30238650343447) (lf 126457260597382) (lf 68727597867123) (lf 16241279066)) (node (lf 17044242358287) (lf 1080978823225868432) (lf 3195173) (lf 17044242358287)) (node (lf 26941189316623) (lf 1810525) (lf 9664225296) (lf 26941189316623))) (node (node (lf 17043571204103) (lf 32989308665882) (lf 129207784521898) (lf 133052584837166)) (node (lf 100065759912070) (lf 58829979623499) (lf 138555110105300) (lf 136354877866086)) (node (lf 56628003266567) (lf 6241820755) (lf 3309881) (lf 56628003266567)) (node (lf 7583703085) (lf 139103053652125) (lf 102264782405656) (lf 7583703085)))) (node (node (node (lf 1543626759) (lf 133053390700723) (lf 860261) (lf 10469769244)) (node (lf 6493974569610265067656) (lf 8389107741) (lf 62129655578704) (lf 126456320278586)) (node (lf 32437673615379) (lf 14027432077) (lf 68727262249020) (lf 32437673615379)) (node (lf 1515657) (lf 48384350765078) (lf 3293523) (lf 1515657))) (node (node (lf 84122371432583) (lf 30790016974870) (lf 1908841) (lf 15435874334)) (node (lf 12013723795) (lf 11953940565911115726914) (lf 63779392602162) (lf 827478)) (node (lf 121506840682651) (lf 62127843418129) (lf 3326211) (lf 121506840682651)) (node (lf 129205167022219) (lf 103972048106303450790821912) (lf 3309941) (lf 129205167022219))) (node (node (lf 11476787339) (lf 8120639513) (lf 59930565173323) (lf 16643981347)) (node (lf 30238650327059) (lf 7047028807) (lf 68727329415221) (lf 15435874400)) (node (lf 88521223381137) (lf 63228026200147) (lf 3326245) (lf 88521223381137)) (node (lf 26391433494542) (lf 53332555816989) (lf 9664503824) (lf 26391433494542))) (node (node (lf 9961376916589078724614) (lf 103916399648923) (lf 68727060930637) (lf 12214362166)) (node (lf 396347555212083208) (lf 15772262603) (lf 66527500640313) (lf 133057014022256)) (node (lf 12282355879) (lf 7852499029) (lf 3178821) (lf 12282355879)) (node (lf 16174686353) (lf 138553297830044) (lf 10201333784) (lf 16174686353)))) (node (node (node (lf 4764917767) (lf 4094074931) (lf 57731273482279) (lf 133051376877596)) (node (lf 7674638256168252850312) (lf 16912982202) (lf 132507057856721) (lf 136351925076026)) (node (lf 50031738740763) (lf 1712331) (lf 139104664527037) (lf 50031738740763)) (node (lf 32438747504683) (lf 53332287348821) (lf 3293533) (lf 32438747504683))) (node (node (lf 1138699) (lf 100617327796375) (lf 66528037642313) (lf 16643981342)) (node (lf 14161436819) (lf 14228750536) (lf 134706483585203) (lf 16241279062)) (node (lf 121506840682645) (lf 12396716465226405969936) (lf 3244303) (lf 121506840682645)) (node (lf 3288703019) (lf 119311240331416) (lf 3219847) (lf 3288703019))) (node (node (lf 7453250302387237781643) (lf 136901614297241) (lf 58830449360938) (lf 11677491246)) (node (lf 47830836371463) (lf 14027399367) (lf 112434676543674628493180980) (lf 16643981408)) (node (lf 319523) (lf 63228026183699) (lf 3326247) (lf 319523)) (node (lf 96768768688270) (lf 68725987057749) (lf 133050571571216) (lf 96768768688270))) (node (node (lf 96216999387271) (lf 103366643761306) (lf 110016824881924623227781164) (lf 12214640694)) (node (lf 119309428072601) (lf 1679437) (lf 66527433523256) (lf 138554706460786)) (node (lf 15503646887) (lf 16443416787) (lf 3342661) (lf 15503646887)) (node (lf 63225878454323) (lf 6510313552) (lf 131951596797976) (lf 63225878454323))))) (node (node (node (node (lf 1138823) (lf 92487031301390908245950482) (lf 106994141352965631956762658) (lf 10469269532)) (node (lf 1187857) (lf 4094124061) (lf 131957302051020) (lf 136351656640566)) (node (lf 7969822190145161576584) (lf 7315628109) (lf 136905573990584) (lf 7969822190145161576584)) (node (lf 1450151) (lf 16443482325) (lf 3244363) (lf 1450151))) (node (node (lf 11208351879) (lf 7852236853) (lf 56631426072614) (lf 12214255646)) (node (lf 5570224147) (lf 491576) (lf 132506722107568) (lf 15704342595)) (node (lf 102814874558611) (lf 13624729743) (lf 1139544861982818492) (lf 102814874558611)) (node (lf 58827026554891) (lf 66526426882121) (lf 3178857) (lf 58827026554891))) (node (node (lf 2885902347) (lf 1515577) (lf 136904835915977) (lf 704547)) (node (lf 116558702747794) (lf 15503794375) (lf 1099011914909499570) (lf 15435874394)) (node (lf 8117414157133615939724) (lf 16174948497) (lf 3244315) (lf 8117414157133615939724)) (node (lf 1433647) (lf 50583642456090) (lf 95667175669776) (lf 1433647))) (node (node (lf 112160656171146) (lf 33539064422427) (lf 129758144512202) (lf 126455514972206)) (node (lf 100615582834823) (lf 15638143177) (lf 139104933028053) (lf 16643981413)) (node (lf 1368103) (lf 16242073746) (lf 3309875) (lf 1368103)) (node (lf 3288719377) (lf 68725718556701) (lf 10200834072) (lf 3288719377)))) (node (node (node (lf 1105927) (lf 133602945163411) (lf 16242229475) (lf 10469531676)) (node (lf 360314359609655304) (lf 8389107765) (lf 62129722695761) (lf 12482986042)) (node (lf 32437673631771) (lf 13758980237) (lf 68727329366109) (lf 32437673631771)) (node (lf 1515697) (lf 48934106587159) (lf 3244369) (lf 1515697))) (node (node (lf 13356032135) (lf 31339772698647) (lf 127558852821158) (lf 737310)) (node (lf 12013707411) (lf 614467) (lf 64329148424243) (lf 16912449603)) (node (lf 1286173) (lf 1712209) (lf 3227907) (lf 1286173)) (node (lf 102816082649227) (lf 66526963769417) (lf 3309933) (lf 102816082649227))) (node (node (lf 11476770955) (lf 66524279136281) (lf 16175145161) (lf 15704342563)) (node (lf 47830836387863) (lf 1646665) (lf 66528306159701) (lf 16643981402)) (node (lf 2080587798) (lf 1728595) (lf 3227941) (lf 2080587798)) (node (lf 216198623455920142) (lf 53332555817045) (lf 9664380944) (lf 216198623455920142))) (node (node (lf 25840603766799) (lf 32989308600346) (lf 1941613) (lf 136351119769646)) (node (lf 100065692762246) (lf 58829979607051) (lf 2039929) (lf 131957099724906)) (node (lf 56628540137479) (lf 7852433491) (lf 3178813) (lf 56628540137479)) (node (lf 7583703057) (lf 138553297895628) (lf 10201096216) (lf 7583703057)))) (node (node (node (lf 2617368583) (lf 133053122240658) (lf 893029) (lf 10469810204)) (node (lf 7674566190327676371080) (lf 95509714816837451367415836) (lf 62129655578672) (lf 128655343566906)) (node (lf 50029859659795) (lf 15906611405) (lf 68727262117948) (lf 50029859659795)) (node (lf 1908921) (lf 48384350666774) (lf 3342675) (lf 1908921))) (node (node (lf 10268778631) (lf 30790016876566) (lf 66528037642343) (lf 15704342558)) (node (lf 14161207443) (lf 1679561) (lf 63228495937586) (lf 15435874390)) (node (lf 86322065875085) (lf 62128917192777) (lf 3350935) (lf 86322065875085)) (node (lf 102266259726474) (lf 136903762026649) (lf 3342709) (lf 102266259726474))) (node (node (lf 11476885643) (lf 11511308765289750364184) (lf 59380809351242) (lf 16912449571)) (node (lf 47830836371475) (lf 5973352521) (lf 68727597867093) (lf 15704342624)) (node (lf 10805805208) (lf 63228026216531) (lf 3162407) (lf 10805805208)) (node (lf 25841342136334) (lf 68725718605909) (lf 126453501706256) (lf 25841342136334))) (node (node (lf 9961448974183116652550) (lf 102816351084699) (lf 68727060930605) (lf 12214517814)) (node (lf 119307280507029) (lf 13758980235) (lf 66528238960728) (lf 136355548954736)) (node (lf 11745419399) (lf 6241820693) (lf 3195205) (lf 11745419399)) (node (lf 1466419) (lf 53332555800657) (lf 10201374744) (lf 1466419)))) (node (node (node (lf 4765048839) (lf 7852171315) (lf 56631493189671) (lf 136349911810076)) (node (lf 7674638256168252833928) (lf 138551150198940) (lf 132506990739664) (lf 138550948364346)) (node (lf 50031738707987) (lf 14027415695) (lf 139104597410012) (lf 50031738707987)) (node (lf 58827026571307) (lf 66526426882133) (lf 3318163) (lf 58827026571307))) (node (node (lf 1812045835) (lf 101167352135846) (lf 13282196222757368004680) (lf 16912449566)) (node (lf 10182981059645553156114) (lf 1630279) (lf 133605898215603) (lf 16643981398)) (node (lf 121508719763613) (lf 16174948557) (lf 3178773) (lf 121508719763613)) (node (lf 4094009387) (lf 51133398278219) (lf 83572547584016) (lf 4094009387))) (node (node (lf 86321394720907) (lf 16711622809) (lf 130307900334283) (lf 11677646894)) (node (lf 47832447049751) (lf 14564270279) (lf 112434676557187076642734132) (lf 16912449632)) (node (lf 352291) (lf 102157552558725185994768402) (lf 3162411) (lf 352291)) (node (lf 96768768655502) (lf 53332555767837) (lf 136349106503696) (lf 96768768655502))) (node (node (lf 9731956871) (lf 102816283967642) (lf 139104396091627) (lf 126456051843126)) (node (lf 6789122479188201341064) (lf 5436448843) (lf 136905641238745) (lf 138555109113976)) (node (lf 15503515783) (lf 14295916693) (lf 3162439) (lf 15503515783)) (node (lf 32439284424723) (lf 6510280784) (lf 133051108442136) (lf 32439284424723))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c060f781e90b8d 0x1c0e0ae81630845 0x1b72382c2e30579 0x53a383c6d5086e) (w 0x42c13d4709823a 0x1c36205842c8e17 0x175a387c43709ed 0x170a388c6eb0676)) (q (w 0x154a389c6390676 0xad40b2857b0b3e 0x9140c482408e2b 0x1c66107800c8e2f) (w 0x1c6e1a083450579 0x16b238ec11d02a1 0x11ec2a7871f8b72 0x1c7c2bc472182ca))) (q (q (w 0x78223dc2b508f6 0x66c13e471f8362 0x60412147238216 0x83413c472581ce) (w 0x1ca60f482aa8e4f 0x1cae36583d50c35 0x902396c0df0e11 0x324120472f81ca)) (q (w 0x1cce19d83fe8e63 0x126a39ac1a503a5 0xaac1ff84f589ea 0x1ce6108800c8e6f) (w 0x81c2a585bb0ac5 0x934119420782ca 0x1cee14482a48ac7 0x54a385c2810e15)))) (q (q (q (w 0x11fc24f473d819a 0x1d060c1842e8e7f 0x9ea3a1c47f08cd 0x4a400647458532) (w 0x9b23a4c1270e8f 0x2cc077474b83ee 0x19dc12686be8e9b 0x1d460c182448e9f)) (q (w 0x1d4e31883a30c79 0x19ec33b83a30d0d 0x19ec12686dc8eab 0x15a42de854c8eaf) (w 0x974120456982ca 0x1d6e2ba82b48eb3 0x14de0b285370aa9 0x141a2aac05303c1))) (q (q (w 0x634284475d89c2 0x9ec02b82788ebf 0x1d8e0d7800c8ec3 0x6c40ed47658cc6) (w 0x1da60d8846a8ecf 0x11a23b5c4e10985 0x1384281476d8816 0x1aec22186b68edf)) (q (w 0x1dce1ab862e8ee3 0x1dd60bc84450861 0x18823bbc18303c1 0xaa23bcc289050e) (w 0x6bc0f0477b852a 0x15a62b482568efb 0x155413e477f8dce 0x100c31b4555835e))))) (q (q (q (q (w 0x1b5a3c1c63b0f03 0x44436147858806 0x6bc0ee47878c2a 0x63425347898106) (w 0x39410582408f17 0xb8c17384a68f1b 0x197c1d1866e8f1f 0x1b7c1ed86c28f23)) (q (w 0xaec1a647938c2a 0x79c15547958572 0x13c02a80948f2f 0xf9414a85168f33) (w 0x19e40b586c68f37 0x1e7e2dd85288f3b 0x1e860b280050a96 0x13e20cfc19f034e))) (q (q (w 0xecc27d47a3886a 0x1e9e1c280c68f4b 0x14a629585290009 0x1802295c4cb0a29) (w 0x19ba3d4c24b049a 0x19623d5c69d034a 0xd0c15e47ad849a 0x1ec626685168f5f)) (q (w 0x14523d2c24f0f49 0x93415547b388de 0x1ede21b84fc8f6b 0x1b623dcc47f08d1) (w 0xa0429147bb83de 0x11fc28f47bd8996 0x1f0626585228f7f 0x61c0ee47c3879a)))) (q (q (q (w 0x1f1e100826c8f8b 0x16423e4c46f0a49 0x132c27d45918b76 0x16162dd85848f97) (w 0x176a3e6c4e70a45 0x7a43e7c66b03ce 0x1c043e747d1838e 0x1f3e23885188e03)) (q (w 0x12623e9c1f70481 0x64c25247d588e2 0x10d428447d7893e 0x140c0cb85068fb3) (w 0x1f760c985088fb7 0x15d220ec41d092d 0x15d615a80050f3e 0x1e7e0fc81ff0f41))) (q (q (w 0x9123efc4010985 0x83413f47e1841a 0x1f961c1851e8fc7 0xfd23f3c16b0d6d) (w 0x13021f9c3f30576 0x1bc2e443f5870e 0x148c33847e98cb2 0x1fb6067814e8fd7)) (q (w 0x13ea3f7c20d0991 0xf4c1e247f1899a 0x1fd614a82a68fe7 0x9a622e8269096d) (w 0x130421a84cb09ed 0x11c422b47f7885a 0x1fee22184a68ff3 0xd661ac83510ae9)))))) (q (q (q (q (q (w 0x78c3fec435094d 0x1ffe12a82ab09fa 0x782400c10f029d 0x15cc2c447c58f8a) (w 0x162600282f30a6a 0x1c522a9c55302c9 0x14641b982270526 0xcdc24a48038a26)) (q (w 0xbe423644398872 0x6d410948058816 0x2c20588050992 0x201e13d865a900b) (w 0x9f2404c111029d 0x11fc338480b8502 0xe5c32f480d8cd6 0x204619783fe901f))) (q (q (w 0x204e331807b065a 0xfec39983d31019 0x1f6c1cd88130b8e 0x2036331866109c6) (w 0xffc19983590729 0xb0416188130b8e 0x1994320865d101e 0x198c3308667007a)) (q (w 0x1e4432f862501be 0x19641668663101a 0x37c0a74805900a 0x203e1ea83fa901b) (w 0x10ba40ac1b50fc5 0x20660be8817888a 0x102c26084e50916 0x1fb42f4481b8576)))) (q (q (q (w 0x207627187db076e 0xce41ff481f8c4a 0x15f41fd83d1056a 0x35c00285350ae6) (w 0x1994320865d01ba 0xf440985c7029e 0x1984312811d0cc6 0x198c08e881f0f22)) (q (w 0x197c1b486610c4a 0xfea409c8150cb6 0xb34409481f879a 0x2072409c8051036) (w 0x198a40ec6250216 0x20743c8832f07fe 0x14c32f832d0cc6 0x201440d82cd1026))) (q (q (w 0xa040a48608900b 0x19c4289851507b6 0x132c272838b070e 0x16422f86610982) (w 0x117e237880500a2 0xcb4402c06902a5 0x1324230827e9027 0x1cb4312481b8e72)) (q (w 0x196c40ec65f0cc2 0xf4c289481b9036 0x208e33086631043 0xf941fd482588de) (w 0x13944128670904f 0x206c05c84c50996 0x19c240dc45f001a 0x131426584e51046))))) (q (q (q (q (w 0x11bc40d8659041e 0x196a22fc45f001a 0x182240dc6250e12 0xf5433888238532) (w 0xf4c3f5882587a6 0x33c40d83fb0fd7 0x198c2f486610c4a 0x1f6c1cd83b70702)) (q (w 0xa9a414c4e30cbe 0x5ec11f882b848e 0x83423082790502 0x2084338482d8fde) (w 0x90a417c4cb09ca 0xfea418c17b04b2 0x20d6338883387a6 0x32406788310bd1))) (q (q (w 0x198441686251036 0x1fae1e687ea9037 0x207432d882f07f6 0x198c3c8881b0cb2) (w 0x206e237865f0cc2 0x206a2bec57d0569 0x205a22fc45f1052 0x140a0bfc48b02fe)) (q (w 0x37c1cb4817893a 0x20760da87389037 0x20a6109800b036d 0x144a416c70f0cd5) (w 0x10e4401482f8996 0x1994320865d07f6 0x11bc1e986670cd6 0x120c338848105fa)))) (q (q (q (w 0xfea401c45f057a 0x20e63ed88378736 0x6da41dc2cd0659 0x198a41ec055103a) (w 0x20a2401c6611006 0x10bc017817d103a 0x11b42768449085a 0x200c20584c10992)) (q (w 0x117c15e830d0906 0x200e26587da88bf 0xfec289839b0f22 0x19c4237866107a6) (w 0x167c2da48298906 0x88c15a84dd0af6 0x125427b84fd0662 0x1e4441984370872))) (q (q (w 0xdf433087db0cde 0x20a415e836906f2 0x11bc25586650cba 0x20a6335866708be) (w 0x90a41fc4370841 0x20a43314841831e 0x210e1bc87da9053 0x20a424082bd06fa)) (q (w 0x1e441fd484588be 0x19841e98845108f 0x198c414847f0ce2 0x10bc0c485089053) (w 0x5f421748458892 0x210c15e48498892 0xad2421c48309c2 0x11bc41745798af2))))))) (q (q (q (q (q (q (w 0x117c421867107a6 0xd9415d848a9097 0x102c42584c3017a 0x198c22f88431052) (w 0xb2c21948438cc2 0x21360c684329097 0x1e441c9484f885a 0xafc22f834f0cbe)) (q (w 0x20a42058843109e 0x110c28148438cc6 0x21461e98846909f 0xdf4330884f0cc6) (w 0x120433882bd06f2 0x20a422f884308fe 0x20a6270851e88bf 0x145a421c3d307f9))) (q (q (w 0x20bc3ed48538996 0x206c210839b091e 0x20bc15f8812905f 0x19ac06f8843065e) (w 0xef2409c3d30cce 0x132c3ed850504ba 0x20be21a848f0a26 0x91442ac0c902a5)) (q (w 0x1fc03d800d041e 0xafc0b3832d00d2 0x171c41784210846 0x19ac421832f0676) (w 0x204c32c83d30cce 0x119c200865f0cc6 0x117c15e82f50c4a 0x15441d48138cc2)))) (q (q (q (w 0x11ac13981b7000e 0x1484262830b0622 0x204c33884e11052 0xad2185c2bd08be) (w 0x1004260457b8af6 0x10dc38784210996 0x20be12186589027 0x20f223dc1c308f5)) (q (w 0xcb42e384c500fe 0x1c3c197833b0996 0x11ac40982bf07fe 0x19ac333879105ea) (w 0xaf418586630cde 0xd24252430b88be 0x20f622084209027 0x47408888230cb5))) (q (q (w 0x117c19f87d69047 0x20e2185c30b057a 0x198c18583d309c6 0x20a41c087da9073) (w 0x138c22f88390ce2 0x37c11a48298616 0x20a641486609073 0x147a416c82d0ccd)) (q (w 0x1e444198671103e 0x117c41486610cc6 0x216619783f890af 0x19841e9882d0fae) (w 0x139433886630f22 0x20a433788570996 0xff2185c45f0616 0x42c1e34829879a))))) (q (q (q (q (w 0x216e21a84a090af 0x1eb242ec2f50579 0x1fdc27d82cb0e32 0x130426584c90f22) (w 0x1db402d84e30cde 0x117c20584670982 0x119c42e86630616 0xc2e185845f0816)) (q (w 0x19ba38cc24b0555 0xac11f47f7905a 0x2bc063482d8482 0x6b60af81ac90bf) (w 0xbca26ec41909b9 0xabc17842f3855e 0x10fe20a843e85e3 0x137a220c4150881))) (q (q (w 0x106426d44df8832 0x8260b0820889b7 0x5c2102c1610409 0x105c23e417182ba) (w 0x11e620b847888fb 0xd7a1b0c2b106c1 0x57c0d5435f8562 0x5ce0ae81728357)) (q (w 0x101a162c2ad0589 0x58c202440782c6 0x10260b18408880b 0x81a418c0e71061) (w 0x19543bf420782c2 0x162615785888eff 0xd620cfc15f033d 0x14cc00243598562)))) (q (q (q (w 0x14d629a80048a67 0x12296c52d0009 0x14c4002452f8a5e 0x14c62a58164800b) (w 0x5922a5c54d02c9 0x15440b2454d8a9e 0xad62bb82b482cb 0x15fa2a7c5bb0b41)) (q (w 0x16ec2a045518b76 0x15162dd85448a83 0x157a2abc5bb0aad 0x16f4296455f8b76) (w 0x152e2de854a8a5b 0x14ba15ac5bd0569 0x16e42a6452f8b72 0x15de2dc85788a9b))) (q (q (w 0x592002c5b30009 0x167c29c41658b66 0x150e2cf85428a73 0x16722bcc59f0b29) (w 0x167c299457f8b3e 0x15ee2cf857a8a67 0x15722a4c5730a91 0x15cc29a455d8ae6)) (q (w 0x101e15984068a6b 0x1022202c2b30809 0x104c20344098566 0x10162098404880f) (w 0x15ea204c4130811 0x1fb21cfc3a7073e 0x2f42614573823a 0x10ec38a459586ca)))))) (q (q (q (q (q (w 0x145c38583c68b3b 0x159e29985668b3f 0x154a2d0c10f04d9 0x44440645b3873e) (w 0xfd61bd83f48b73 0xdf6261837d0991 0x127a2ddc1510c49 0x35c29a45bd8912)) (q (w 0x14da430c15301ba 0x138c42748638526 0x219621e8714909f 0x6e2433c0b706c9) (w 0x78c15548698ec2 0x1312436c4a510d7 0x7dc3ef486f869e 0x21c60f182a88fbf))) (q (q (w 0x54a439c443094e 0x7dc25a487581be 0xd5c1e3459f8b3e 0x21e6064814e90ef) (w 0x3243dc2810551 0x7dc398487d804e 0x220614082a690ff 0x542441c4cb0961)) (q (w 0x11c428a48858222 0x11dc23a8714910f 0x14d42c182c488ef 0x139c243851e9113) (w 0x2236085880c9117 0xf1a447c2890551 0x9ea448c11107b6 0x1282449c10b03ee)))) (q (q (q (w 0xa04222889590e2 0x225e1e684850a4a 0x20961e688250a49 0x22661f583ed0579) (w 0x14dc2d8489b8a4a 0x1f961c087e4913b 0x144a134c2690795 0x71423c489f88e2)) (q (w 0x11e2450c5130a2e 0xb7424f44798b5a 0xb9425045ad85c2 0x102c23348a3894a) (w 0x13f411184dc914b 0x5f412148a789ee 0xe5c05383609153 0x166c1f448ab8726))) (q (q (w 0xc1c23d459b8aee 0x10dc23dc4950936 0x22be29b85aa915b 0x16be2bd85af1141) (w 0xb8621982e1085d 0x228617182e70e7d 0x145a458c12904f9 0x22ce25a83c704ca)) (q (w 0x167a45ac4f30a2d 0x8fa2cfc4cd06ae 0x1ef415348b7841a 0xcbc1fe47bd89f6) (w 0x6b2439c8731173 0x141a45dc54d0ac2 0xfec12388bd8736 0x91c15548bf854e))))) (q (q (q (q (w 0x230e24084669183 0xaf2462c4470859 0x1c12463c3b9076e 0x1422382c3810622) (w 0x11ec21a88c984be 0xdc41d283a10bd2 0x197433283fd07fe 0x120c15e447b8a1a)) (q (w 0x233614482a69197 0x9e413e80b9042d 0x23462488518919f 0x6ae298855f0355) (w 0x53a2afc20b0489 0x96c28448d38216 0x142246bc44911ab 0x11fc22684a1031e))) (q (q (w 0x6a41ae853491b3 0x20942be865b04d2 0x197433283d1079e 0x115c237845d0c82) (w 0x115e106827a84d3 0x8ca46dc3fb0cc5 0x63c25348dd83ee 0x16562ca84c091bf)) (q (w 0xf1a470c0a30a65 0x120415e48e3829a 0x16ee08585ba91cb 0x1f6a473c2930f41) (w 0x124c15548e989ce 0x1fc03d800c8927 0x1d6c2c282f291d7 0x10d4161842091db)))) (q (q (q (w 0x132c05485030a52 0x23be20184b1096e 0x12c425b821f09bd 0x23ce27382bc91e3) (w 0xa9a47ac8ef0eb5 0x1354283824710c6 0x19942d7857d0996 0xaf226ac6410cba)) (q (w 0x7416245af9116 0x230a445c3950726 0xae41f848c385ea 0x23e60f6853691ef) (w 0x196a47dc10b02a1 0x86c10348fd850a 0x15ec2da84da91ff 0x240e11383731203))) (q (q (w 0x241628c85130662 0x240e28c89030a25 0x1eba483c39b0fb5 0x237c28447af867e) (w 0xaf2485c4431213 0x228623f88a10fca 0xeea486c8df0a09 0x1962487c2b70576)) (q (w 0x46c4764911901a 0xcc4489c3c711db 0x210c3f983a1073a 0x1974332835707f6) (w 0x19c433086250cc6 0x114c335865f0cda 0x167c459865a922b 0x197c1ab866f099a)))))))) (q (q (q (q (q (q (q (w 0x1d6c47786668b3f 0xcc41778845078e 0x1fcc1cd83a1073a 0x19a420883fb1086) (w 0x190432e8665122a 0x19ac2cf865f06ae 0x198c33086710cda 0x8162b282048b3f)) (q (w 0x210c3f982ff09a9 0x20cc1cd83a1073a 0xd5c338866308a6 0x123432f86610cda) (w 0x23d41e344d58b3e 0x199c3f982ed05de 0xe6c1d0839d108a 0x135433484111066))) (q (q (w 0x198c320865d0cca 0x198433683570ce2 0x19c433188510cbe 0x20d433044d58cc2) (w 0x167e20588448acb 0x10841c689130789 0x15ec24785a30812 0x199c42183311206)) (q (w 0xe6c1d0839d0b3e 0x197433284530aca 0x198433886250cbe 0xe36277866b0956) (w 0xfec1d089051085 0x13bc1c6866908e2 0x19c432f865d0cca 0x211c33584ab0cc2)))) (q (q (q (w 0xf1c17f88ec871b 0x230c15e448f878a 0x230428384e30972 0xc2c22f84a503c6) (w 0xff419789090896 0xd6222fc3fb0736 0x144c11c847302de 0x1fbc26581f70cb2)) (q (w 0x47432d84c10992 0xe3c0a9814f0082 0x11ce3208665069e 0x16a429a82c31079) (w 0x240c2bd857d08aa 0xf1c17682ef022e 0x199c2068473078a 0xe74421832f1216))) (q (q (w 0x19a446d839b0742 0x197433284ef08be 0x19c4312865f0c82 0xe3424684ab0cc2) (w 0x198c423866309aa 0xe7424783fc871b 0x199422983fb0742 0xe6222ac3570cba)) (q (w 0x218429a814d0032 0xcc417781170afa 0xe741fe83c5078e 0x199433483fb0742) (w 0x19ac1ab86410cba 0x141a22ac65f08aa 0x103c46088c311e6 0x1294221844b03c6))))) (q (q (q (q (w 0x11fc1fe832f0e7e 0x112e1fd839b0f22 0xbb422fc57b0b69 0x199c20183c511e2) (w 0x1e441d0839d108a 0x10441fd839b0746 0xd5c22a844b0cd2 0x197c32e86650cda)) (q (w 0xf1628686610c4a 0x1e44225c4e10fb5 0xf141fd84558736 0x20e21c6c663071a) (w 0x47440343c583ee 0x1982239c10b1046 0xe34331867107a6 0x19641058472891f))) (q (q (w 0x54438e873d0cb6 0x13560c3843088e7 0x208c06081550289 0x189423981510bd2) (w 0xbe40db447380d2 0x20942b2c46708d2 0x154444545a388fe 0x16ec23946598eb6)) (q (w 0x12d2239c06911d6 0xcdc1ff45bb8996 0xffc19b8658900f 0x1974332866b104b) (w 0xe341e783d1106b 0x19b432f83570cc6 0x220a41ec41b0cc2 0x20f42d187bf0802)))) (q (q (q (w 0xd5c331838d079a 0x123c330866d0cbe 0x28c08d8534907b 0xcb417583cb0c4a) (w 0x7415f857d08e6 0xe4c19783370b8e 0x19ac1ff8733072a 0x199441e840f0b46)) (q (w 0x123c1e686410cba 0xf5430483cf07a2 0x197c1ab8663071a 0x10ba41ec6610cda) (w 0x204422284a7030e 0xf3c1e8841b106a 0x197c1ab8663071a 0x20f420886610cda))) (q (q (w 0x9a41778534908f 0x7416080a50afa 0x100c1ca8393096e 0x20f433488470cce) (w 0x123c320865d0cca 0x198c1c683cf07a2 0x1984336865f06ae 0x20f622488c884d3)) (q (w 0x114c2d1847b0cd5 0x11ee1c68663091e 0x11ec334840311e1 0x16d441e8667081e) (w 0xe841d2857b0bd2 0xe6c1fb83a30f22 0xf3c32f835704d2 0x1974332866107a2)))))) (q (q (q (q (q (w 0x123c286838d0cc6 0xb1c46242698cda 0xb840c6842c88f7 0x17a6205830b058e) (w 0xc2c22783430e7d 0xf342d187bf0972 0x17a41a788248973 0xf4432e86650836)) (q (w 0x9a425c866b079e 0x168e331838d091e 0xe4406e8171084d 0x17a61e0880d029e) (w 0x14d4175811b0795 0xafc16180d7065a 0x10242f48393072a 0x1d6c239855d0a9e))) (q (q (w 0xcbc19b85c70afa 0x197433283ff0e66 0x9a425583cd0c82 0x18241e783d1091e) (w 0x199c331838d07aa 0x114c32f86250b46 0x9a433084b90cd6 0xbae331838d091e)) (q (w 0x11ce15e84850fad 0x10c2a7840708b9 0x37419b83590eb6 0xf040a7815107fe) (w 0x19943358835077e 0x9a425586410cba 0x198c1c683cf07a2 0xefe312865f0cd2)))) (q (q (q (w 0x53c40680c9105d 0x148c4118187031e 0xb1c26a44b9879a 0x129c25c84e5057a) (w 0x5f448844b9888a 0x10c427285231046 0x12e41a18321057a 0x1114312865f079a)) (q (w 0x9a420d83bf112e 0x1fda1dfc38d091e 0x196a25cc4cb09c2 0x130c14088230e96) (w 0x13561e685230fd6 0x8fc29b820d11f9 0x61c3d682a904a6 0x91c2be84a703c6))) (q (q (w 0x13dc27d82cf086a 0x139425c866f08e6 0xcbc26a84cb09c2 0x18941df840d07fe) (w 0x123c320865d0cca 0xe341e783d104d2 0xbae33082eb0cc6 0xbac247845504d1)) (q (w 0xaec24342698cc6 0xffc24984fc85d7 0xefe11384f8871b 0xe4a22ac3570729) (w 0x1ce413d447386ae 0x124e0678454891f 0x140a25cc1f7047d 0x13aa26ac51f0e0a))))) (q (q (q (q (w 0x168e282855d8706 0x322e3c30f00c9 0x182a2f4c02b016e 0xf4c1ea86890532) (w 0x19060d7827c8c13 0x1a1a32dc2870551 0x8842a9465d84aa 0x6c413f4665838a)) (q (w 0x19a61d988328ccf 0x11da335c19b03b9 0xecc1fd466d887a 0x1eb612a82a68cdf) (w 0x1fae129828f054d 0xa3c15382230a2d 0x208e0f285308fef 0x209608b811b0a65))) (q (q (w 0xa9a417c30508f9 0x154a41ac28304a2 0xde4260484783ca 0x1f40ef48518706) (w 0x225e207846c9107 0xd92459c40b10a1 0x1142c448c586f2 0x23260dd81e08b13)) (q (w 0x9ea22fc45f114d 0x2b40a548a78422 0x122c45248db828e 0x23be0bc81da91db) (w 0x23c613e80b904f1 0x1f6a47ac16703a9 0x59c11b48fd89d6 0x244612582a69217)))) (q (q (q (w 0x32489c24b0469 0x84c2644915816a 0x24660df87a0922f 0x174248dc1830485) (w 0x7a40f386cb068e 0x247e0d281d0923b 0x79c36c83470ba5 0x7d404e492183d2)) (q (w 0x24960db846c9247 0x1e82493c2e70861 0xc5c1f8416d82da 0x9d429185211253) (w 0x80425a492b8986 0x24be1008232925b 0x1e82498c1e90e31 0x10ca499c2b30826))) (q (q (w 0x223a49ac0270052 0x59c25c493783ce 0x24e60e8826b0973 0x2392493c2c7124d) (w 0x100c25948e58f1e 0x24f627085949277 0x24fe27087db10a2 0x2506234830d08d9)) (q (w 0xe524a1c8510b29 0xa5430a494581be 0x25264a187da928f 0x9aa4a5c1110c35) (w 0x14c43e494d8512 0x9f447881dd03b6 0x14841c384e890fb 0xdf4276494f8a4a))))))) (q (q (q (q (q (q (w 0xc4c24449518986 0xc24a9c4a1094e 0x102c21949558596 0x2566205842e92af) (w 0x76a4adc0bb0989 0x10ca4aec18f0312 0xf54310495f857e 0xf54306496187a6)) (q (w 0x11fc25049638d22 0x259e1e9868892cb 0x258430983e50da1 0x25a6270852092c3) (w 0x3fa4b5c4030cfd 0x121a3d3c1070f4e 0x6c4236496d862e 0x21be265886e92df))) (q (q (w 0x25723c9c9610f25 0x256c45349718362 0x25ce238863692b7 0x25b6290896d0a45) (w 0x77a441c1771105 0x24544bac0250056 0x25e6121823f12ef 0xe1c44c831107e1)) (q (w 0xfc60c685048623 0xfc427583830ebd 0x77c02a81ba92f7 0x63c0c4895d12fb) (w 0x260621b849692ff 0xdf415e498383d2 0x14841888524930b 0x261e22184a08623)))) (q (q (q (w 0x146c0c788b90951 0xf3422687db0a12 0x113446f49898c62 0x146c24f48df8e0a) (w 0x262438288df0a0a 0x91c44048df889a 0x113428285231313 0x89418187149317)) (q (w 0xffc1fd81c106ee 0x34c15382ab01e6 0x18b42f282cf0496 0x188c24288c7057a) (w 0x189c1cd86330c56 0x1494140889486ef 0x2044254437786ee 0x149414082a903c6))) (q (q (w 0x22563c782bc8953 0x7dc4c6c7830965 0x61c217823f0c6a 0x11fc2428411112a) (w 0xe6c254863b089a 0x139c1bb85010996 0x113446f898b09c2 0x1ebc25343778c62)) (q (w 0x1424273818f0953 0xdde22683770fb6 0x1162280c98d0c75 0x139c3d74895834a) (w 0x262e3c1863491bf 0x18ba4c6c34b0579 0xb7c386498f87a6 0x2c492499185ce))))) (q (q (q (q (w 0x24960be81790426 0x264e20584c9103a 0xe6c4c9834f0725 0xbd4316840b1282) (w 0x13fc21788b3057a 0xb2c15f840b1286 0x10ba27fc59f058e 0x13b42ca459f8892)) (q (w 0xaec17a88a50906 0xa040a444ed8816 0x9c4089826b0c0a 0x207402b804f0c52) (w 0x3417c846d0336 0xfd41bf83630c5e 0xd8e205837d03ee 0x20742228925085d))) (q (q (w 0xdfe205846d11da 0x6dc0f984450945 0x11bc28944a388c6 0x18c41e984a308d2) (w 0x64c0ef44a385f2 0x6dc0bc88ed885e 0x1ce4251848b0eda 0xdfc193831b05f2)) (q (w 0x132c272862f0c7e 0xaf41be83630982 0xb2c16384ff09da 0xf3429242c78816) (w 0xb1c426870c864f 0x16409642c78816 0xe8c284863c86c7 0x100c213437f8736)))) (q (q (q (w 0x13b63c886628947 0x13fe1d183a90be9 0x13fc30083a50db9 0x1acc1d985f08f23) (w 0x24961d985e4909b 0x12f625e80bd0431 0x1e463c8884d0d7d 0x250e2ff83a50db5)) (q (w 0x86202ac05503b5 0x264e121823f016a 0x19202ac05503bd 0xe0c47249958632) (w 0x239628489530a0a 0x265e0c9818d03bd 0x12624ccc44d12a5 0x5e4206499b83de))) (q (q (w 0xf343e48498933b 0x15f403885348f93 0xadc15d83bc933f 0x171e02885c69343) (w 0x24ca27fc4ff1099 0x1064480416382c6 0x11de20b8476909b 0x5b2336c4150cd9)) (q (w 0x10542ce416d82ba 0x3ac00480ec8b3b 0x3b6108895a81d7 0x1de297853d00ed) (w 0x108a480c1c50e29 0x7c0b849338806 0x5c64be81da803f 0x256e034816703bd)))))) (q (q (q (q (q (w 0x13224d1c35b0ae9 0x16c0db49a58176 0x22963b688a5036f 0x122a457c8af087d) (w 0x1aca245c4691282 0x269e36d86c308aa 0x26a635e84cd0d81 0x19a4d5c1b110f9)) (q (w 0x20404c40678632 0x26be0be840c935b 0x22da4d8c3570961 0x133437a49b3830e) (w 0x5942b849b58df2 0x9f402c812a8ae3 0x10dc27c49b791e2 0x26ee14a87ce9373))) (q (q (w 0x90a4dec17d081d 0xac12049bf805a 0x15f24e0c20d116e 0xbac27449c391f2) (w 0x141a175c96d129e 0x12ca274c4e70702 0x94121498b9316 0xb8c28449c5804e)) (q (w 0xb2419642e585ca 0x271e10684ea8593 0x9fa4e4c18103c1 0x82c12089cb8166) (w 0x273e0c1823e939b 0x145a4e8c3e50c61 0x11a2437c3c710de 0x13da234c5010f66)))) (q (q (q (w 0x140623b866d074e 0x964336c1750485 0x274e27085048f67 0x275606f80cd0be1) (w 0x275e36d866f0bfd 0x1c01381bb03b9 0x44c08e8604804f 0x18a4067868c8227)) (q (w 0x33c33b41bb8bda 0x74a4eac9d50bd6 0x5ac37649d980de 0xd1c25349db8d0e) (w 0x277e0f382a893bb 0x37c11b49e18ba6 0x744021891893c7 0x132c3ef49e583aa))) (q (q (w 0x1f7e27c85630846 0x7424f3c2bf0061 0x7a415449e98336 0x27b60bd824293d7) (w 0x27be05181ff0471 0x9ac13680470359 0x10641118552835b 0x50403183ee93e3)) (q (w 0x8044a649f3828a 0x27de037815293eb 0x22f2496c3571259 0xf9428b83fb0996) (w 0x64404b49f98d66 0x83426249fb8136 0x14fc05f80f293fb 0x43c08c81150a52))))) (q (q (q (q (w 0x2fc00980f4817f 0xfec1ca839706da 0x4743518649019e 0x47435886c3106a) (w 0x148a009c0f109fe 0xfec12383cd0f96 0xa0414486c1017f 0x3c427f86b3054e)) (q (w 0x91c00987ed048e 0x14fe0bb81de8027 0x1f2e08e806f02a1 0x18b24ecc1a513b1) (w 0x28062e789ff80de 0x218a501c3dd0af5 0xcc44804863851e 0xff2480c49b092e))) (q (q (w 0xebc2be8331115a 0x23e42db48ad8756 0x13e41d5822709ba 0xff2502c2a709fa) (w 0x88c42648d191a2 0x145415383e107ba 0x15f2503c4710f9e 0x2132504c3e107ba)) (q (w 0x144c1fd833106e6 0xa3c47c8a0907fa 0x281e2388439140e 0x90a501c3e11405) (w 0x28360c28a0b81ce 0xa9a507c4ab1325 0x64c3a04a118e9e 0x74c00b81728e83)))) (q (q (q (w 0xa0c29b417383a2 0x284e0f482a9050a 0x32457c293115d 0x13c428a4a15824e) (w 0xb8415e44f1892e 0x14c42ab8172942f 0x5cc1ba870e9433 0x14c41d5855707f6)) (q (w 0x69450982850afa 0x286e39482530552 0x10dc41f801f0845 0x20fe04288c8803f) (w 0x22d615388b507f5 0x141250ec1190a51 0xa245084a1f8886 0x167e0bc859e9443))) (q (q (w 0x4744374a238816 0x2896358828907a6 0x1af223cc54d08f1 0x66c33b8a2513ea) (w 0x27d6346862d0d66 0x1aec23787af0949 0x223c0f18a070a2a 0x191c35a86a10d6e)) (q (w 0x2140064a078512 0x289e17a846a944b 0xe6c35988330d61 0x28ae22685089453) (w 0x28b646682471452 0xffc20482d30841 0x23e424885a51412 0x1acc44785150a2e))))))))) (q (q (q (q (q (q (q (q (w 0xa2432386b50d42 0x141c28484cb086a 0x233412382491452 0x12ac35b8a2d0d76) (w 0xdf423d82bc8843 0x2884210840b1282 0x6b2210c6b90cee 0x223c0de854d0ac2)) (q (w 0xa2432386b5129a 0x1af410088cd0492 0x6b60e384210cee 0xdf42658a070d65) (w 0x1034466824d0986 0x6f625584530cee 0x21cc210c3d30d61 0xf742db84da88f7))) (q (q (w 0x11c446888f90a2a 0x1ad4447847b0d76 0x1acc25582890c8e 0x23343a78249049a) (w 0x6f60d68677037a 0x594269859306bd 0x45408e84b3096e 0xa244a6826d0342)) (q (w 0x8e400b815288f7 0x68408a816301b6 0x2534136847b0352 0x80414486470d6a) (w 0x6f435e88cd0492 0x1a3433b89f5035a 0x8b40a741638c5a 0x47413641a184da)))) (q (q (q (w 0xd920d6c62d0d62 0x19aa0dec4c906fa 0x11ee0a8826f00d2 0x23ba269c06903bd) (w 0x1e441ff44db92fa 0xcec42145618d66 0x234606d85288b27 0xd2c463884f0579)) (q (w 0x6b2427c7fb0692 0x1a34144816303ee 0xa2e14585a082c7 0x7bc4e9844d0d75) (w 0xa9c15482470e9e 0x250622289648b43 0x25f60ef832b0865 0x274c4fac7b50d7d))) (q (q (w 0x78c3608193031e 0xc9e2378326940f 0x25a42918317118d 0x91c3a784e10a0e) (w 0x281c33b4a218556 0x132c3d14a0782c6 0x1b0414085a08f47 0x113c25445a182c6)) (q (w 0x12a62728485057a 0x58c36085230a4a 0x131c4338104945b 0x5c44ce803b12fe) (w 0x1e3c451851b08fe 0x28b41f58899027a 0x281c2d081630d82 0x288209ec1550b9e))))) (q (q (q (q (w 0x168409e86bb03de 0x58c36081550b9e 0x131e3a782aa827b 0x231c0c6848302e1) (w 0x168612f87db13a6 0x219e358811d08f5 0x18b4503868d0502 0x42406080ee9443)) (q (w 0x1e3c01d8027020e 0x11fc15e817112fe 0x148c29284e5090a 0x129a516c1630d82) (w 0x11fc0b8818d1172 0xf3444c88a30d66 0x28b60b186c1145a 0x1adc0bc840b05c1))) (q (q (w 0x120c15e89b9145f 0x51c3a681069373 0xc6448780270316 0x26e4243897f02e2) (w 0x132c27086bf09ca 0x1b0429186bb0a4a 0x148c270874f02c6 0x270a013c1630d82)) (q (w 0xeac14189b98662 0x13ec3da82a707fa 0x148435f874f0996 0x191c35a86a112d2) (w 0x10dc50249c38cee 0x1afc3a78a2f0f6a 0x270c28d85a1090e 0x22641f682cf0d66)))) (q (q (q (w 0x28b435d8027079a 0x1ad409e8a071442 0x1b0433b868d0c8e 0x1842013c4ab02c6) (w 0x1a34013813d8cb6 0x43c23d416383c6 0x9c3168611050e 0x1ac2013c1630d1a)) (q (w 0x58e4ea868d0e12 0x9960a782650469 0x9e01381630c59 0x58e46384830819) (w 0x14c2167c36f09bd 0xe6c399436f8aae 0x7c435d85090b9e 0x146e35981f30326))) (q (q (w 0x35406d80430a51 0x474384871d04e2 0x168619d899a8aaf 0x1a8429885570d61) (w 0x14222abc6470d6a 0x281e22689c3918e 0x2652510c25f090a 0x2bc0a2814902aa)) (q (w 0x12f448b800b0172 0x85429185250976 0x80401386bc815f 0x9e33b868d03ee) (w 0x6b414282830aad 0x1a34013862d0cee 0x6b60908270804f 0x148a10ac33b0931)))))) (q (q (q (q (q (w 0x25944bf44bd89c2 0x36c0a94557832e 0x45408c852900e6 0xa9c15481a11046) (w 0x46412482a68233 0x1dc447289868233 0x223a0d0c6b70d76 0x1a8408c491783d2)) (q (w 0x197c33b86470d6a 0x265631686c10512 0x1db44a4846f0a55 0x9c4ca868c8a57) (w 0x109c0d284089293 0x38c00a801d03ae 0x7fc411854f0a82 0x8cc11b892f03f2))) (q (q (w 0xb5422041f982d6 0x9b2204c423084e 0x2772213c1ff13de 0x8ac0e84441886a) (w 0x14aa4a6c94d0e76 0x8bc0a9452b8816 0x75c0a68238932b 0x45608a8a1c93df)) (q (w 0x9aa468c0d511a1 0x7e41524a1d834a 0x1afc3a781190f5a 0x19dc32386b50d42) (w 0x108c200893e8233 0x5ac2708505086a 0x259435d4a2d8cee 0x10940f181e9086a)))) (q (q (q (w 0x14cc00a801d03aa 0x1ae40d1819d0aa6 0x80450e826b0472 0x91c1248a2d0d7a) (w 0x1ad43508427054e 0x46433b816b0c8e 0x2524013865f0d1a 0x4660e482a4803b)) (q (w 0x78c0f489870d75 0x69422c81d108de 0x24fc200840b0d72 0x120c3b641c98d6e) (w 0x28740cd88c70d72 0x8ac135875d0be2 0x19dc15382470496 0x197c4a486b70392))) (q (q (w 0x12da0e4c68d004e 0x1014167c4b3059e 0x14c429b854f0b6e 0x464119476d8492) (w 0x2874135819d0eda 0x1ad40e486bd0402 0x197c33b868d0c8e 0x13bc4a4850d004e)) (q (w 0x726205893e8233 0x7600e81191421 0x1e941fd837509b9 0x1c42db81f90766) (w 0x74400a879f0a6e 0x8dc497826303ae 0xa0c142816b0ac6 0xecc1a387fe8233))))) (q (q (q (q (w 0x173c2a0807101c6 0x79c411879f0d76 0x75c0e8801503d2 0x158c11b81ff04c6) (w 0xa1432386b50d42 0x1e8c21741f98506 0x1cd20ffc40b0986 0xc04022847d03d2)) (q (w 0x7fc35c845d08b2 0x1a840fb82630f3e 0xa1435a85370b62 0x1e422a0c2830c8e) (w 0x10d444c84fd015e 0x102c0ff842f05c2 0x7414386110502 0x25243a786bf0d1a))) (q (q (w 0x9c402488e0815f 0x2bc35c81a508ba 0x153c2038541046a 0x59c0b485530a62) (w 0xa0c14284ab03f2 0x1afc3a781190d6e 0x252428686b3003a 0x1a3433b80270cbe)) (q (w 0x2be35086b50c8e 0xd7c29981a30359 0x12cc25b84cf014e 0x20bc22d41ad8af2) (w 0x3c402485611262 0x45405180e30a66 0x6b420281a504e2 0x14dc2a1854f0b62)))) (q (q (q (w 0x24bc0b485530a62 0x2bc35e8201046a 0x191c35a86a10232 0x1434013865f0cee) (w 0xa0c14286b31292 0x1d3c35f868d003a 0x38e38c85f0815f 0x1aec28181e9118e)) (q (w 0x1034211847f086a 0xfac1f685950802 0x106c2708969097a 0xdd41e3411982d6) (w 0x29c25a84df0d62 0x68c13380150a66 0x14dc0e881d50b6e 0x24bc11c82a30aa6))) (q (q (w 0x5ac08c86bd0402 0x143432386b50d42 0x184414182850502 0x1ae200ac4ef050e) (w 0x1654200840b112a 0x25a425e846f07d6 0x1db2053c6b709c2 0xa1411982a3123e)) (q (w 0x48435841198402 0x14cc08f86b0835b 0x10140d28271035a 0x14dc2a785b7059e) (w 0x4640b485530a62 0x5405386bd0402 0x143432386b50d42 0x184414182850502))))))) (q (q (q (q (q (q (w 0x7405784ef050e 0x9c32f86770d1a 0xfd42d740159292 0x14ca00ec2b90576) (w 0x84a013c07300e2 0xb6421f40af817a 0x7040e28499092e 0x46623f84a4817b)) (q (w 0x6b620584e5142d 0x11ea0fcc9d50c59 0x1ac408e888f03c6 0x7fe34686c10512) (w 0x99e15a85990769 0x14620ffc1ff0c59 0x1aec1a384a508de 0x24dc0f181e90b9e))) (q (q (w 0xa2435883d3111e 0x197c359868d0d82 0xd244c641ff83fe 0x9ac05488fe86bf) (w 0x214c45f426b84de 0x8fc02a8976876b 0xed21f5c1831236 0x7cc2ab43f58512)) (q (w 0x1e4440887fe880f 0x10fe35986bf0be2 0x5d423dc05512f1 0x12da2a0c1f30a07) (w 0x5d44c945438806 0x5420385408aaf 0x228c18844078d76 0x101c0ff4561894a)))) (q (q (q (w 0x158e12d8014880f 0x9022bcc3d50d61 0x16c6087859990f2 0x1aea3b6c44d12c9) (w 0x83c1b247a383e6 0x130c3ae84c110a2 0x91c43547a589c2 0x214e50282aa905f)) (q (w 0x7b414185371159 0x17c2456c2a709fa 0x1afc34682590026 0x32009c62d002a) (w 0xdbc00f48e181ca 0xa9c20181ed0506 0x1adc21b88530556 0x5411486470d6a))) (q (q (w 0x1c821b7c68d0d7e 0xa1414189810662 0x1ad4390c2a90e6e 0x214e229868d0c8e) (w 0x219a456c4371159 0x1ad435088ad0546 0x18b40f184530c8e 0x1adc42986b70d7e)) (q (w 0x214e35f865f0d1a 0x32435887090c59 0x1acc34688531236 0x214e28680150cbe) (w 0x1cdc19d81f10b9d 0x132c387486783c6 0x11bc48085210756 0x1cdc4c08281066e))))) (q (q (q (q (w 0x9aa456c4370552 0x7c20180810cd6 0xa8c2a585cf0ab2 0x191c35a81ed03de) (w 0x94c00a865f0452 0x94c43388ad0d1a 0x1ad435086b706de 0x197c28686b30c8e)) (q (w 0xfb4243401f8d7e 0x184414085230a42 0x12ec0f1865b0552 0xfac11f87410822) (w 0x540c1848d0d1a 0x4c42986b9003e 0x4e32f840703fe 0x226200fc19313a5))) (q (q (w 0x1d744e984bd05ce 0x101e0ba81de86df 0x152e27083f108f5 0x522acc8290a49) (w 0x5428d854b0aae 0x7fc32f80130ac6 0x20bc0cb89648027 0x152e44083108a37)) (q (w 0x191c35a87210d6d 0x146c39486ba8ac7 0x21ec2ac451b848e 0x1acc0c9873f065e) (w 0x15660f181ff08fe 0xd242e781e710f5 0x22643df84e5057a 0x46445183110536)))) (q (q (q (w 0x4c0ff847f0ab2 0x1ee40db84668ab3 0x71c2ac81b7881e 0x15660ff847f0026) (w 0x229209ec8990279 0x61c4c9466b88fe 0x71c33580150a36 0x7fc00985591282)) (q (w 0x1acc2b1868c8a37 0x7fc22986bf0a1a 0x4c28d86bb03d2 0x148c24181ac8ab3) (w 0xa1c30888990a4a 0x5f417082a90502 0x5420581e90d1a 0xdb41fd41ad8d76))) (q (q (w 0x101426783ab0962 0xcc419b85a50afa 0x6b435e87371426 0x1aec0f485590836) (w 0x1ad435084530a36 0x7fc359868d0c8e 0xba20d6c6bf0026 0x113c01d832f0736)) (q (w 0x22641fe83fb0b5a 0x27201dc525079a 0x55401c8199093a 0xec4ff85cf03ea) (w 0x1844140806902ce 0x196c154873503a2 0x5412c868d034a 0xb8613582a68077)))))) (q (q (q (q (q (w 0x13e427e837309b9 0xa8c29b85b70882 0x7942e782e10506 0x1ad401d81e303ce) (w 0x143400a82290c8e 0xee255868d034a 0xa0c170c89d08f9 0x173a23ec2a9050a)) (q (w 0x78c0f384a5068e 0x1174237830108fa 0xec35e8403112a 0x191c35a848d087e) (w 0x1adc0d286bf0a1a 0x286a01dc6b30d1a 0x7a439b8331066e 0xec267c6bb087f))) (q (q (w 0x8a432386b50d42 0x1a3435f86b3002a 0xa0c50c403b8d72 0x191c35a82a9050a) (w 0x1a340d280150452 0x11144ee451b8836 0x78c0f385cf0ab3 0xec35c851b0ac7)) (q (w 0x1afc0d686b9099e 0x1a3432386b50d42 0x7fc35980150452 0x21ec4b4403b8026) (w 0x6b623f81b708fe 0x71c0d681e30ed9 0x6de12d836e835b 0x225422e830105c1)))) (q (q (q (w 0x6dc35e8403099f 0x6de14382830c22 0x1ad41548281050a 0x123428680150c8e) (w 0x1e9228dc68d034a 0x133a2d2c0151056 0x1af42018a1d03fa 0x143432386b50b4a)) (q (w 0x79434681a5091a 0xa040db41fd8a36 0x69428d81e503fa 0x1adc0d686b9081a) (w 0x5434686470d6a 0x13520d6c48d0a1a 0x110c23f873f11be 0x158c15441b7835a))) (q (q (w 0x29c208884883fb 0x7f414082870c22 0x1a340d6841b036e 0x7a443d41ad802a) (w 0xec0d686bb036f 0x1ac20fec1ff0026 0xe6c2be83fb079e 0x10d419885090a6e)) (q (w 0x11bc24b84390932 0x18441b7840f0aca 0xaa414282870506 0x191c35a86a104b6) (w 0x1adc00a86b30d1a 0x6b435d81e9038e 0x135616f8430899f 0x4f4223817d11ae))))) (q (q (q (q (w 0x4f634680150a4a 0x231c0be84d50779 0x96c282850909ce 0xaf444c87cc89ab) (w 0x4f424184d5088e 0x1a3415482870c22 0x20dc284413d802a 0x7f409e84ce89ab)) (q (w 0xec0d686bb03d2 0xb3a09ec01303fe 0x5b429b82030b6e 0x117439a81d1008a) (w 0x1ad435086bd0806 0x16520b6c1a50c8e 0xa0c0b684e1003a 0x1adc20682a9050a))) (q (q (w 0x1aec0f484ef0a1a 0x59c0e8401d8d72 0x1aec0f4842f02db 0x111c44d41fd835a) (w 0x10d424b41fd83fa 0x11bc0e88167085e 0x1844053841103fa 0x7420d89eb050e)) (q (w 0x4f435c81a5036e 0xec0d686bb03d2 0x4e0ff868d0026 0x126a00ec40308b9) (w 0x9c423403b8fb2 0x4f647284a0814f 0x8220d6c8330cf1 0x9344f141b78ace)))) (q (q (q (w 0x7fe33c862f03fb 0x18fa101c3c11289 0x7fc1e9868903fa 0x1bfc1e986ce83fb) (w 0x59c1fd81fd03ff 0x8c08241fd83be 0x1bfc41986ce8047 0x111e0f782a88413)) (q (w 0xa044cb89530dee 0x8e2267c1dd0362 0x9ea28dc16703ee 0x37c267851b11a6) (w 0x7f41d187550c7a 0x21d431744cf83be 0x1a41fd83d30cf2 0x1a2443a863e8a37))) (q (q (w 0x18f228dc0690a36 0x159e343856390ea 0xaa412481eb0aa5 0x158c3aa45a5854e) (w 0x133c034851b0746 0x16b60f387b48ac7 0x1bc43a466b835a 0x19ac344863f0e6b)) (q (w 0x18f403785668cd7 0x1cd431e466b8cd6 0x9a433583a30eaa 0xd5c25a45638ac6) (w 0x78c3da81ac8e6f 0x1d043da86888e83 0x20942a9474183c6 0x1d04104476d901a)))))))) (q (q (q (q (q (q (q (w 0x14d408b880c8413 0xf4c1fe83330afa 0x21d4035806d0d9e 0x1b9c32a86ff0c7a) (w 0xe841ce87550d5a 0x1ae2b182090746 0x54c2b1c0c90f65 0x66c0b381ce8e83)) (q (w 0x42c064827d0486 0xaa40a881530502 0x9a43d2c1e7039f 0x20cc31747418e82) (w 0x77c0c0800c8f9b 0x1a403782690f12 0x1d063c687cd0e82 0x152429c18108f5))) (q (q (w 0x214c006886782ea 0x227603787a49137 0x18fc44d88a384d2 0x22c23a0c78d0e82) (w 0x3443d889b835e 0x22960f1878d0e4a 0x1bc13481e3039d 0x22943e688ad84d2)) (q (w 0x1bc0e748b18e82 0x9a40f188b10c7e 0x228a3a0c741114a 0x228e1d1863d0a06) (w 0x228e45188a51159 0x1ac3a083a30c7a 0x256c4f1406b82b2 0x220413d48a590ea)))) (q (q (q (w 0x8d408581f7115b 0x9342e180df101a 0x20cc2e848b18b92 0x17842ef83a311cb) (w 0x146c0fe406b80d6 0x7f6104866b04d2 0x91c0ef816713c5 0x1a4417806f09da)) (q (w 0xe8c3aa863d10ea 0x177a0fec06b03fa 0x7f60fe84ed9162 0x20ca28dc08503c1) (w 0x9640fe466b8746 0x209c305406b80d6 0x20be1d1824d03fb 0x8d40fb887b04f5))) (q (q (w 0x7f445280df03c6 0x1814305888d0746 0x20be1d1882f104e 0x1b42452c2a104f5) (w 0x18fc06f814f0222 0x20bc458c6890c42 0x18f42dc86ce905f 0x1a1c0aa861f11ff)) (q (w 0x20be0358155105e 0x4920fec3a303f9 0x20cc2a3c52f0a8e 0x181c0b480710152) (w 0x8d40a9814f0c1e 0x93406f882713c6 0x18120fec3a303fa 0x22c41d181fd104e))))) (q (q (q (q (w 0x23fc34341fd84c2 0x20bc13481fd0c3e 0xfea417c06b02aa 0x77247fc3a30f26) (w 0xa540d7807910e2 0x23fc37f861f001a 0x90248fc78d0e4a 0x1fdc3bf492f90aa)) (q (w 0x3c43bd82a703ca 0xf9448f82690452 0x23fc37f861f052a 0xd5c448491f82aa) (w 0x20be48f882e9123 0x1fd430f491f80d6 0x24c612388ff0dfe 0x1ae0358155123e))) (q (q (w 0x22b448fc1f70469 0x77a456c63101be 0x256e0f18949810a 0x19ec3ab888d1159) (w 0x1bc0ea48ad8c62 0x1d940b381e712ef 0x964418878d047e 0xb6c019497984fe)) (q (w 0x14cc01f808b011a 0x5440a980dd01ae 0x1c943b2403f8a72 0xfc03782690117) (w 0xa4c151827d0aa6 0x3c43d8808d8502 0x82c352864b0da6 0x94c4bc820d0db6)))) (q (q (q (w 0x9a40f1850285b7 0x3c404689e10552 0x82c352864b0da6 0x94c2e9863112f2) (w 0x1b6c26684fb0dba 0x174c3188979041a 0x70c2d9408d8dba 0x1fac28a82a9060e)) (q (w 0x1b4019808e8b67 0xe7c01f83030612 0xa4c15185530a72 0x1b4c07882db0b66) (w 0x1fac1d386a50c96 0x25e410686db099a 0x9a4045827c8067 0xcc15387970502))) (q (q (w 0x96404689790416 0xce31885d30dba 0x49c01fc8310019 0x22b4019808b8252) (w 0x2360ac806b0dbe 0x1b7c30a87570fe9 0xb6e3c3814e811f 0x13da184c2410192)) (q (w 0x14042d986d910b6 0x14540f183e708de 0x13343f582a90a2e 0x1b4c184820d0db6) (w 0x185414a86a50c96 0x91c3fa43098dbe 0xc2636f86150612 0x2340aa8631011e)))))) (q (q (q (q (q (w 0x1a0a035c06b0dba 0x15242cb408d889a 0x23e0558361024a 0x21d44068041128a) (w 0x7bc04643618cf2 0xc092439f8b92 0x15f42a985490007 0x23c1cc82ad1406)) (q (w 0x92443a880d0082 0x105c0e1839f01be 0x141c28484cb0a2a 0xf4c1b0839b0742) (w 0xaa41da83e107ba 0x15240008002811f 0xf84501857d0aa6 0xe62000c3d307ba))) (q (q (w 0x1742001c2ad0562 0xffc33c88750112 0xac425840898552 0x92440680010566) (w 0x14541cf84170386 0x141c28484cb0552 0xf4c044839b0742 0x6153808f076a)) (q (w 0x59c0e681df04d1 0x6da044c1e300d2 0x1742047c1610152 0xa04000412580de) (w 0x6de097826104f6 0x49413481b10d91 0x54c04489ee8387 0x21b0c0df029e)))) (q (q (q (w 0x1ac0aa812f04c2 0xcec238899a8003 0x174424f86cb073f 0x5240328319062a) (w 0x6bc4cb850901f6 0x1a409281c304d2 0x70e13e815510ea 0x265c388816b04d1)) (q (w 0x8e4284883d089a 0x1a441988430736 0x1ac0aa81c310ea 0x6dc14080df03ee) (w 0x6de000806b02aa 0x1a0c13481b11331 0xaac0f181ef0f2e 0x3c40b2856b04ae))) (q (q (w 0x70e321867d09de 0x74a0d6c39b0359 0x70c2e443a783ce 0xa4c147827d036e) (w 0x1ac0aa80010502 0x32401b81048003 0x223400681ad029e 0x42c09481270262)) (q (w 0x218c2d240018002 0xe74199857d0af6 0xf4c41983fd0742 0x18ac311862f035b) (w 0xf862e181b78c66 0x431383e782aa 0x20f2000c06b04be 0x15c414b4501906e))))) (q (q (q (q (w 0x152644686888a73 0x168437c45718c7e 0x59c0e281df03e6 0x14cc2d285310ce2) (w 0x1b403782390a52 0x46c08b824900d2 0x1abc0a7823502a6 0x5542f086570dd2)) (q (w 0x165e0fb863f01be 0x16922d9c39b1289 0x20342d2c06d104a 0x165c13d828110ea) (w 0x195c37486af0da2 0x1a2431f81550bc2 0x9a2000c0010ae2 0x53c03780c90cda))) (q (q (w 0x15c612e810b02a2 0x39c1cd80230485 0x1e342b8800d11ca 0x554094813104ba) (w 0x4c604187c48047 0x141407c818d0485 0x5222cbc25d0a0e 0x145a338c27d009e)) (q (w 0x1c04154472587a6 0x6340c9844d03b6 0x34338828104e6 0x157406185091062) (w 0x5541068597138e 0x1d7a3d8c25d0f1a 0x1fae120823f01f2 0x97401187b18f62)))) (q (q (q (w 0x18ea011c00100d6 0x18bc4e083d310ee 0x1e340858129001a 0x18d4207846890b7) (w 0x19c414082730892 0x30c2848831001a 0x165c26589c70aba 0x9743c681f7041a)) (q (w 0x974011885b0fd6 0x1ec2011c06b0002 0x8c2f0863f0ae2 0x1ac0aa800104ba) (w 0xf9406f860a8003 0x9244234023829e 0x15c614a83b488d3 0x182a338c80d0c16))) (q (q (w 0x8c33847b1901a 0x1524000806b0216 0xa544e883b48047 0x1ac011863f0c0a) (w 0xa8413e40238002 0x3c3b182688a93 0x14c42a98529004e 0xa3c30386170c1e)) (q (w 0x15241da88750526 0x20dc28345498422 0x46c08b85488ce3 0x1e4c2b888a50c26) (w 0x7dc4524549901a 0xe6c28384cb096a 0x1874309835708aa 0x1e4c2a480df0ae2))))))) (q (q (q (q (q (w 0x152603580010046 0x182c14a83e50769 0x1526000806b0a92 0x22941e287f50c15) (w 0x8c0008549048e 0xf162b886048047 0xaf42a4c4510a11 0x41e2806a8ec7)) (q (w 0xf94302488d8046 0x4011888d1303 0x141a011c0011162 0x21dc30e488d8b76) (w 0xa0414a87270c26 0x1e4c0958057076a 0x22c612e878d0216 0x20cc4c6c39b1119))) (q (q (w 0x7dc106861d06ae 0xa0414a827b0c26 0x83445249d184ba 0x27464e883b493c3) (w 0x75a4ffc8b10f26 0x1b42502c167008e 0x83437e810b10ee 0x9742cc4a178f26)) (q (w 0x285c4ff863f0216 0x44443b4a1793fe 0x1e4c310c6210da2 0x285c4f086fd0c7e) (w 0x1ac000802313fe 0x8e4fb86628003 0x6bc098466381be 0x206a011c023142f)))) (q (q (q (w 0x14241cd80f913ce 0x14fc0bb8191132e 0x34331808504be 0x8e06f82110046) (w 0x8d4123898d0729 0x1b6c331c3570323 0x8e2e986c30046 0x7dc33d863101be)) (q (w 0x54c2d2814e93cf 0x1b0c469827b0502 0x18c4352864b0da6 0x1ac31880df13ce) (w 0x169600085d30cf6 0x18c416dc0df05b5 0x19ec2d2815513cf 0x39c00645a58002))) (q (q (w 0x25e412081291433 0x1f7423d49798f1a 0x9a42cb81750aba 0x18c44bc820d113a) (w 0x1694035825d0002 0x165e00085d302b2 0x1b0c10688910db5 0x32446947dd8dbe)) (q (w 0x9743ee8241114a 0x22460aa86150c62 0x169403580010b2e 0x287c25d842e8003) (w 0x165e3aa83fa80d7 0xfec19d83a30ded 0x110c03545a587fa 0x66c03783a680d7))))) (q (q (q (q (w 0x13564cb84d4874f 0xa3c0e148a580d2 0x70e1da88750526 0x70a4bcc4490861) (w 0xf341d38269114a 0x49403988248387 0x1a440684d504d2 0x21d4149828f0aa6)) (q (w 0x17542e285cd076a 0x168c28444d58b92 0x70c1e684d49437 0x21d445282688387) (w 0x70c2f08689074e 0x4fc09a827d079a 0x21d20e1c00102b2 0x6b436744d58112))) (q (q (w 0xe8c35686e70caa 0x82603484cf0412 0x82441c824d0acd 0x82439a82688413) (w 0x40fb83cd0b2e 0x93411a42098386 0x1a2437f84cf81be 0x13b40fb81c30412)) (q (w 0x5541f941c38386 0x18fa0e1c0010386 0x5541e2420987c2 0x18fc00083cd0412) (w 0xfea104c1c30c4e 0x13b631e83e18746 0x41e681c30412 0x4fc09a827a8387)))) (q (q (w 0x70c1f9c3f30413 0x159e12f81c38002 0x41e688390b2d 0x70c2b381f7048e) (w 0xf9e1f3863e8387 0x209c1d183c50c79 0x18fc31383e70c0a 0x41e683f30386)) (q (w 0xf161c389c68387 0xf141e6825d0ce1 0x1d021f3c0010386 0x228c2ef45678746) (w 0x1d0447245978746 0x5542cb81550386 0x5978386 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9298149907882778501207),(1,5839020054),(2,14794586003383372562438),(9,1523798),(10,12483739734),(14,517972787932512298),(15,1139547611231355057),(17,2776697338172261695578724997311214780508528662),(19,122406174417886809864421391),(25,5030500626594345531035634090377303),(29,9187451427389522444336),(31,100615582793866),(42,96768768655499),(51,130302598029450),(53,75264598474125005106340006),(59,163421989087055435124835434502),(68,3288653839),(69,842273746169585817),(70,1121524412534620214),(71,282270278373146871828672757766),(83,2028404384168196360188290884845583),(87,116010960470195),(94,13282196227155414196269),(95,9334899279739925307480),(113,83568655523888),(117,12215058583),(118,1099011912359174291),(137,85768014356507),(138,117570471193471488694116358),(140,1139543212648169648),(146,648567827518971919),(152,11745443979),(158,9298280541963551178928),(177,76473745636653573416362137),(178,1805998429646979106),(182,91812442529834),(184,1053944579198673062),(185,10847144912193243701290),(191,9298226493270062104711),(200,75259875414005870571700246),(207,264949393987766175309473398790),(208,76171513943029441339637846),(213,247605539200129040543652265994),(214,2535548817784124703974014016831505),(219,4612122915423689883665),(221,102264782405655),(222,133605830836370),(225,76169226537748858514710615),(228,1139547611231772903),(231,56524071292988162274746382),(252,100065759379479),(254,623978303797216113362186461231),(255,1135043453593067613),(257,28110883009826143105966107),(258,14757656497436332810258),(259,34458075451054643992690706),(260,995398333932773533),(266,508966138030718993),(306,2250768520160596975638),(307,2434136767347830231678982132613144),(308,1425454),(309,282280554316432100969234661418),(325,562982392370028573),(346,14499591248083033849922),(354,1468229558448218118),(355,133606435250206),(356,936859786657513607),(359,112434676557185976996626482),(365,702614324266852383),(368,307042983687564127608225759266),(370,136903225057464),(373,9335169527061636006076),(376,1486237360156401674),(377,1486246156249423882),(388,623978303834109601509538455583),(389,8966176081197418266670),(392,1139540462124204220),(403,139100838273117),(428,2028466291749516060052333485178886),(431,132505379938449),(432,26296165943673215158403103),(433,111612913737874),(439,9335174031207529119901),(443,139104932995102),(446,133605831123122),(447,8560117965864955469854),(454,544997683829080120),(463,563012083009724433),(467,94011398545425),(474,1121465033202303036),(479,544992733610573877),(482,9298262516566905512115),(496,66526963794007),(499,623997042331991185636910178391),(501,1040432681274704047),(504,136905573728423),(505,1135028614683050145),(506,1121465033202303035),(514,194620672491619),(515,100617126535310),(516,13282196226605725794342),(526,4169450606049607680039),(528,68725987057750),(531,270248416926547987),(540,508966138433773641),(543,20106865613481460347955352698192519202),(544,132502963495017),(547,7583793169),(549,139104933011672),(554,517963990832963606),(555,1094478076094898330),(559,20605488388510002600252167781001789506),(564,122105197386627707174248482),(569,517963990832963654),(571,309519165997517732023196090402),(572,277331515939669825596508438562),(573,828762948562706598),(574,307042983687564127608695554082),(581,1135039063265132714),(583,8965964399367460831366),(585,4243161012903637934105),(593,517972787932479526),(596,9335156016812576841904),(604,101167351095335),(606,1139547611231649980),(611,136351656362032),(615,544983387359035423),(617,96768768655375),(618,391843407439650847),(621,8634116660276386717862),(622,13724936101522781667380),(623,13724936103172250435636),(628,1139547609755197624),(630,1116946040076558366),(632,37783396483989134968823856),(634,4464621021529240969264),(639,10201538649),(640,1121523311076712540),(641,101167352119471),(653,96218677297287),(660,14351864145614343323654),(661,75264598447103406402150460),(662,14499438098204019736582),(663,14647012050793696149510),(664,1747451634491162658),(665,14942159955973048975366),(666,15089733908562725388294),(667,1842027226665943074),(668,307039355139028688265558638620),(671,96768768458887),(672,132503500677295),(673,517972787932577842),(674,3186971),(675,1825580289944514897476308764278790),(676,136903694819512),(677,1139540462124204088),(678,1787984031137497122),(679,3187043),(680,3187015),(681,1819509228529090594),(682,846779546028261515),(683,1089973376754573487),(684,132506654736529),(686,138554908754137),(687,842273746773524627),(688,1139543212715114672),(689,100617059246103),(690,1062978719843827886),(691,41874475133437981465073267397192507409),(692,297135834677153679078179749912),(696,1121465033202303005),(697,409875398806200345),(698,2028448957264014187361744988487686),(699,14647165200672710262850),(700,53332555776029),(701,14942313105852063088706),(702,15052993570294320398402),(703,3318109),(706,3187019),(708,32039338462675541940101126),(712,3187027),(713,563012082338586641),(714,134156727894228),(715,343045835717441510045518217776827971854367),(716,828762948695744538),(717,2515266406971510306941989988876316),(718,2454431560583041301546289728946210),(719,136904701657263),(720,62129655521297),(721,9298280542513307263160),(722,9150665977802995195921),(726,66524144853009),(727,76473745650166570851860680),(728,6789226075717418344477),(729,977328953398583327),(732,409875398537764893),(733,134697892593714),(734,9298244509318241714380),(739,13624279181),(756,116009685147786),(772,57128644878783260614418486),(784,76168082578382217273860127),(800,846779546028163211),(812,2069053394179905602635720538259522),(813,3959816221),(814,1116992766971658265),(817,75259875432023017860251670),(818,14905460158896376586274),(819,1058448728716075162),(820,563016480385097753),(821,563016480385097815),(822,101167352111254),(823,66526963793945),(896,131953073455153),(897,6980165667),(898,14832836817),(899,1117019159009239136),(900,50031738740758),(901,102816283074587),(902,1094503917638443206),(903,544999334170386520),(904,8855473062466563088465),(905,1080943081916342302),(906,247613398103517356856889933858),(907,12282380438),(908,3691380761),(909,14228791441),(910,50031738740750),(911,1058448728514674830),(912,20605488386034727095325729329261183010),(913,103366642720795),(914,563013731606028348),(915,1094478076094898346),(916,7583760431),(917,1080949679992873053),(918,409875398806396959),(919,828762948696744083),(920,101167352135703),(921,62128917250065),(922,391843407305367569),(923,522480784801194034),(924,1094477525801844870),(925,68723436617776),(926,30238650343438),(927,1139543212648366288),(929,1139543212648317130),(930,1139513522008596634),(931,842259452384133254),(932,102814874558598),(933,98410317701146),(934,100065961238662),(935,136351656362041),(936,1040432131183337622),(937,136345415245854),(938,136351656386614),(939,136351656443961),(940,1121496924475826326),(941,14315123807345938333762),(942,1139547611231617208),(943,136903694680231),(944,103366643826827),(945,1121515068699803832),(946,6899852479376994861102),(947,1058448728581857446),(948,1062978718233223343),(949,1139547611231699122),(950,16617195862006896854362036147413311494),(951,1139547611231748312),(952,1121524407836917846),(953,63227757748254),(954,132506654916783),(955,1040432130981970062),(956,138548934582331),(957,8389001245),(958,842269348726947979),(959,74957828291419568188260376),(960,1053905541636317214),(961,1089999759597133854),(962,1053905541636317280),(963,85768349671451),(964,102816149790859),(965,132505111232679),(966,842274297670213779),(967,132505715417264),(968,16644243545),(969,16912711773),(970,131955691233424),(971,3758481425),(972,6494024117452704669832),(973,68727262158877),(974,1035927975893524519),(975,2028404386284037923462672724082694),(976,247607957051759257103510880262),(977,97318524026966),(978,56524071292987611445075982),(979,55616491363022193669849224),(980,136349642858551),(981,9150422825756194070571),(982,8120664089),(983,16174973137),(984,6715317452202982998042),(985,100617059246230),(986,8120623152),(987,544997684231733304),(988,1139543212648317098),(989,131947838185489),(990,1139531660124684344),(991,1139544862318485724),(992,139102986403957),(993,139100838338653),(994,11745443982),(995,517946946456313882),(996,9334899240155627520048),(997,409860004838105105),(998,68725987016734),(999,563012083009683516),(1000,131951059410991),(1001,101167351906355),(1002,563012083009585200),(1003,16175169744),(1004,136903694680169),(1005,16712106200),(1006,623978303834213170556468191261),(1007,73446708122085549928800294),(1008,1094477526070509718),(1009,1094477526070542490),(1010,139104060383445),(1011,1035875196986581031),(1012,6715398548333900587023),(1013,9187307311656053514393),(1014,47830836396057),(1015,1094498968359362743),(1016,563016481593032760),(1017,563003285842837578),(1018,8389066781),(1019,8389361717),(1020,563012083009732682),(1021,1121528813870252208),(1022,132505111232617),(1023,1085481867526471705),(1024,32437673631766),(1025,16711876725),(1026,9596821526),(1027,62128917250121),(1028,50029859676182),(1029,102815746965565),(1030,47832447049754),(1031,53332421574685),(1032,14026547288),(1033,1085497266327126161),(1034,8966176068551893532811),(1035,9187577559523492823249),(1036,132506655146167),(1037,396364600662482975),(1038,8966176068551625236614),(1039,14831853656),(1040,563013732344275035),(1041,14315123789751940145186),(1042,122407096840658888262115334),(1043,68725987016733),(1044,14831853648),(1045,1515580),(1046,101167352135815),(1047,5111781294903777689417758699954263),(1048,12282175623),(1049,68725987041368),(1050,3959857177),(1051,14563418204),(1053,8486439133692984148102),(1054,136904701575321),(1055,8633913992245169700999),(1056,100617193570454),(1057,68725987041360),(1058,136904701657304),(1059,14905419600110645796898),(1060,136904701657271),(1061,127008760971399),(1062,297140974714950986839901093940),(1063,75264598474125004569256081),(1064,133605831155925),(1065,828762948562706567),(1066,10133692430),(1067,85218325913682),(1068,114905475416152),(1069,31074436817972990872533333455412060190),(1070,129206845006024),(1071,116560246309013),(1072,123615875086320927760302090),(1073,1842040973782655010),(1074,20106865608529699711243525526577840162),(1075,100617126535307),(1076,8633923006042299809963),(1077,1450040),(1078,132506990542904),(1079,73448811145479500027363354),(1080,1450044),(1081,9187564043217656315964),(1082,47832447049742),(1083,517964540790104090),(1084,10133692442),(1085,1548336),(1086,846779546095444138),(1087,101167351095319),(1088,1548344),(1089,96768768483463),(1090,50029859676174),(1091,563013732679901244),(1092,252561531298705554139634548742),(1093,12027736551604970209352),(1094,9187451427389656678450),(1095,8389091376),(1096,5111783770783819366690161079091287),(1097,103366642786331),(1098,486447590205251631),(1099,1090000317876617386),(1100,139103053611165),(1101,846779546028187787),(1102,6899911046507276787729),(1103,563013732679901276),(1104,1139543212648243404),(1107,1094478076094660755),(1108,127005942538390),(1109,102158438020457321854566470),(1110,1116995524139679831),(1111,2535598337803953645333984034848802),(1112,41875732650261048067467370422067798103),(1113,1094503917571219669),(1114,563016480385105980),(1115,1094477526137757862),(1116,14026547292),(1117,262473513392659557448776171530),(1118,136905573728345),(1119,1121530454144155708),(1120,1515568),(1121,132506923581645),(1122,14564352146),(1123,136903761952921),(1124,8633913992245169733770),(1125,1139541013624946888),(1126,8389091384),(1127,1089974476467519658),(1128,117570471175457090184601610),(1129,10402127894),(1130,136904768684215),(1131,136904701575351),(1132,1139547611097555160),(1133,8117414157133615882380),(1134,98410049232934),(1135,1139547611366039761),(1136,824242854582894726),(1137,3394610782210705514511),(1139,2535548808413842639672633712525318),(1140,139104932790485),(1141,9799082127),(1142,1040455770481934478),(1143,127005405601962),(1144,103366643761299),(1145,1139547611365736648),(1146,91812442529806),(1147,121509726724252),(1148,15089945614031377539106),(1149,10402127886),(1150,1135044011537137876),(1151,1134992876125298775),(1152,153824911840690535514680318543939280175138),(1153,20771621605574722358532351492748804162),(1154,1393959929388077116453983849704481997908934722),(1155,16712106073),(1156,1121528813937426640),(1157,91812979466262),(1158,1121530463808979152),(1159,16644776141),(1160,4026982425),(1161,30239925411862),(1162,98416425255046),(1163,68727060521007),(1164,2028404386888390116771249403281414),(1165,1040432681274695830),(1166,114905005301807),(1167,98410049232918),(1168,114905407954991),(1169,8892267480221159112840),(1170,684613670324084766),(1171,127008157278374),(1172,130306960687260),(1173,626471413319534461378024931483),(1174,4280162589091381600311),(1175,828762948695744526),(1176,9298276007572497244247),(1177,517972787999858726),(1178,127008760782983),(1179,68723436544017),(1180,55617339480852336189235242),(1181,522480785875066930),(1182,1139547611231699156),(1183,139104933011682),(1184,1139543212648358064),(1185,1089954680358510679),(1186,396364601467789343),(1187,85770296361021),(1188,96768768655495),(1189,8855139778501212889115),(1190,4611951761045194137642),(1191,1139547061408858300),(1192,1135043461848514738),(1193,1135039612953886896),(1194,8523143442064859005063),(1195,1094503917571063974),(1196,1094503917638443174),(1197,96218408607793),(1198,12416573610),(1199,127008760971335),(1200,138548934877277),(1201,837755298839748666),(1202,1139543212648366256),(1203,9297978721614351261750),(1204,1139547611231781052),(1205,8486321992267675230262),(1206,1139544862251368636),(1207,1058470170803527855),(1208,129205167136943),(1209,1053911039865626654),(1210,96768768532615),(1211,216198623187427345),(1212,136904701427878),(1213,1135044011536875687),(1214,1040455770549117094),(1215,128655344214191),(1216,702630267856855070),(1217,544997684567400495),(1218,1094498967956816050),(1219,1121528814205984944),(1220,1548473),(1221,73148646198803254827434014),(1222,9187307274266684833842),(1223,68725987057694),(1224,1094503917571219657),(1225,1089973376754573478),(1226,256735417947381774),(1227,15637799054),(1228,1135044011470176432),(1229,62129655382033),(1230,128658095595687),(1231,136126905203972540194209550650157849239558),(1232,14564303000),(1233,156546505898356639173873874174679359504390),(1234,1094498966211616915),(1235,133047350132758),(1236,1135040155125456982),(1237,1058449279075877039),(1238,7674638264414590042248),(1239,128658095661223),(1240,522480785270988887),(1241,1094477526137757873),(1242,9298249016208954138736),(1243,914334090999971996),(1244,18777373921608059924081185396179214370),(1245,563012083009683485),(1246,133056142172327),(1247,896317493198766215),(1248,1094477526137757831),(1249,1121523864255791257),(1250,101167351849095),(1251,9298262511619103187123),(1252,824254950485901447),(1253,842270998262898835),(1254,842274297670353043),(1255,1040432681274720431),(1256,41376014632534597574200718209625849943),(1257,1139547611231748280),(1258,100065758928919),(1259,1089954680828477532),(1260,3947868970543292342289),(1261,9150620988537844391975),(1262,132506721845393),(1263,4026916881),(1264,9298253490675684442266),(1265,391843957598109727),(1266,16616688737389692021116073640659664902),(1267,85768350130231),(1268,94011465785382),(1269,7583793199),(1270,101167351906439),(1271,16624574905800796888358939),(1272,1819518574713471010),(1273,623985859804967667872587481233),(1274,136345213657136),(1275,25840603807761),(1276,9187307279764041465885),(1277,936836693155233932),(1278,1099011913835569335),(1279,5111783770783819344172161600069719),(1280,79170608947215),(1281,122408351372412926619615298),(1282,752126978106179595),(1283,1121528812058116249),(1284,123315045737123898500644930),(1285,828762947891437703),(1286,1040432681274515591),(1287,837770698042949747),(1288,136351656362044),(1289,15089945614031847284770),(1290,842259452384067718),(1291,12550791307),(1292,824242854582960266),(1293,1135044011537268920),(1294,481918149437308975),(1295,1121530463808970936),(1296,1139547611097571481),(1297,1121529913650503855),(1298,96217066496138),(1299,129758144340138),(1300,14563647574),(1301,136905372663992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076223,get4 s2076223 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076223 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165c2f085670dfd 0xf9c12c81550386 0x27fc0e145678386 0x165c31086fc8b2f) (w 0x159c0e1820d079a 0x20bc0ac41c38002 0x159c49881c30ace 0x70e00083f30386)) (q (w 0x70c1e683e709d9 0x70e00083f30002 0x37c0fb81550045 0x279a011c1c30c62) (w 0x1d92011c0230386 0x90c13e82690302 0x3e409f8135113a 0x224428381590ba6))) (q (q (w 0x19ec10583c504ba 0x40e186310046 0x4fe0e188ac8047 0xc240aa81350065) (w 0x1b7c01186dd027e 0x8e00081c30c62 0xfca019c2db0cf5 0x129a000c0010046)) (q (w 0x8e1a3844d03ea 0x17aa09fc0630579 0x17920e1c7a90cba 0x17ca16dc9d501a6) (w 0x2ac2a343c59066 0xfce0f8840687cf 0x101e0ba884103bd 0x9a4276c9eb0d95)))) (q (q (q (w 0x4d425e82168acf 0x21d209ac299024e 0x18bc2cbc679024a 0x1cdc2ee465d84d2) (w 0x172433185dc8ce3 0x9a412f83a70eba 0x112c10b474183ee 0x74a3b2c0010172)) (q (w 0xe9c2e447a98336 0xe9e134874101be 0x6e40a4848300c9 0x149410b800b0182) (w 0x11441bf4741897a 0xcec1fe482f84be 0xe9c41788989073 0x55413e865d0e82))) (q (q (w 0x41232ec39b0532 0x139c10b885f016a 0xe412f87db0eba 0x20be1ac84b4816b) (w 0x1cc30b86070c3a 0x53c0a981110236 0x197609a865c9123 0x432e80b502b1)) (q (w 0x203c305465d8736 0x24aa452c6791147 0x18ec27089d30852 0x2294406862f08e6) (w 0xd0441d832d057e 0x3f4003807b118e 0x5644db83b9076e 0x2e409a87650256))))) (q (q (q (q (w 0x4085827704ea 0xa641d3827c8853 0xee444c8740874f 0x55413e8597074e) (w 0x14923b2c2690532 0x24a44b448a5903e 0x120c45248ad897a 0x2c46388a58372)) (q (w 0x2d41db88ad042e 0x8c2b348ad84fa 0x24a6456828111cb 0x289a456c8ad0001) (w 0x112420688c70906 0xedc27089d30b2a 0x187406f86629257 0x24ac1fd83d50c12))) (q (q (w 0x22b413980b501fa 0x43b281591252 0x2d632e842903ee 0xa6413e881f0e81) (w 0x203c30240fd82aa 0x3f43a0c62f0cc7 0x19740008429016a 0x55439a85d2816b)) (q (w 0x16e430a40fd8cf6 0x3f633d80fd0853 0x9a405a86310d86 0x231c12f8762816b) (w 0x148c27381b90906 0x82413c87610a4a 0x97c082465d8532 0xe3c1e347638072)))) (q (q (q (w 0x2cc05687628ecb 0x2b613d87610256 0x37c34148ad8736 0x8c154814f03d2) (w 0x24a614082690216 0x41242ec85d08cd 0x1c00580ef018e 0x103c228885d0372)) (q (w 0x20f428484e70a3a 0x9fc01c825f0fb6 0xe6c456844b1252 0x24a64f58638915b) (w 0x26de140893186ee 0xe6c13488ad015a 0x10a6214867a915b 0x19ea019c0330c61))) (q (q (w 0x2b446388a5101a 0x9ec3b0810b04f2 0x2b43a08630815b 0x203c4f5861a815b) (w 0xa0413488e50046 0x56445680ad0066 0xce00080b50cba 0x2b62e881250f49)) (q (w 0x88448040b584d2 0xc39485c50baa 0x176c0a982a900de 0x90c064815300de) (w 0x9a4226818d0fa2 0x974284843502aa 0x18bc39b863a8e83 0xe841ce87408f4b)))))) (q (q (q (q (q (w 0xe6c28384cb0f4a 0x22960fb820d04ba 0x229444ec89d0ba5 0x7dc0aa82690f4a) (w 0xe6c28384cb041a 0x1d02452c03304ba 0x1c441e783970582 0x90c1ff83fb0192)) (q (w 0x2d446b844d031a 0x2d60aa825d0a12 0x19c61ff833b0ce1 0x1f4433889770bb5) (w 0x2044253471184d2 0x61c28284cb0e22 0x90c0b380ad031a 0x97413480b501f2))) (q (q (w 0x227410681f702aa 0x22940aa825d04d2 0x132c3d240ad8066 0x19c431c40b58a0e) (w 0x149429184850996 0x2d41dc88c71132 0x229405686310c5e 0xcc12e81f7041a)) (q (w 0x2b60aa80010532 0x20b4338c7610019 0x414c80ad0e23 0x2b6019825d0f1a) (w 0x126c25a83311345 0x7a40e7807300e2 0x1a8c36680230d96 0x7dc13486c50c92)))) (q (q (q (w 0x10d428384cb041a 0x238a3a0c25d0a12 0xc141fb8891071e 0x7a40e784970936) (w 0x252c1d0820d03ee 0x10d428384cb029e 0x21721c7c39b0a12 0x3241c7485d9196)) (q (w 0x9a43a080230ec6 0xe6c28384e710be 0xe3e1ce83a104ba 0xe3c36187370db5) (w 0x9741cd85070996 0x1c523a0c20d03ee 0xcc4148828d07be 0x159c1ff83fb066e))) (q (q (w 0x192436280230d96 0x56436186130d46 0xf5439b861c8ec7 0x8340fb889187f6) (w 0x229612e85070996 0x7dc1f884cb1121 0x3e412e8243041a 0x7dc4464891914a)) (q (w 0x20ea446c20d0db6 0x22a40bd800d05ee 0xee446383410486 0x1a40a780c9111a) (w 0x1b6c3c38357110a 0x1d043b188910c2a 0x56412e878d0002 0xbde019820d015a))))) (q (q (q (q (w 0x18141ea88370169 0x83417b86310c5e 0x2b4019825d03ee 0xce019825d0fd6) (w 0x1aa056c16b03a9 0x287c284855d030e 0x1aec35b81a10ee2 0x686123879680d7)) (q (w 0x19dc2c980ad00d6 0x1b04134806f03ce 0xbde12e81ce80d7 0x9a403781e700d6) (w 0x1d063d4827c80d7 0xa6403781e7026a 0x79c037806b05ee 0x1ae13481550b9e))) (q (q (w 0x20ac308829513f1 0x1d6a09ac611052a 0xdac17f807111a2 0xb5c1e383c9110a) (w 0xf540a783fd07f6 0x1ad435082f78222 0x1ac435987638c8e 0x1ea633b86110c5a)) (q (w 0xdac17f8073133d 0xf1c1e4888506ba 0xf541fe83fb05ae 0x83435e835d8222) (w 0x9a403586110f52 0x1ac432386b50d42 0x1ae01986b30c5a 0x21cc14088fb04f5)))) (q (q (q (w 0x164c05686bb0d6e 0x5542e781e700de 0x4d435883d30c5a 0x9743f541358d66) (w 0x1b0409a86770f53 0x4d6035803304d2 0x19dc13487630c59 0x19743f5c6110d62)) (q (w 0x1ac09a87a90d66 0x133c33c40338066 0x177a035c62f0d9e 0x8d40a9824d00de) (w 0x6fc2a9413581be 0x1e5c0e9857b04a6 0xaa41e883cf0672 0x1a1c0f383fb07fe))) (q (q (w 0x19d42e487e90eaa 0x9a409a867d0c86 0x16b42e1413583ee 0x4d431384cf8c7a) (w 0xcc0fb806b02aa 0x93430f413584d2 0x37c0a782350222 0x154a3d4c1f70cbb)) (q (w 0x1ca415482530522 0x1d54451483783d2 0xe8c40747a98f52 0x1ea431e880f8c0a) (w 0x7dc019806b026a 0x79c0d081ce80d7 0x9a42e88125026b 0x1bdc23f86f28f53))))))) (q (q (q (q (q (q (w 0x2236037813490e7 0x20bc2ee48918bbe 0x1bc03980710b8a 0x3744128846905f) (w 0x73c0a885cd0b8a 0xb64417813502a6 0x13dc1238253082a 0xf4429184cb09f6)) (q (w 0xe8c1fd83ff079a 0x9a43d48891026b 0x1f0425a44158532 0xe8c1ab83fb079a) (w 0x105431e862f0c76 0xcf220ac1550532 0x15ec15a88370b1a 0x148c26584f705b2))) (q (q (w 0xffc1e683df07c6 0x192436282b587f6 0x163636783a30d46 0x206422780511075) (w 0x7d420889dd0132 0xffc2b3832f08fe 0xe4418800d00f6 0x21c105858d0502)) (q (w 0x9a410686cf0746 0xcbc0fa84a480a3 0x11aa04cc3ff0ace 0xa0404c458d85f2) (w 0x184c1d18051129e 0xfa028c20d0d9e 0x1bea01fc46b05f2 0x1b9c32a861f06ba)))) (q (q (q (w 0x193c1ae40998d5a 0x1bc430c86e10d4e 0x193e15f847288d7 0x1a430e82f9065a) (w 0x73c1ea800d065e 0x186a353c3fb07fe 0xfec35383d503d2 0x82c23f82591062)) (q (w 0x1a9e10680990746 0x12dc16884030cb1 0x185c30e835708e6 0xf541e883cf0c1e) (w 0x11ae23583fb07fe 0x1a9c4a78273007d 0x14404c83a308d6 0x82c0fb800104d2))) (q (q (w 0x83420a8159041a 0xcc00081f700d6 0x18f4407862e807f 0x83420a803f00a3) (w 0x401981f700d6 0x177c2d08872807f 0x1ccc37a406b88de 0xcec34144158bba)) (q (w 0xe8c3da83ff0b92 0x114c23f87d100d6 0x149413c87610372 0x9a40aa82090532) (w 0x1ed4044815280d7 0x135626a82aa8b43 0x19e432cc24d13c6 0x187a370c62f0d9e))))) (q (q (q (q (w 0x1a1c31e86f185ee 0x9a435686e70caa 0x79410f85388f83 0x1ed427d82a70cba) (w 0x181c30b824d0a1a 0xe8c45183a30b72 0x1f041d186630cbb 0x1f06370826904c2)) (q (w 0xfc000803300d6 0x18bc0aa87a880d7 0xad414085668f53 0x1a8c32486c504d2) (w 0x27740c6823e8acf 0xaa415381e3048e 0x9a415a85670502 0x184c35186490d8a))) (q (q (w 0x6d42c642b5810e 0x1ea415a81588b1b 0x401986cf0746 0x18f215ac06b007e) (w 0x1cc422a47a99122 0xe8c20a84fb048e 0x11fc23081bd0f52 0x149426581270372)) (q (w 0x148c13d82790ec2 0x9a40aa82090532 0xfec3b2814e8413 0x4443b0c3d5082b) (w 0x1ea631e861f0ecb 0x9023e8c1110829 0xf041ca480f84b2 0x20de1fd814f105f)))) (q (q (q (w 0x198e1d186630746 0x8243d4880f0192 0xcc01f806b056a 0x22342e9403f8002) (w 0x21ea035c26902aa 0x132c2688523108e 0xf1c25a8027079a 0xd5c0a780d7110a)) (q (w 0x9a40fb820d0db6 0x1b0c352864b0da6 0x82631887870c2a 0xaac153828d108d) (w 0x22141208027048e 0xad60a780c901ae 0x18543c382098412 0x1b0c36e80fd00d6))) (q (q (w 0x1b4c32586a50c62 0xcc1348001007e 0x55417b86108003 0x1a8433b85ad0b9e) (w 0xfe35f86470d6a 0x173a035c2951169 0xcc42ba40fd8b5a 0x1ac401f862c8f53)) (q (w 0x9a401980010d66 0x18b444685ce8067 0xfe01982690002 0x554308811110f1) (w 0x834407862d0d62 0x554308835d0d7a 0x1ac43168033007e 0x1a8435a86470d66)))))) (q (q (q (q (q (w 0x9e2000c2690002 0x7d4250403390d2 0x10d41bf403f889a 0x11240b1859486ff) (w 0x97c3ed89d3076e 0x288401f416389c2 0x177c12685c8807f 0x224612682a690d3)) (q (w 0xe40fa84450331 0x8e4123816713b6 0x228e34381f7046a 0x229627d87c307f5) (w 0x27b2456c45111e5 0x235e12e88cb81ce 0x1742471c3a31149 0x217a472c5e107a6))) (q (q (w 0x263c31f48f38716 0x252e029812a9203 0x25de30d81110d95 0x79c3cb899503a9) (w 0x1b9c32a86f0931f 0x6fc29c46f18d5a 0x166e362859a933f 0xaa40e98253133d)) (q (w 0xf7c2be499f8f2e 0x224431e43df87c6 0x23d412143e38c4e 0x66c0b381d691eb) (w 0x267e0f3899e9347 0x1ae309806b0da1 0x9640fa878b0485 0x276e08e84148f17)))) (q (q (q (w 0x1a4c2e581ad0d3d 0x279e33986450d16 0x172a4fcc06f131d 0x1fa403780df0e12) (w 0x21d433947e984d2 0x9a42cb87e90e3a 0x289e00089ff8026 0x27920dbc1b70c7d)) (q (w 0x364070822f845e 0x18ec1ab82010322 0xa0c3cb824706de 0x79c0db82a90502) (w 0x18cc31785c30c52 0x18c431386230c56 0x4c1348159144e 0xbdc30641b78002))) (q (q (w 0x191434586930d1e 0x37c4004a278ce6 0x1ec2516c6790c26 0x28b44ed811d07aa) (w 0x1a423d8c269144e 0x19ec513c6c30e5a 0x18ea3d8c0130f62 0x9b445f820109c2)) (q (w 0xa1c1ea83b50c7e 0x18bc30286290226 0x5543d886310c4e 0x18e2089c001036e) (w 0x22fe0f481b786ee 0x18f431f83a30f99 0x18a439a85ca945b 0x27dc2e84a2f8ce6))))) (q (q (q (q (w 0x133c06f872d13ef 0x189c3e585c8899f 0x9a451784cf0cf2 0x133e00080130226) (w 0x1b8438485b90c19 0x4743b04a2f81be 0x19cc30586790ec3 0x28be0098a2f0cf6)) (q (w 0x189c31482871121 0x55451786050c7a 0x44e0008113099e 0x133e0a980c911e9) (w 0x18a403788f584ba 0x9a408985cb03ce 0x1f443064a2f8002 0x1a3c4b1c9631463))) (q (q (w 0x55431480131467 0x276a517c001145e 0x1bc0928a3591ca 0x28d651a85d0946f) (w 0x28dc51a81e7099d 0x12d251cc25d04d2 0x264c0b381d104c6 0x1774131c4cb06ae)) (q (w 0xaa414084bd0a46 0x28f612e8a2a9477 0x3e412081f704e1 0x28ec38081cb147a) (w 0x49408e89db079a 0x3e612e826900de 0x23d40f3871d0ba1 0x4c1348a3901f2)))) (q (q (q (w 0x3e651781130002 0x1b4414581f70b61 0xa2e3c989db0c26 0x9a40f480230d95) (w 0x18722d8c6130cb6 0xa0425e852304c6 0x8c30d42638552 0xf341ea826303d2)) (q (w 0xa2c131c5b113b6 0x4c13480f902aa 0x28bc089825d0002 0x18fc48083f481f3) (w 0xff4140832687eb 0x6dc19d82a91336 0x196c30241b78b86 0x22fc0db8155064f))) (q (q (w 0x9a451780f907ea 0x11bc3c9851881f3 0x1b642e984a502aa 0x78c49081e903ce) (w 0x6de36f82890552 0x174c0f3806f099d 0x288425245b184ba 0x78c49081e90db2)) (q (w 0x55430a82870552 0x44c13481b70b62 0x18c400080f90d22 0x4bc4cf40f981f2) (w 0x9a42e5815900de 0x1a3c41986930c8a 0x6dc0aa8962836f 0x4c34e868f0746)))))))) (q (q (q (q (q (q (q (w 0x1b420dbc0f90002 0x79c15482890e3a 0x1b3a2d8ca35146e 0x25844ed806b80d6) (w 0x133a380c5b102aa 0x148c26584fb048e 0xe8c14083fb079a 0x49609282a90d9e)) (q (w 0x1c5247ac7cb0bbd 0xcdc2e685c50baa 0x23d41d183ff0e66 0xf3c1e88283050a) (w 0x2764439471593b6 0x17544f248f58bbe 0x1f2c0b385cd0b8a 0x32406e80d70486))) (q (q (w 0xe8c27d814f048e 0x148c29284cb11ea 0xaa414082830e2a 0x49408e89db079a) (w 0x9bc1418846824b 0x35c38e81cb004e 0x17542e8811d029e 0x4940f385cd0b8a)) (q (w 0x1c5616888aa824b 0x154a455c65b0c25 0xa0c142871d004e 0x23d60a782a901ae) (w 0xf5430786170c0e 0x181e455811d13b6 0x11fc36481a504dd 0x1b2c143810f094a)))) (q (q (q (w 0x7a40f18613123a 0x183e151826e821f 0x186421a81a509fa 0xe8c1a3811913ba) (w 0x276c1ea861f0c36 0x78c0f4810f023a 0x1c0409281550c0e 0x40098269036e)) (q (w 0x1c720dbc0f90226 0xa24447826f0396 0x1d2c15a4617823a 0x55430a8287056b) (w 0x1b0c08e87cb0ba6 0x1b4c32586a50d22 0x40098269036e 0xa8c45241138226))) (q (q (w 0x68426741b78502 0x186614285528343 0x1e5c154857b04a6 0x5542e181e70672) (w 0xc0c1ea83cf0c0a 0x18cc1d183ff07f6 0x18f431486230c56 0x400982690c5e)) (q (w 0x44c318811301f2 0x3e64de89928003 0x19c2089c4430a11 0x15a2338c20d1382) (w 0x37c33c45698cfa 0x88412b47018d62 0x15b415482ab0e97 0x3743218675104a))))) (q (q (q (q (w 0x2b433b48ab81be 0x5440f384ef1156 0x1bc07881530e02 0x42c0f38740923b) (w 0x14023a0c06f02a2 0x37c33f87410c12 0x247403781530e02 0x14044c786768a03)) (q (w 0xc4424f450180de 0xe9c2218a210772 0xa4c05e85e10bb6 0x5ac15485310bae) (w 0x8d411c83610492 0x14a42d481f70336 0x45c412827b04fa 0x1744277814f0216))) (q (q (w 0x37c2ea85c50b9a 0x1cc28085cf0b92 0xed21b0c26900e2 0xa0414c85e111ca) (w 0xe9c1b08152874f 0x14042e785c901be 0x79c0d0436184d2 0x45c2ba444380de)) (q (w 0x105416b82ff073a 0x210c41985018fe6 0x17342e885e111ca 0x16ea2ebc5d50b8a) (w 0xf34120852303ee 0xd5c0a784150192 0x11540fb898c8b77 0x16ec085814d04f6)))) (q (q (q (w 0xd5c03980710bae 0x268c13e45d78ba2 0x544064810b0486 0x19c42ee85d702a6) (w 0xe9c2e7825d0f1a 0xd8613483610886 0x1d521d3c70113ed 0x175e0378833131e)) (q (w 0x19f4321899f0d0d 0x1bc097826113f2 0xa6445245d78bae 0xe8c12688330bc2) (w 0x175c2e785c90bbe 0x9a422183a7874e 0xa6405f85de8baf 0x4d205fc8330bc2))) (q (q (w 0x19c42ee85bb1126 0x178414c80bf0f1a 0x17442ef83a31066 0xd841d385d70b9e) (w 0x21d433c40bf84d2 0x182a1b0c06f026b 0xd8439a83a7910a 0xd8605f826900de)) (q (w 0x17542e482f70b81 0xd842e885cd0b8a 0x2fc3f580bf04d2 0xd862d686be85ef) (w 0x27f22ddc44304d1 0x1726270875d118a 0x173c2e887650b81 0x2fe05f82f70b76)))))) (q (q (q (q (q (w 0x1c8a17bc0230df1 0xaa40a781d10502 0x17360b581e90b77 0xed42dd82a313c5) (w 0xf9e1f389448baf 0x151c05481cb13dd 0x1cc130814f0b76 0xfdc01d40a980e2)) (q (w 0x4bc054403b8736 0x19e40b586a30c92 0xe6c41e40a982a6 0x53a39ac6c70e47) (w 0x1c439a83e787ce 0x1924097826100e6 0x54c13486790d46 0x2a638082690152))) (q (q (w 0x1ea239ac16b0b75 0xe8420a83fd022e 0x19d4321867d073a 0x1c403985cd07f6) (w 0x16ec20e84b08e83 0x1a1423784cb06ae 0x1a2425e85250a46 0xf341e985cd0c12)) (q (w 0x10760a981e90e82 0x15f42e6c3a1100d 0x14d420a83d1079e 0x37406b8071029a) (w 0x37c33a86430cfa 0x182445581508c13 0x13bc07881e9083a 0x78c01c809c883b)))) (q (q (q (w 0x1d061fe85bb065e 0x9ec42382990dd1 0x5840fb821b104a 0x42c11c89e30006) (w 0xf4c3d4c14f0b76 0x1cc034816b0e82 0x1fae01186828e83 0x1d060a9841d0e82)) (q (w 0x10743a080df0fd5 0x27c420b8820883b 0x169c05e876d052e 0x14a429982490ade) (w 0x45c0ae84d50006 0x9840a785bb0552 0xa5e0f4807100e6 0x9a420e812f09de))) (q (q (w 0x1ca42b6874a8adf 0x7a40a782a9104a 0x3c42b786430cea 0x15be134807309de) (w 0x1db44f884170a25 0x175c0ae84d5104a 0xf4c1da828f0526 0x22b22d3c003029e)) (q (w 0xcf4284850705fa 0xfec1fe839b0742 0x514060821685fb 0xbdc1b782fd079a) (w 0x91c2c5828104f6 0x22426a85290552 0xc2d387a902ba 0x21c0a7810b022e))))) (q (q (q (q (w 0x1fac134807100e6 0x85e0a980a90ade 0x9a406f86090fd5 0x8840df856885ef) (w 0x190c15482ab03a6 0x1a0c1a387fa85fb 0xbdc17e81e303d2 0x107410b80df0cfe)) (q (w 0x2a4277826901e2 0x2f412485528153 0x20940b587290b52 0x7a4154814f0b76) (w 0x1ca4124822e842f 0x7a410b82a901aa 0x85e01186ba81ab 0x1a8427780d581aa))) (q (q (w 0x1cc35886470d6a 0x352117c67704d2 0x1a84277815301b6 0x8bc35886470d6a) (w 0x2a613480a90cee 0x37c2dd846913c5 0x924148853081ab 0x35404484d50552)) (q (w 0x53c08680270a52 0x184c06f807100e6 0x9a436286490d46 0x37c2dd8268821b) (w 0x20340888296845f 0x9a40f4822f02d6 0x25da117c0df09de 0x8bc40682918046)))) (q (q (q (w 0x1d94305410d821a 0x21d4086c10d0cf2 0x8be05f80010152 0x43411783a70cf1) (w 0x43600080bf0152 0x19dc35887630c21 0x4054810d045f 0xf9a054c0bf04d2)) (q (w 0x192435186cf0746 0x43606f812f04c2 0x37c3da8735052d 0x64c04e429783d2) (w 0xa04451827a85ef 0x209406a80890552 0x1cc06f814f0216 0x1bdc32a86e70d5a))) (q (q (w 0x35609782970746 0x37c0a7820307f5 0x1cc038810d01aa 0x35606f815304d2) (w 0xd6429a80d70729 0x132c27b82d90afa 0xf341e883cf0a46 0xa64086c3fb07fe)) (q (w 0x1cc03888330d12 0x19d4321867d04d2 0x46c08642038cf2 0xa640a980dd02a2) (w 0x1a1c10188330d12 0x190c33a86790eaa 0x2a405f80d50cfa 0x208c468823681ab))))))) (q (q (q (q (q (q (w 0x22d43da828f039a 0x8da101c07107a6 0xbfc1e442978b42 0x1d6c17ec3d107fa) (w 0xeac14b814d11a2 0x191c3588071075e 0xa6445286a10d6a 0x1ad435082030d82)) (q (w 0x542101c6b10c8e 0x1ed41478847104a 0x14e21d3c3d3116a 0x277421a82a7077e) (w 0x78c0f481e50d76 0x54c06d83a70556 0x19dc35f874f0406 0x1a8435a86470d62))) (q (q (w 0x984134812f01aa 0x1bc206ac0a9017e 0x9a437087c103fa 0x1a1c32e81fc81b7) (w 0x98413486e101b6 0x9a405480d5045e 0x90c338897a8153 0x53c15480c90502)) (q (w 0x356085825d0f1a 0x105206dc9c10019 0x7a436586f907a6 0x59206ac10b01aa) (w 0x209436286d10526 0x15ac2b6814f0006 0x57412182570192 0x8840cd81d102ce)))) (q (q (q (w 0xaa4140872904fa 0x2520aec1e90452 0x36c02f8039030e 0x140206dc78d116e) (w 0xf4c421883306ae 0x1b8c35486f90dea 0x5760ae86cb0ca2 0x57206ac02301a9)) (q (w 0x3c406a815d8046 0x36c038807309de 0x27ea06ac25d00d2 0x17c42180db865e) (w 0x1ac436088d7001a 0x1e34134806901aa 0x11c0ae40d584ba 0x544121816703ae))) (q (q (w 0x13bc0a980c901ba 0x974078892f041a 0x133c0f4821682bb 0x35447d815d04ba) (w 0x1e343a340d584d2 0xd1444c415d84ba 0x17c03d814713f6 0xa6446b815d001a)) (q (w 0x35612e878d01aa 0x1b420aec20d0b31 0x42c4b088b1082a 0x1b343e8861c82cb) (w 0x75c4e8862083af 0x3544b0816513c2 0x59600080bf0152 0x59430885710d81))))) (q (q (q (q (w 0x2fc05480d512c2 0xe3c39841658002 0x75e12e83fb029e 0x7a401d80db07fd) (w 0x42c0eb803b84d2 0x1e34095804d00f6 0x8c39540db84ba 0x42c0eb80db03fb)) (q (w 0xe3c13d40db8002 0x80e15483fb0502 0x149401d804f00cd 0x133c140806904fa) (w 0xf3413481e90552 0x97413481e90406 0x7f414881d68077 0xee06d80010076))) (q (q (w 0x191c358835d0c21 0x36e35e86a10d6a 0x3540b285c90076 0x9a4000825d0f1a) (w 0x255201dc0a9017e 0xd4073807f030a 0xf34139814681ab 0x61c1fe805d047e)) (q (w 0x25c04a832f063a 0xe4006805f00f6 0x22c12c878d1196 0x105447f86ce80bb) (w 0x1c9a045c0db12c2 0x1aa0b2c2471102 0x42c0ae406b92c2 0x59602b816483af)))) (q (q (q (w 0x4ac07281890abd 0x9a404581d702ca 0x11b417541658216 0x8fc2188275081e) (w 0xd1c19081870326 0x57401c8097012a 0x1ec02b804d00b2 0x594085878d0256)) (q (w 0x2a401d805d04b2 0x3202cc001017e 0xe1442f415d8f1a 0x39c416810701fe) (w 0x22e41964035806a 0x9fc206805b0856 0x83445b81bd102a 0x57403d878d12c2))) (q (q (w 0x23fc30f4165806a 0x22c03581110c22 0x174134825902ca 0x405f80a90076) (w 0x20544d7406b80b2 0x22e10688b7037a 0xffc2b3832f1245 0x21c30986cf0746)) (q (w 0x3243e9846a82cb 0x59404c86630746 0x1a9c0b2409984d2 0x2642c681b504fe) (w 0x1ec045803901b6 0x9a43c68035001a 0x164035825900ba 0x2a405f80010076)))))) (q (q (q (q (q (w 0xee4318a08806b 0x1e640c985a311a9 0x4b202cc25d0072 0x54202ec0070012) (w 0x1ae13485970fd2 0x4b41a0807b13f5 0x41c0608137118e 0x1743a6803901fe)) (q (w 0x26641986888117 0x4c085808b00d5 0xd4000808b84be 0x1ac08e89e68153) (w 0x1f6a035c2690b2e 0x27cc0a283b7070e 0x36e47589fa817f 0x97c03f82f71385))) (q (q (w 0x36c031805f001a 0x4de009806b0072 0x4da0b2c0c1017d 0x59405f80c30e36) (w 0x4c000806b053a 0x141a035c0a9006a 0x2a64638509115a 0x2fe054806301b5)) (q (w 0x231c44c80630285 0x30401c81090772 0x139c28340bf817e 0xd141a082bd118e) (w 0xa9a05fc0bf026f 0x97c05f416584ca 0x403589ff0116 0xa740a3406b806a)))) (q (q (q (w 0x172c2c9868e8117 0x2fe51c869f0d32 0x281a0ebc0531075 0x12ec4c941fd84ba) (w 0x1fec0c38849047e 0xd8c0eb4203943e 0x1cba0ebc05d025a 0x80c41d42178172)) (q (w 0x2fc0fe82b7067e 0x4b4029836300ba 0x40a101c25d042e 0xd1415e80c310f2) (w 0x80c4fd8341118e 0x85c096804d00a6 0xd400980010216 0x682026c06b04ba))) (q (q (w 0xc64045405380de 0x7f419f87d7062e 0xe1c0a2408b817e 0x141c22882bd0186) (w 0x974463829d0a12 0x30414e89f2817f 0xaec1a0806301b6 0x4026808b017e)) (q (w 0x13603580350026 0x264a045c25d0151 0x2a6284875d031a 0x2a449582190b31) (w 0x85c09680570216 0x6344e940bf84ba 0x904121821901b7 0x34030814301ee))))) (q (q (q (q (w 0xfb412e80a91062 0x90c0c580fe80c3 0x18603080c101ca 0x13412e808b017e) (w 0x13603580350002 0x1ec2030c25d00c1 0x1a3a035c035009a 0x97414589611462)) (q (w 0x18340378884817f 0x1702096c5cb0d1e 0x17020d0c2870886 0x6844ef85d10ec2) (w 0x28ca096c269025a 0x974134812d04c6 0x4c026806b017e 0x19ac34e404d806a))) (q (q (w 0x19e2035c69f0d1e 0x1bfa05fc6890c2e 0x1e7a096c88f0f6a 0x27bc00186c50c92) (w 0x1c40e681cb023a 0x37c0a9814f00e6 0x2fc09681a183ca 0x2fe009826900d6)) (q (w 0x4b633986590d39 0x53c3da811d0d9d 0x9ba0d0c0df0342 0x43414082a90396) (w 0x53c06e815100e2 0x1d543438679023a 0x68433e86430cea 0x2fc0098269025a)))) (q (q (q (w 0x15dc2c7833c817f 0x1bfc1e989da821b 0x47447a41a18d9e 0x195c37486af0da2) (w 0x1c5450141cd911e 0x14c42a984cd0b22 0x10d41ee825309ee 0x277445a82a707fe)) (q (w 0x1a8c36886cb0512 0x7f61d186c50c92 0x1c7427e81cb0c1d 0x47437c89dd086a) (w 0x7a40f281fd1066 0x6841d181cd03c6 0x2792035c06b0b62 0x91c129824302ce))) (q (q (w 0x1a4c34586450556 0x37406482690552 0x1a3c1d1883701ae 0x7361a3878a8343) (w 0x7a40f386990b96 0xe8c41b80c90342 0x686134868f0d3a 0xa14141877f0555)) (q (w 0x3c611480f10552 0x35c14180a70e39 0x1eac08e814f04de 0x1bdc1a384a510e6) (w 0x1b3c07881e303d2 0x49435686e70caa 0x222a053c26900d6 0x284c2cd858306da))))))))) (q (q (q (q (q (q (q (q (w 0xffc3908303066e 0x192436283a307f6 0x1434114843f0d46 0x3c635186490d8a) (w 0x161c0d282f108b5 0x133c2a686c900e2 0x11f4292824708fe 0xa0414282830556)) (q (w 0xffc15483cd0606 0x1924362850d07f6 0x181c09780f10d96 0xfa2078c3a304d2) (w 0x88c1ba88470afe 0xffc18184f709fa 0x4bc4ee843507f6 0x78c0f4810f0d96))) (q (q (w 0x1434362864901e2 0x3c61d18269024a 0x90c01c81870139 0x9ba087c2ab048e) (w 0x1a408781cb036e 0xffc064832f0e3a 0xe8c078811d106e 0x1ac0d08125014e)) (q (w 0x2fc00982690002 0x14ca01ac035009a 0x37406b8243140a 0x1360a881530192) (w 0xa9a035c0d7029d 0x2f42a940a788d2 0x27bc36c822102d6 0x66c0fb8023046a)))) (q (q (q (w 0x174c13e827b0b52 0x1bc039810b104a 0x1b4c1348153029e 0xa0436e86a50c96) (w 0x19ec06f867b0d86 0x9f2037c0350d66 0x235c006812900b2 0x1b7c4a3825d0f1a)) (q (w 0x17c4fd40598502 0x9743c688d7001a 0x53c064810e817b 0x73c03480bd0f0e) (w 0xfc09b86d903d2 0x444685d300b2 0x19c4134803504ba 0xa04037825d0f1a))) (q (q (w 0x29a02cc0350dba 0x53c1548073104a 0x192c369826902a6 0x1b0c037c0df0d4a) (w 0xd4359867b00b2 0xaa40f18094814f 0x3403d805f0072 0x1ee12e878d11ae)) (q (w 0x185412e87dd0b31 0x27ac36c40958f0e 0x1ec04a803f017b 0x1acc1348001113a) (w 0xd436e825d00b2 0x7a43da403f814e 0x1ee0fa855880b3 0x19ec3ab80df052d))))) (q (q (q (q (w 0x22a204ac4ef006a 0x110c2e940a784b2 0x1acc01f809504d2 0x209403540bf806a) (w 0x5ca035c073004e 0x154c0e281bf1306 0x94c267806b0ab6 0x8a40f48729048e)) (q (w 0x7d422789dc81e3 0x133436f85231132 0x1c440fb84b50996 0x1e3433886db06ae) (w 0x1b6412c86c30d66 0x192c369828101e2 0x1acc13486c30d4a 0x154c035804c821f))) (q (q (w 0xa9c0f2824704a6 0x1b4c134810f0552 0x1b0c35986a50c96 0x1e1c1048308809b) (w 0x25405f804d0c2a 0x192c36982690d86 0xd4359803f0d4a 0x1acc33d8a27007f)) (q (w 0x185c361404d806a 0x236c0be81d680d7 0xc4c18c899300c2 0x22c15b83ed0a4a) (w 0xaa2030c25d06de 0x1b62045c1e901e2 0x1f2c2e9808b039a 0x18436e814f0192)))) (q (q (q (w 0x9a4000806b0dbe 0x1acc352864b0da6 0xfc34886c3023a 0x1452035c04d006a) (w 0x12e4138408b8446 0x1f0c1e3409583a2 0x1aca05fc357096a 0x1a4414386c300de)) (q (w 0xd40358615007e 0x1bc15a867a80df 0x9a40358615050e 0x1acc352864b0da6) (w 0xfc34886c3023a 0x21fc136406b806a 0x47412c806f829e 0xd401f86910d86))) (q (q (w 0xd6026806b0502 0xfe12480d9033d 0xa92026c1f5109d 0x8d426c80d911ce) (w 0x18ba035c24d09f6 0x6b42e140f1806a 0x43e319862b0c46 0x8e411980e1007d)) (q (w 0x7440cd827903ee 0x125c14788ae807f 0x1f5423887cf066e 0x4940268638824b) (w 0x18dc01f816b0c6a 0x13bc319862b0c46 0x1d4296853a807f 0x7dc11c80e101b2)))))) (q (q (q (q (q (w 0x7440cd804304f2 0xfe163803e809b 0x7dc29780d90321 0x42c03a827b0a7a) (w 0xd5c3f983c7008a 0x5ac31a803f0c76 0x43c043804d002e 0x18fc31586230c4a)) (q (w 0x28b401a86271202 0x3c401a862d0c52 0xd5c42b827c809b 0xfc0e9863b0336) (w 0x2b431a83d3021e 0xfe01a86250c4e 0x9e40d381f700d5 0xb1c0cd81690c6e))) (q (q (w 0x1fc431d81d303aa 0x18d4319862b0c46 0x18f41d1824d015a 0x18943168627007e) (w 0x18fc02680f1006a 0xfe01a8629006a 0x10c2026c16312d1 0x20f4224839b0c9e)) (q (w 0x7440b3816b0c6a 0x13431d88cf0336 0x1ed431e404d8c5a 0x3c401a8625009a) (w 0xfc31480350c4e 0x3dc05a403f806a 0x39c006804f0282 0x66c0e881670486)))) (q (q (q (w 0x1dec302885b04fa 0x18fc38881f7041a 0x13612e878d0c5a 0x134035ca2d0c59) (w 0x148418b8522809b 0xd5c46384b50996 0x18ec0fb862f016a 0x9743c68711041a)) (q (w 0x83401940758c5a 0x2fc0fb880e816b 0x66c0b68242817f 0x2fc085827d04b2) (w 0x18ec31784550192 0x18f41d180b5017f 0x238205ac62d00ea 0x6d440780d981ce))) (q (q (w 0x2fc078c727041a 0x2d403a863d0746 0xd4312804d0c5a 0xd401f86290002) (w 0x1e0c46e84c2807f 0x146421184cb0546 0x1034237816b0a26 0x1fec25284350c6a)) (q (w 0x18bc1a389dd07a6 0x170c0f4863903c6 0x136313863f03ce 0xe8c03ac44109f9) (w 0x78c026863d049a 0x79c2e181e90c72 0x238a026c6270c5a 0x22fc31e80b5849a))))) (q (q (q (q (w 0x2fe313862d009a 0x204a07bc25f1455 0x282442c410f8902 0x18d421a843b094e) (w 0x136416384fd0a6e 0x78c3f884fb0c76 0x18cc315862303ca 0xe8c31f81e90c72)) (q (w 0x18f412681258c7a 0x189c3168023026f 0x18e40f385c3017e 0x58e01a862503d2) (w 0x46423f834b0621 0x18e42e180bf02c6 0xfc0f381e903c6 0x13f205fc0350c4a))) (q (q (w 0x22f20b1c24d0746 0x132c51687cd04ba 0xd1c252846f0a26 0x18e431681e31202) (w 0x18fc0f385c303d2 0xd4312803f02d3 0x1dcc25b416d817e 0x104440c86350f06)) (q (w 0xcc0fb820d0c76 0x3c423f894e8067 0x18a431c88bf0066 0x2fc0b681e90c5a) (w 0xce01f80350c4a 0x43c01fc8c701ed 0x18e402681e70b86 0x78c01a862503d2)))) (q (q (q (w 0x21ec026813710f6 0xd4312862d0c4e 0x22fc1f1404d8066 0xa0401a862510f6) (w 0x8fa026c04d0066 0x14141db8187138e 0x97422680f7027a 0x189401982811252)) (q (w 0xd40358035009a 0x18b44988050809b 0x189402682990502 0xd43148033006a) (w 0x10941bf83968067 0x14c429480e10032 0x74439d81a30492 0x18cc3158623015a))) (q (q (w 0x136144816b084e 0x12dc05583570245 0x18ec20282010f8e 0x14c4295854f0a8a) (w 0x69412486350c6e 0x1cec026819b0346 0x189c3198623129a 0x189c4a6819d0512)) (q (w 0x18e4226813c809b 0x4bc02681e303d2 0x4c026c25f0c7e 0x10d44a9405184c2) (w 0x7a409281630c72 0x18f4126873b03c6 0x984009805100d7 0xf8a028c63f0c4e))))))) (q (q (q (q (q (q (w 0xa240288981076a 0x8043d240518c7e 0xdbc283863b0996 0x24b431740bf918e) (w 0x18ec1f685230996 0x189c12f836f017e 0x4a05fc8bf064e 0x18f43138261016a)) (q (w 0xd43128051017e 0x14601982610026 0x2d61008357096d 0x2fe01a83f50065) (w 0xc142bd833708f1 0x1c941fc851909ae 0x18fc315862f1202 0x67431186330aa6))) (q (q (w 0x91c1298939034a 0x18fc14483a30e76 0x2fc070c63d02d2 0x98400980350c4a) (w 0xc9a05fc0510066 0x18613088bf00c2 0x148c265886509ed 0xf841e683d1079e)) (q (w 0xf0c04a40f18746 0x18dc12381a508b6 0x132c237847f09f6 0xfec1e685230a4a) (w 0x188c31780f10c72 0xa141d186330c56 0xaa4030863d0506 0xcbc3fe84f6812b)))) (q (q (q (w 0xf3429183ff0996 0x78c0f4863907f6 0x18431e83a3012a 0x4c00080350c4a) (w 0x2fc028803304c2 0x4c026829e8003 0x4c313806b04c2 0x382026c63f04c2)) (q (w 0xd4312804d07ea 0x401982610026 0x1344db8000809b 0x9aa028c0350c4a) (w 0x69450e8895095a 0x18dc23784f709fa 0x277408c84a5086a 0x18e42e18633068e))) (q (q (w 0x78c0f481e503ce 0x8a431e83a310f6 0x1894028828107c6 0xcc1308013006a) (w 0x130a000c04d0002 0x14ca019c4c1015e 0x4318404d8242 0x47c0264001806a)) (q (w 0x1360b3895e806b 0xf2a028c3530ae9 0x24ca030c11b05de 0x33c41b406b82d6) (w 0xe943604095874a 0xe942fc40af8c06 0x51c1c480c4817f 0x11441de40e18282))))) (q (q (q (q (w 0x3c64e9875d10a2 0x1592087c37508bd 0xeb42be411f88fe 0x43a090c331066e) (w 0xfec3878331066e 0x24ea087c43707fe 0x48e37a86ef136a 0x10ba092c35b0a8d)) (q (w 0xbe400641378326 0x17f41d286ba8283 0x170419d861a82c7 0x17b41d2868c82d3) (w 0x178c1d2861082db 0x6461d285f282e7 0x6aa0cec22905b5 0x96c054419f82be))) (q (q (w 0x686351859a8153 0x17020d1c41705c1 0x1b5a0d2c5d107aa 0x33c40041a788e2) (w 0x6b600186a08357 0x320dbc1750ecd 0xe8c34841bf8416 0x1410241cb8d1a)) (q (w 0x1b7c1d186c0800b 0x12e025819e839b 0x1b620cfc33b11c9 0x73e37b86bb0746) (w 0x1b3a0e5c1cb0d39 0x13442ce41d787aa 0x7f612a872883cb 0x3fa101c1bf04f5)))) (q (q (q (w 0x80a102c0c102aa 0x22c15342098532 0x85e1ab85428117 0x80a117c1f310cd) (w 0x2e44d242038c82 0x98e144872484af 0x212a028c35b00a1 0x60441f4265830a)) (q (w 0x9be0c781de84d7 0x7e213ac1e9092d 0x26ec360419d833a 0x7e630886b90d76) (w 0x2352143c8170a4d 0x25cc31c428b889a 0x69e0d386d88523 0x123a14bc2b711ed))) (q (q (w 0xad6441829f9136 0x1c9c22b80571429 0xb1e0bc897880af 0xa7e44d8a15053d) (w 0x76a0d3c1a70dbd 0xa0443e42db8326 0x1f7a170c2a703c6 0x78c4f442eb849a)) (q (w 0x1bac0b5868285df 0xb8617082aa85e3 0x272200fc18f003d 0x67431342f7804a) (w 0xbc4df419d93aa 0xc460c681da8613 0xc6633b80ad0d6d 0x1262193c41f0731)))))) (q (q (q (q (q (w 0xc1e19883fd060e 0x155a19ec7d9092d 0x2c074433f831e 0x2ac2ba4341800e) (w 0x6c48c40ab86da 0x7540e980a3008e 0x6e110815302a2 0x282429b88630115)) (q (w 0xaac00d82a8808f 0x3cc050814e8037 0x3ec062408b8196 0x13c0a48147070a) (w 0x2e094800b04fa 0x77a027c8330d99 0x2542ff40a18656 0x28e36d80010d7a))) (q (q (w 0x32065c863054d 0x82c4e540fb8106 0x51e12d82408253 0xe620a4c1830865) (w 0xef2026c239009a 0x63c000850905ca 0x74e22684a103e6 0xf2a110c44d1219)) (q (w 0xddc31e434586ae 0xd4e10086988697 0x1dbc42288d90821 0x1134484435b889a) (w 0x205c123854a86bb 0xd0c3d784e70a0e 0x2264273828686c7 0x77a143c3430f5e)))) (q (q (q (w 0xd8c1ae436f900a 0xdde12d850286c7 0x21ba1bfc4f50555 0x1c2c3f6438587b6) (w 0x7cc4774387854e 0x20ac07f43898362 0xa0409c803710f2 0x4cc3a4810b0c5a)) (q (w 0x16602c86ba81ff 0x4e604081f10a7d 0x543a4838f8002 0x18b442a8100874f) (w 0xd7c02c410180d2 0x27c32f86bf00b3 0x17c03c825f031e 0x19dc077800d020e))) (q (q (w 0xe408080c10186 0xba409f43b582aa 0x65c35f8059013e 0x197c083825f031e) (w 0xed403e80250052 0x55433b81010186 0x111425340298072 0x18c1a4809e80b3)) (q (w 0x1afc3a780748203 0xe40aa8101118e 0xe3203ac0290736 0x18c46386bf0e9e) (w 0xa41cd86b30203 0x27a03ac0750d76 0x1acc0aa80751022 0xa6014839b0072))))) (q (q (q (q (w 0x78c0f8801b0cbd 0x191c35a80690052 0x25a014c62d0d42 0x5541ff832f0202) (w 0x1d601480390d66 0x1d439485090e9d 0x7c40c781930cbe 0x1d4408809c80eb)) (q (w 0xa401c86b302aa 0x7d41a3809c80eb 0xe40aa80750d76 0x20a40a240758052) (w 0x27419782a70502 0x5540848247031e 0xa41d380390d66 0x1c6a04fc0750736))) (q (q (w 0xba2080c09f0186 0x41c00682bd005a 0x63c0c9805f00c6 0x304080809d012e) (w 0x1d41cd809f0186 0xa601c81550052 0x17c202fc1e30f69 0xe6c40840638052)) (q (w 0x1d6270876f0442 0xb7c04bc0010779 0x2762248845085a 0x78c22c819b11dd) (w 0x9ba04fc4710552 0x27c36089d30656 0x167c0bc82c70802 0x30e14086b90892)))) (q (q (q (w 0x724080c1b10915 0x123400a80c30816 0x2114428809c8187 0x30c4f5865e813b) (w 0x13844b640c38502 0x102c04e41078d82 0x11c41498046813b 0xe6c1ff83fb066e)) (q (w 0x274c28486b30d82 0x1ae44f582ab048e 0x1ad40e381e9013a 0x27622486a10c8e) (w 0xa4c3fc804b08b1 0x9a4238809f051e 0x167c35c8401020e 0x1ad404e82691446))) (q (q (w 0x30c00a848d04c2 0x2040bc81de8097 0x1ed40f181ef0b9e 0x12c35f86770002) (w 0x27e0448236813b 0x1afc35987910719 0x12e04e804b0e9e 0x6c40bc813711dd)) (q (w 0x30e3a782e0813b 0x540d8848b127e 0x1ccc3594107891a 0x173c26385090736) (w 0x78c0f8818f0326 0x4fe042853e826f 0xa0414a8611053e 0xff20a2c0150552)))))))) (q (q (q (q (q (q (w 0x10e402383fb120a 0x13bc0a281ed0d66 0x12ac35086470d6a 0xad42e7414588e2) (w 0x9dc0f782730c22 0x25443da82e10fea 0x19dc0a286bf0e9e 0x4dc35b86c1002a)) (q (w 0x51602581070d72 0x9cc4ae80db03b5 0x726270876b12da 0x25b2147c1ef098d) (w 0x13e414082b58996 0x1afc3a78437054e 0x41c09b81450392 0x5402586b7091a))) (q (q (w 0x244407f85f0820f 0x199c13c82810542 0xa3c4e985050976 0x7c42e7895d0326) (w 0x41c20681b10cee 0x1ac207fc0150096 0xa04333810b070a 0x184209bc1b110fa)) (q (w 0x12ec33381370e92 0x108c21b86bf07e2 0x76c0b384010d6e 0x30a09bc40d0362) (w 0x62409b86c101b6 0x6c407f81db02ee 0x12c00a8107081a 0x3fe25588968187)))) (q (q (q (w 0x18a083c12107f9 0x1dec15586110496 0x407140638cee 0x38e32f81e90cee) (w 0x1af2090c1b105c1 0x4de07180c38186 0x6c4245883d081d 0x1d3c00a80e3091a)) (q (w 0x51633b824b0be2 0x132c28a82a30679 0x51435c84710a0e 0x12ac360874f048e) (w 0x5163608a29026e 0x173c01485790c21 0xe6c35983fb0e66 0xf1c088862c8393))) (q (q (w 0xcc4133836b0d62 0x15e41fe83fb066e 0x92c35086b50d66 0x99e3088677049a) (w 0x14e40e282150d65 0xa42e781ef0552 0x5142868267025e 0x1ad412582490be2)) (q (w 0x5413086770c8e 0x14e410e8232828b 0x4bc15382ab0382 0x143413086470d6a) (w 0xcdc1aa857a825f 0xf5417e83fd078e 0x9ec08586b10d66 0xa342a9823303ee))))) (q (q (q (q (w 0xa9c15582810382 0x184435086470d6a 0x19dc09b8145025e 0xa40ce412f802a) (w 0x7bc30885cf046e 0x4bc36082ab0fea 0x7e2097c677028a 0x4de30886c107ca)) (q (w 0x1af435b8403059d 0x14340e4875d107a 0x16dc01486b3026e 0x7bc47c85f10b9e) (w 0x92c12682490456 0xa9c15482470e9e 0x19dc32386b50502 0x516229812f091a))) (q (q (w 0x25b435b84cb1275 0x12ca0e2c453107a 0x7c405041f9856a 0x1af420186b70866) (w 0xff210ac4530822 0x8ac1e682ab0922 0x116423781c50a4a 0x123433b88cf0336)) (q (w 0x1af40e48015025e 0x4bc0b380e3042a 0x23a40768364838b 0x12c270840d0982) (w 0x5422981c9038a 0xf7c19883fc8097 0xa342a985370af6 0xa9c0f683ab075e)))) (q (q (q (w 0x1afc3a787b5071a 0x19dc35086470d6a 0x41e08383fa838b 0x72619b83b107fd) (w 0xa3429b810707be 0x92c38c82a703da 0x1ad40e2804b0be2 0x51433b86a10c8e)) (q (w 0x8740ce82348097 0x1c6415381ed0a72 0x184401485f10496 0x19dc32386b50096) (w 0x12e286801504c2 0x7bc19d87c91071 0x12e0a2804b0b9e 0x7b408381c9008d))) (q (q (w 0x17c412587190196 0x11c41cf85cf0052 0x1ad402586c1026e 0x123433b86a10c8e) (w 0xaaa023c6b308a6 0x76c0f1862d132a 0x59c38f80690362 0x38c09780470d72)) (q (w 0x19da023c677002a 0x6c43dc404b8f6a 0x78c0bc897c8197 0x11bc2b040e38096) (w 0xb84140819b08b2 0x38c35b8403054e 0x13bc02581e30e9e 0x1aec06586b90d7a)))))) (q (q (w 0x1282025c015008e 0x66c22c846f089a 0x17c4463850a81c7 0x128412584850a3a) (w 0x21f418882e112ba 0x1aec00a867701c6 0x1adc20181f3008e 0x167c02386bb0d72)) (w 0x1af4065804b0d7e 0x12e02386bb002a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425561),(1,5839020054),(2,1338782651207984607975840436797446),(5,8117544776917985763467),(9,1523798),(10,12483739734),(13,30225580676782081947459598),(14,517972787932512298),(15,139104933011633),(17,16712081553),(19,122406174417886809864421391),(20,819741454113054806),(25,1099011914909302966),(26,122407096840672632358789126),(29,309515236545922659105995464738),(31,136905372565657),(35,12214739030),(37,9335142496663885963350),(38,69823804402924402805981206),(39,1089939836951601240),(40,19109680895795185690677187267669344262),(41,824185123242237969),(42,96768768655499),(43,8965964399369407144070),(44,132506654998704),(46,12483518599),(47,11879260215),(48,481935193410887691),(49,819734855163756592),(51,130302598029450),(53,4243233079294842822703),(55,6789226010846232305690),(58,9335174031211086282849),(59,163421989087055435124835434502),(61,16175128721),(68,3288653839),(69,396347555614760979),(70,1121524412534620214),(71,282270278373146871828672757766),(74,436899197472727065),(75,119311240331438),(76,9297978721614217019446),(78,1058472921193210031),(79,252231818991026191),(80,109413219557542),(81,1089966774986432543),(83,127005875183766),(84,1139547609419432119),(85,16617236416925606785221221818539524102),(86,463901001410535438),(87,1134990677303369817),(90,4243192539750297198647),(94,131947838275631),(95,8486186877131357364311),(97,819751347100196950),(106,1040432129505370247),(108,100615582834826),(109,1139547611231355047),(112,56825417187140972361957516),(117,12215058583),(118,1099011912359174291),(120,9335174031210079256728),(123,136905372663961),(124,1089995916877168823),(125,96217066496134),(126,648584872566644783),(127,1058472369826644083),(128,9298240006267967332527),(134,277328795044833385046067396624),(135,2515318406800869481699318296150082),(137,1121528813870317752),(138,117570471193471488694116358),(140,1139543212648169648),(143,9335137998015013798062),(144,129205167054904),(145,623994928667409407835588321330),(146,156544844363359427010355186348799643697158),(148,842273747041968275),(150,9150422830152025587743),(152,11745443979),(154,819704616043405326),(156,11745239175),(158,9298280541963551178928),(159,11812593799),(160,129206240559238),(163,136901480038550),(164,1040455772025577647),(174,6899911046514391203974),(177,1080947480969617497),(178,265743168031678486),(180,8855139796093801996316),(182,837753100084912186),(184,1053944579198673062),(185,702645111263797276),(191,9298226493270062104711),(200,684600475714789463),(206,12215058455),(207,9297807593624872656977),(208,37480131907821365445066780),(209,37480832969660159670714402),(210,702640713217318928),(211,1135039063197065312),(213,391845605254864921),(214,548886),(219,1058448729051627695),(221,102264782405655),(222,133605830836370),(223,842273747645841542),(225,136351656902713),(229,136351924822074),(230,138546787590233),(231,136355548889177),(233,1121528814205829329),(235,1116958684795871261),(242,20106946762928426961919654196513439778),(252,76473413581726350500970546),(254,66528037167129),(255,1135043453593067613),(257,6936818045462168944774),(258,55616380669045303061651592),(259,34458075451054643992690706),(260,76471457997153916479946886),(267,4243233078744281964594),(272,136905574195408),(279,132503433502859),(299,133605830647955),(305,563013731606028347),(306,127008761110663),(308,1425454),(309,8633913996643820191879),(311,101716570980494),(314,62129655578671),(323,76473745654660274136252573),(325,136905372663991),(328,1080992561818869790),(331,14832705692),(335,8965964399368870273158),(354,1468229558448218118),(355,136904701427887),(356,936859786657513607),(365,128104850079910),(370,136903225057464),(373,8965662612559271223334),(375,97318255058982),(376,8855473083357954695207),(377,1486246156249423882),(379,824254950485975175),(382,53332421484570),(387,62128917159984),(388,109413756493959),(389,8966176081197418266670),(392,128104917229738),(396,8486321976320796778510),(403,3800475183381536366614),(415,1089973376687415471),(416,10201784459),(418,517963990765748250),(421,139104395132958),(425,8855274888140710928435),(428,2028466291749516060052333485178886),(429,1139547611097522392),(430,136905372664016),(431,132505379938449),(432,1116939990279249937),(433,139104932995288),(439,792729752824963094),(443,136901480022191),(446,133605831123122),(447,544997683292143664),(451,6899883972133558411289),(452,1085496718316232879),(454,544997683829080120),(455,10268844167),(482,684615869347332120),(496,66526963794007),(497,136351656149022),(501,1040432681274704047),(504,136905573728423),(505,100617059180686),(515,100617059221646),(516,13282196226605725794342),(528,68725987057750),(532,6715317457154812338207),(547,7583793169),(549,139104933011672),(554,517963990832963606),(569,517963990832963654),(571,309519165997517732023196090402),(573,828762948562706598),(581,1135039063265132714),(585,4243161012903637934105),(593,517972787932479526),(596,9335156016812576841904),(606,1139547611231649980),(611,136351656362032),(617,96768768655375),(621,8634116660276386717862),(622,13724936101522781667380),(623,13724936103172250435636),(628,1139547609755197624),(630,131947435622447),(632,37783396483989134968823856),(639,10201538649),(653,96218677297287),(660,14351864145614343323654),(662,14499438098204019736582),(664,1747451634491162658),(666,15089733908562725388294),(667,1842027226665943074),(672,132503500677295),(676,136903694819512),(680,3187015),(681,1819509228529090594),(682,846779546028261515),(683,1089973376754573487),(686,138554908754137),(687,842273746773524627),(688,1139543212715114672),(689,100617059246103),(697,409875398806200345),(701,14942313105852063088706),(702,15052993570294320398402),(706,3187019),(708,32039338462675541940101126),(714,134156727894228),(719,136904701657263),(722,9150665977802995195921),(726,66524144853009),(727,76473745650166570851860680),(729,977328953398583327),(732,409875398537764893),(734,9298244509318241714380),(739,13624279181),(742,62128917241929),(756,116009685147786),(780,14905419605059119251490),(813,3959816221),(818,14905460158896376586274),(819,1058448728716075162),(820,563016480385097753),(822,101167352111254),(823,66526963793945),(896,100061598179351),(897,6980165667),(898,14832836817),(899,1117019159009239136),(900,50031738740758),(902,1094503917638443206),(903,544999334170386520),(905,1080943081916342302),(907,12282380438),(908,3691380761),(909,14228791441),(910,50031738740750),(911,1058448728514674830),(913,136904701059161),(914,563013731606028348),(915,1094478076094898346),(916,7583760431),(917,1080949679992873053),(918,409875398806396959),(921,62128917250065),(923,522480784801194034),(924,1094477525801844870),(926,30238650343438),(927,1139543212648366288),(929,1139543212648317130),(930,1139513522008596634),(932,102814874558598),(935,136351656362041),(936,1040432131183337622),(937,136345415245854),(938,136351656386614),(939,136351656443961),(940,1121496924475826326),(941,14315123807345938333762),(943,136903694680231),(947,1058448728581857446),(948,1062978718233223343),(952,1121524407836917846),(954,132506654916783),(955,1040432130981970062),(956,138548934582331),(958,842269348726947979),(960,1053905541636317214),(962,1053905541636317280),(964,102816149790859),(966,842274297670213779),(967,132505715417264),(968,16644243545),(969,16912711773),(970,131955691233424),(971,3758481425),(973,68727262158877),(974,1035927975893524519),(976,247607957051759257103510880262),(977,97318524026966),(979,55616491363022193669849224),(982,8120664089),(983,16174973137),(985,100617059246230),(986,8120623152),(987,544997684231733304),(988,1139543212648317098),(989,131947838185489),(990,1139531660124684344),(991,1139544862318485724),(994,11745443982),(996,9334899240155627520048),(1002,563012083009585200),(1003,16175169744),(1005,16712106200),(1008,1094477526070509718),(1009,1094477526070542490),(1010,139104060383445),(1011,1035875196986581031),(1014,47830836396057),(1015,1094498968359362743),(1017,563003285842837578),(1019,8389361717),(1023,1085481867526471705),(1025,16711876725),(1026,9596821526),(1028,50029859676182),(1029,102815746965565),(1030,47832447049754),(1032,14026547288),(1037,396364600662482975),(1038,8966176068551625236614),(1039,14831853656),(1041,14315123789751940145186),(1043,68725987016733),(1045,1515580),(1046,101167352135815),(1047,3431504273660417630230),(1048,12282175623),(1049,68725987041368),(1050,3959857177),(1052,62128917282833),(1053,8486439133692984148102),(1056,100617193570454),(1057,68725987041360),(1058,136904701657304),(1062,297140974714950986839901093940),(1064,133605831155925),(1065,828762948562706567),(1070,1139539913509339336),(1072,123615875086320927760302090),(1073,1842040973782655010),(1076,1116992772810154000),(1077,1450040),(1078,132506990542904),(1080,1450044),(1082,47832447049742),(1083,517964540790104090),(1085,1548336),(1086,846779546095444138),(1088,1548344),(1089,96768768483463),(1091,563013732679901244),(1092,252561531298705554139634548742),(1093,12027736551604970209352),(1095,8389091376),(1096,8120664119),(1097,103366642786331),(1100,139103053611165),(1103,563013732679901276),(1104,1139543212648243404),(1107,1094478076094660755),(1108,127005942538390),(1113,1094503917571219669),(1115,1094477526137757862),(1117,262473513392659557448776171530),(1120,1515568),(1121,132506923581645),(1123,136903761952921),(1124,8633913992245169733770),(1126,8389091384),(1127,1089974476467519658),(1129,10402127894),(1130,136904768684215),(1131,136901479833735),(1135,1139547611366039761),(1138,1134986277444886544),(1142,1040455770481934478),(1143,127005405601962),(1144,103366643761299),(1145,134702188167317),(1150,1135044011537137876),(1152,138544975421470),(1153,20771621605574722358532351492748804162),(1154,1393959929388077116453983849704481997908934722),(1155,16712106073),(1157,91812979466262),(1159,16644776141),(1160,4026982425),(1161,30239925411862),(1162,98416425255046),(1163,68727060521007),(1165,1040432681274695830),(1167,98410049232918),(1168,114905407954991),(1170,684613670324084766),(1171,127008157278374),(1174,4280162589091381600311),(1178,127008760782983),(1179,68723436544017),(1182,1139547611231699156),(1184,1139543212648358064),(1185,1089954680358510679),(1186,396364601467789343),(1187,85770296361021),(1188,96768768655495),(1189,85772310036623),(1191,1139547061408858300),(1192,1135043461848514738),(1193,1135039612953886896),(1195,1094503917571063974),(1196,1094503917638443174),(1197,96218408607793),(1198,12416573610),(1202,1139543212648366256),(1203,9297978721614351261750),(1205,8486321992267675230262),(1207,1058470170803527855),(1208,129205167136943),(1210,96768768532615),(1212,136904701427878),(1213,1135044011536875687),(1214,1040455770549117094),(1215,128655344214191),(1217,544997684567400495),(1218,1094498967956816050),(1219,1121528814205984944),(1220,1548473),(1221,73148646198803254827434014),(1224,1094503917571219657),(1227,15637799054),(1228,1135044011470176432),(1230,128658095595687),(1232,14564303000),(1235,133047350132758),(1236,1135040155125456982),(1237,1058449279075877039),(1238,7674638264414590042248),(1240,522480785270988887),(1241,1094477526137757873),(1244,18777373921608059924081185396179214370),(1248,1094477526137757831),(1250,101167351849095),(1251,9298262511619103187123),(1254,842274297670353043),(1255,1040432681274720431),(1257,1139547611231748280),(1259,1089954680828477532),(1261,3579082731498989117471),(1262,132506721845393),(1265,391843957598109727),(1266,16616688737389692021116073640659664902),(1269,7583793199),(1270,101167351906439),(1274,136345213657136),(1277,936836693155233932),(1278,1099011913835569335),(1280,79170608947215),(1281,122408351372412926619615298),(1285,828762947891437703),(1286,1040432681274515591),(1287,837770698042949747),(1288,136351656362044),(1291,12550791307),(1292,824242854582960266),(1293,1135044011537268920),(1295,1121530463808970936),(1297,1121529913650503855),(1298,96217066496138)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076223 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e2065c59f0d7d 0x13bc21a80e38e9e 0x11b4192842c820f 0x4be08380150362) (w 0x38a09bc05f0ced 0x41c4a940e389de 0x26a40978137020f 0x12c02386bb0196)) (q (w 0x540d881068197 0x254a083c0470d76 0x5408383110242 0x13bc3a780470d76) (w 0x17e025867700be 0x12cc2d5822b0811 0x100c15582a910c6 0x1adc32386b50d72))) (q (q (w 0x129c18f846c825f 0x1aec18881dd1332 0x54c3164137808e 0x108c25980890462) (w 0x254c0978403086a 0x1e8c09b81b10d72 0x1aec00a86bd0cee 0x1adc02586c1008e)) (q (w 0x17e02f86bf0196 0x129419783fd0d65 0x100c22c846f0a1e 0x4dc0cd81b10d72) (w 0x1adc02386bb002a 0x7cc36084cd0d7e 0x1aec02580cb00be 0x103a025c6bd008e)))) (q (q (q (w 0x5402584110712 0xd6a025c0470d76 0x11fc292894f0e0a 0x104420784450e7e) (w 0x1aec4a081e310f6 0x17e208840f008e 0x11bc28c84210d65 0x44a065c2810d82)) (q (w 0x63c089ca1f0aba 0x32c44886bf130e 0x3f2065c40f0502 0x197c27d84ff0052) (w 0x26a433b824d0096 0x1acc3cd861100be 0xa602f89a90d82 0x261a097c8cf0029))) (q (q (w 0x10440978461031e 0x1afc08986770196 0x1aec207805f0052 0xa1c1b04029808e) (w 0xf5436086110532 0x1acc1a385cf07a6 0xff41ff86b10736 0x12c32f8677002a)) (q (w 0x11c35d86b3065e 0x32e4d480e280bf 0x1ed435f84eb0441 0x1aec25381e30cee) (w 0x16f415d805f008e 0x114c02f80470d76 0xd7446385f081c7 0x1ed415586bf0496))))) (q (q (q (q (w 0x127c33b80e3090a 0x11c35d84a703c6 0x280418c40e380be 0x92c2f888c7108a) (w 0x197c33b82ab00c6 0xa446184a703c6 0x11c35d873f0d82 0x12c02f80e30d72)) (q (w 0x129c0f1867713ea 0x38e02f80470d76 0x44e02386bb088a 0x1ae35e806b0d71) (w 0x4be08c82ef0f71 0x1afa056ca010159 0x1ac09780cb089a 0x19dc0b580e3086a))) (q (q (w 0xa402f81130d6e 0x11c35d804b0cbe 0x6bc09f800c8053 0x12e07681f310fa) (w 0x7cc2b081f30951 0x1aec00a80290096 0x1c14110404b808e 0x1d4359405f8fb6)) (q (w 0x1aec0148a11089a 0x12e0258281008e 0x1ae436835f01f9 0x173c0f1835f094d) (w 0xaf422785ad0556 0x1d3c035848500eb 0x19dc27084e50d7e 0x197c01480470d76)))) (q (q (q (w 0xc5c03a406b8096 0x1d632f85210a46 0x78c11980590fcd 0x7dc1fe87b5065e) (w 0x1d41bd86b3098a 0x16632f8523079a 0x16202fc05f0d7d 0x2204291805f049a)) (q (w 0x19dc02386bb0052 0x1d3c22689d280b3 0x1aec0358059048e 0x12e0258029008e) (w 0x11c35d844d1421 0x3b451240598502 0x6bc4cb81070996 0x54025802910fa))) (q (q (w 0xa202cc6bf00b2 0x19dc0b5843505d6 0x1adc35f80590cbe 0x113402386bb088a) (w 0x2b202cc0470d76 0x1dc40f9865f03ea 0x1aec02c81e30cee 0x1640f184c7008e)) (q (w 0xffc19c8a0280b3 0x1acc2a9839b07f6 0x91c12482930a12 0xaac15485cf0d7e) (w 0x191c35a80630f6a 0x78c02c86770d42 0x1aea02fc04b0d82 0x17c02c804713ba)))))) (q (q (q (q (q (w 0x79c50081d480c7 0x19dc0b580630b9e 0x102c16e898480c7 0x128418989530e1a) (w 0x2074236406b894e 0x1c34205817f0636 0xc4c00a806b12a6 0x18c35b84a70942)) (q (w 0xa4025805900be 0x129a014c0470d76 0x254c0d881dd0646 0x11c35d804b00b2) (w 0x54014865f00be 0xe741d0857c802b 0x70411287a08053 0xaac04580f30022))) (q (q (w 0x1462008c15301ea 0xd641c940478512 0x91c43581da8097 0x5d40d7866d00b3) (w 0x19b40ba805880bf 0x89c18081a280b3 0x116422e850d0966 0x7ac0918403054e)) (q (w 0x104449a82ab0dd6 0x1640cd81b10dde 0x1944137807d0bb6 0x82c00681f70dea) (w 0x1bdc336824700be 0x19b412d81750fc2 0xa9a02cc175048a 0x53c02080118022)))) (q (q (q (w 0x1944354863902a6 0xea435d405f8dc6 0x16412380c900be 0x96c12c85fd0dee) (w 0x42c0a7863880c7 0x164064827f00d7 0x8f443881da80eb 0x1d602c828100ea)) (q (w 0x32403a806b04f9 0x10343f7406b80b2 0x6c445b81830bd2 0x95402f4075835e) (w 0x17e2fe86bb0752 0x32411f891501ce 0x16403181af0dee 0x39402f408b80d6))) (q (q (w 0x3240458181001a 0x1ac02c81af0dee 0x1d4094800c80bf 0x1ae03180591382) (w 0x265c20181f91435 0x10cc0fb82730dd6 0xac012802d047e 0x17c031805905ee)) (q (w 0x1d637786f50822 0x100c25883570d95 0x60c1f886eb0996 0x16403a8915047e) (w 0x1ac37a805f00c6 0x3202fc6bb0dde 0x1640d8812905ee 0x18ba02cca1700be))))) (q (q (q (q (w 0x17e23983970e02 0x18e365811d0d31 0xd32035c1e903a1 0x6cc236407585c6) (w 0x334384408b85f2 0x4640c9873e815b 0x7740c3871e8197 0x2e44a540e38362)) (q (w 0x41404981028173 0x38414b85248127 0xadc032848702b6 0x141450d8383077a) (w 0xfcc0c981f30a12 0x214c17b827304ee 0x8f4105820d0e3e 0x8ec0df80e7138a))) (q (q (w 0x18b422a862e81db 0x9f4085814f0c76 0xf34140852508c6 0xbec4d383fb0552) (w 0x27140cc81e30592 0xb9c1cd82e5056e 0x3d60a7898a81e7 0x83417380f31435)) (q (w 0x8ec010823d0192 0x8611d8549037e 0xf04079c28109d9 0x3d425a835d0a4a) (w 0xef428384cb138e 0xcb417d830d0576 0xfec1ff83cd065e 0x271406481f7134e)))) (q (q (q (w 0x8ec0738021005a 0x202a07ec20d037e 0x42c0b189eb0372 0x3d61cd80f506c6) (w 0x2ba081c7850da9 0x132c259810301ea 0x7dc07e839b0a0e 0x8ec07380ed0192)) (q (w 0x1b3207ac20d037e 0x3d4051c63b0146 0x13a07ac0ed041a 0x13e36d86bd1286) (w 0xff41e981910841 0x40c17d832d065e 0x132c4e384b30576 0x7dc07e839b0a0e))) (q (q (w 0x13c286802d138a 0x6fc073823b01ea 0x4941ca40f5841a 0x209c0a9814f00e2) (w 0x1efc079852281fb 0x1b4442e84e909ce 0xfec1ea816881e7 0xc744fd89a707fe)) (q (w 0xa64236815700ce 0x148c28f839b04e6 0x13a427385070f7e 0x180a033c40f10ba) (w 0x1b7c31f86c1012a 0x271406480f300ce 0x103c11d80e70042 0x860df820d01ea))))))) (q (q (q (q (q (q (w 0x1adc36a80950bf1 0x9d2033c6c70c6a 0x1fdc0b182d708ee 0x3ce1e9883307fa) (w 0x1ac436183a501f9 0x23f207ec5f30c5e 0x20cc079839b06d2 0xc9c25b40f38a1a)) (q (w 0x1acc36c835700d6 0x19c38180fd01e6 0x113424581ad0336 0x143450d8435009e) (w 0x9840fb80f50042 0x8ec073800f0192 0x9a410681bf081e 0xb411e897901da))) (q (q (w 0x231c0744021837e 0x19e00080e8809f 0x18c2035c1630db1 0x155403340ed9202) (w 0x82c010823d000e 0x3d618a832c81e7 0x3cc139813100cd 0x861058021000e)) (q (w 0x1ac42f980cf02a5 0x6ac31840678c5e 0x1a442fa86b30c2a 0x1c2406786b281e7) (w 0xb4416a849481fb 0x41e0ba8170820b 0x1f82010c0210485 0x174a017c02f005a)))) (q (q (q (w 0x83438b41138f2e 0x17041d288268247 0x4962e985bf0bc2 0xffa094c3a30e1d) (w 0x8411f412f8746 0x4de22684a68043 0x5160bd825b0041 0x2aa0abc15f1175)) (q (w 0xac402840ab8562 0x57e224840c80a3 0x278a0b1c24d0c4d 0x78c26941698112) (w 0x1b6c081842282d7 0xe94419417f8daa 0x2bc1e985f28333 0x68e1ff83fd074a))) (q (q (w 0x18c431f86690c79 0xa7a0d5c5e50c5e 0x223c31f41b98532 0x2b434841bf8c52) (w 0x18c4361867b0bea 0x7160c38840815b 0x8e411b821b011d 0x58e0b1863c811f)) (q (w 0x316062815b0295 0x52e31c81ef0b85 0x63c45b41bf837e 0x1e9a0dbc175036e) (w 0x267426d41c982b2 0xa5434f41d1881a 0x1d420eac7790c1a 0x100420784b703ee))))) (q (q (q (q (w 0x37c31a41dd8956 0x7cc09b41eb8cfe 0x179412a863c826f 0xa644e0805683db) (w 0x7e60a582a883eb 0x85634087b50de5 0x9e210dc8c10a11 0x1ba05cc27d0172)) (q (w 0x92c2f9406f848e 0x22dc0cb8430843b 0x85c375417d82fa 0x1aec37a86cb0dde) (w 0x21dc44984b4844b 0x25ac340422b86ae 0x8ee39c86668467 0xaf2133c25d1415))) (q (q (w 0xf2a13ac8b31322 0x6541214277823a 0x73c1ff40318062 0x26c435a41958db2) (w 0x106420986c50dca 0xa1e1d18392839f 0x18d431782170c6d 0xa3e1ff89a6851b)) (q (w 0x170c2df80950ba5 0x1042149c5cf0ba2 0xa56165826502fa 0x79c3cb805303d9) (w 0x51413480010526 0x1ccc0f9805880a7 0x1e444e089a70526 0x101c0f188c10192)))) (q (q (q (w 0x214418818103be 0x26a029c14500a6 0x4ac099813b031e 0xcb423287e30e4e) (w 0x270403f8009000e 0x1ca436c402f805e 0xcbc1a383ff0137 0x6f43c8840d005e)) (q (w 0x27041068001048e 0xbe13480530012 0x65436e81fd0be9 0xcbc1a3879107fe) (w 0x26a099c26900a6 0x26e36e85f504aa 0x19440e0837503c9 0xaac27d86f50d52))) (q (q (w 0x95427e81fd0f5a 0x4ee1ff83fb0606 0x1b3c0cac0950c79 0x199209dc13b0d7e) (w 0x260c1c683370af6 0x17bc2fe83cf13d6 0x4ec2f986010bce 0x26c1ff83fb0606)) (q (w 0xe3204dc791039e 0x1bac36a85f904aa 0x26e3c8809b0dda 0x1b3c30084930c79) (w 0x9a209dc6bf0df6 0x43204dc02f0136 0xfec1608303079e 0x1e442fa847307fe)))))) (q (q (q (q (q (w 0x17dc2fc85ef0bfe 0x14c04385f30be2 0x1e443ff4087891a 0x65436e410d810e) (w 0x21c08686bf0d9e 0x401781330136 0x1e440be828e805f 0xc406480d5065e)) (q (w 0xbc165807f030a 0x1154365408780a6 0x9f204dc6f50d76 0xaac14081ed11a6) (w 0x26a086c1e913d6 0x1e444ab810d00f6 0x21c196829508ca 0x35413280310192))) (q (q (w 0x9a401781850596 0x1fc1f9805300fe 0x25436c402f80a6 0x51401740318c72) (w 0x1e4c1fd80f2805f 0x14c223806a80a7 0x1ee009812503aa 0x3842e380f500c9)) (q (w 0x56c14e805d00f6 0xcfc1f9830913a6 0x240c9818f03e6 0x6040ef8007005e) (w 0x1760c08267010a 0x1960dd814f0c51 0x1a4436c89170dbd 0x18e408a87ec80f7)))) (q (q (q (w 0x194434c88351046 0x7a42fe86a90dc6 0x91c134800f0556 0x6ec417868e801f) (w 0x1a440b683fb00ca 0x19601788d70026 0x1c2431d84bd0c7d 0x196c14081a108aa)) (q (w 0xf340f489eb122e 0x17f203fc39506da 0x18e31c80630fda 0xffc1fd833700fd) (w 0x2ba03fc1e9060e 0x27b2043c39b0152 0x245c043807f0192 0x18e134801300c6))) (q (q (w 0x1b0c2fa80fd0c61 0x235c02e802f00c6 0x235c009800f00ca 0x180a007c02f00ba) (w 0x18e368863f0ae6 0x20b401780090431 0xfbc062805280cb 0x274c271830d053a)) (q (w 0x8843eb85c70736 0x194011828b089a 0xbc18489c5065a 0x8e12d88d70012) (w 0xffc1d287970b7d 0x8c1a3832f0226 0x174134802f0026 0x24dc2df405391ae))))) (q (q (q (q (w 0x4c0b683a5015e 0x1b7c490888e80cb 0xe6c1b180650d22 0x12742824065868e) (w 0x1b7c44c88df0a4e 0xaa444786150502 0xd0c34889210cb6 0x14c123806507fe)) (q (w 0xbc02e88d704d2 0x3e0078023065e 0x48a011c00704d5 0x8343f781bd016e) (w 0xff4248804680a7 0x7bc1554047911e 0x13ec1b8851280bb 0xa94431857d09ae))) (q (q (w 0x1b52032c497087a 0x6bc3bb407f817e 0xac012871e810f 0x2fe3c480a28137) (w 0x1a12062c18d02e1 0x37c2ff80d58f66 0x53c06486bd019e 0x207c0a140e18146)) (q (w 0x81404980910736 0x1b6c070810b0192 0x1e400680c102aa 0x1b3203cc0a300fa) (w 0x38403ec69b023a 0x9ec14c897a8123 0x9340fb86fb0122 0x59c08582370472)))) (q (q (q (w 0x38440280a303be 0x2441f986848123 0x28a048c0a3100a 0x37c35e409387e6) (w 0x1e404986850183 0x30406a40798122 0xdba048c0a30192 0x28c03c80910312)) (q (w 0x44436640798bba 0x1e607080790c3a 0x1b40ef8167011d 0x1aac0a980690082) (w 0x23e07080c10146 0x1e3442980bf0019 0x984047868504b2 0x38403e80790146))) (q (q (w 0x86c1bf86fa80f3 0xe6c0f1849b086a 0x1bd203ec6db07fe 0x28c03e808f83e6) (w 0x1b429a407d80f2 0x45c08d802910c2 0x177419986cd0d7a 0x38437286ab0ca6)) (q (w 0x7c4051406d8db6 0x177419d808e8123 0x28c03c807d0122 0x1b41fd40798db6) (w 0xcfa036c6db07fa 0x1a1437d81870042 0xaac38c824704aa 0x78c03c85ff0146)))))))) (q (q (q (q (q (q (q (w 0x23e1e986cc80fb 0x2132036c6db00da 0x146416b83ad060a 0xff41fd89d70a2e) (w 0x23c36d85ff0d56 0x1eb437d408f8db6 0x24e48886848123 0xecc05fc3cd0f79)) (q (w 0x17fc36d89d704aa 0x1c64125809e8183 0xddc34280cd0e7a 0x17fc05180c10df6) (w 0x24a04fc07d00f2 0x1e42ff80a306ee 0x334489407d80fa 0x9ec10181f70d0a))) (q (q (w 0x20d404740938146 0x4e4049869b0512 0x38408580a300da 0x27c37e80790bfe) (w 0xa0403e809080db 0x18ec03c85ff00da 0x9541d487bc80db 0x1f60f983ea80f3)) (q (w 0x223a047c0c5094d 0xf443ad409183de 0x34c3414093879e 0x1324036409f8bfa) (w 0x3061a783948147 0x23c4140882b1399 0x3342dc8686819b 0x49c30f863d0d7e)))) (q (q (q (w 0x54c31e40cd8d9e 0x21ec47840d580d2 0x21400681db03c6 0x1afa070c7c50262) (w 0x9fc0fb823901be 0x3406681670c7a 0x1a1c09887c5010a 0x1a1a066c0e102ea)) (q (w 0x35406480df0abe 0x3340ec863d0d7e 0x3560418085001a 0x13c2070c14b0555) (w 0x3ce152825308ee 0x97c07ac9970a11 0x4360f883ea81fb 0x52089c0810001))) (q (q (w 0x144a08ac01300a6 0x1502092c3d908ea 0x249431e412784b2 0x4ce261806c8263) (w 0x1b20a1c4c100d9 0x102c0364145898a 0x55639c806c8297 0x1b20adc4ab0821)) (q (w 0x12fc03641718976 0x606270806c82fb 0xd9a0c2c4e500d9 0x83403641958956) (w 0x6ee271806c8343 0x1b20eac21100d9 0x12ac20741d9841e 0x79e3f0806c83cb))))) (q (q (q (q (w 0x1b20f6c30b00d9 0x165403641ef86fa 0x80e428806c83fb 0x1b2102c8a700d9) (w 0x26cc036420d92a2 0x84645b806c841f 0x1b210cc9fd00d9 0x12f4036421b93a6)) (q (w 0x6f60de806c84cb 0x1b2133ca2300d9 0x3c403640338066 0x36e06d806c81e3) (w 0x155a07cc4ab01f1 0x95c036426b8956 0x9f614f806c84af 0x1b202bc05700d9))) (q (q (w 0x7c036427f85d6 0xa4e255833e803f 0x1b214ac93d00d9 0x48c036429792b2) (w 0x5fe255817e8247 0x1b2112c4ab0449 0x112c03641b98372 0x7d60fa806c853b)) (q (w 0x1b20dbc1b700d9 0x12ac0e7427584ea 0x4ee255813a839f 0x1b211dc23b00d9) (w 0x12ac147405380a6 0x1b608a806c851f 0x1b7208ac0d501c5 0xe8c36741d783ae)))) (q (q (q (w 0xcdc4dc429f8d86 0xfec14183cf054b 0xa0e15582a707fe 0x46c0a880450689) (w 0xfec16880930a52 0x115406b80dd07fe 0x19f400a805f008b 0x19ec1cd86750c86)) (q (w 0x51215ac6790c4e 0x13cc48142b783ee 0xff428983fb066e 0x126416c803a857b) (w 0xaac1838497057a 0x75c30f42bd8552 0xfe20ebc3fd025e 0x2c405142cf8662))) (q (q (w 0x2c61c588f3018e 0x222a063c4cb056d 0x26433d42b786ae 0x174c125879685ab) (w 0x1b7216cc5f50cf6 0xe8c1c641ff83fe 0x1e441ca42dd849a 0x3a4007802f0026)) (q (w 0x286405b834f0192 0x20c1f942df816e 0x1e52170c3410002 0x2dc1b282e1045e) (w 0x8be16f83410002 0x8f611e840d0379 0x4041822f0659 0x782117c2df0682)))))) (q (q (q (q (q (w 0xbe402d8777047a 0xd040008083045e 0x16e05b819505be 0x273a043c0870001) (w 0x6cc476817d12fe 0x419587770306 0x5f4195808682fb 0xd940ca82b9059a)) (q (w 0x16c05b802d01d2 0x2dc02d802d001a 0x18c414882bc80b7 0x18ac31186390c7e) (w 0x73437f40878c66 0x6ce3ca832c82fb 0x26c232821303dd 0x6cc17d80010a36))) (q (q (w 0xb4015800701d6 0x65402d80ef004a 0x1e05b83650576 0x1c00081f312e9) (w 0x2dc02d80ef01d6 0x2dc07780eb071e 0x92c11b400780b6 0x1b3c1268164804b)) (q (w 0x1a8406f83988057 0xabc13b402d8c56 0xa1a02dc62b0562 0xb204dc2b1055a) (w 0x272016c2b1055a 0x7cc0ef409d8296 0x16e02d868a816f 0x48a075c7490541)))) (q (q (q (w 0xac415683990192 0x16c350802d0cea 0xacc25b405b8d46 0x6b202dc05b0562) (w 0x1d6435640ef8192 0x33c0fb85ef0136 0x3bc350800300b6 0xb433a862b0d4a)) (q (w 0xaac0b581528007 0x16e12b812a805b 0x1a6204dc179016d 0x5ec006405980b2) (w 0x4c41fd40b7836a 0x265c10d40ef879a 0xa9c13482470102 0x1744291828113d6))) (q (q (w 0xffc1fd833b079a 0xa741cd86c30302 0x11ec03481348247 0x14243af8193132e) (w 0x924152412b8d62 0xec33c82a70552 0x67c1ee808107e6 0xe6c1ff83fb066e)) (q (w 0x1b4436286490256 0xee001862f0246 0xfec055c0ab0729 0xcdc198807100e6) (w 0x19c1d280cf0fda 0x9a400085f30346 0x1ac436286490076 0xee361862f0246))))) (q (q (q (q (w 0x1c04394802d04d1 0xec123825b0312 0x34c11b403b8c5e 0x17cc33c879d043a) (w 0x83c447868e80e3 0x86c368813d03c6 0x1134358807104b6 0x4330803b0d96)) (q (w 0x249c0dd809680e3 0x129c1ae8221030e 0x6441ff4073889a 0xcbc3618001012f) (w 0x1b2c358807100e6 0xfc04b40718076 0x128419783130d86 0x113403881f3026e))) (q (q (w 0xee358803b0d96 0x174a038c0d30469 0x57c0fe40738f76 0xa740c0821b076e) (w 0x9f44a3409784be 0x1be2091c2810dbe 0xffc41983fb033e 0x4141eb857c8257)) (q (w 0x218c092889f1036 0x1b6436b867b034e 0x4ac32586d30dbe 0x41600180870552) (w 0x21c09587090d21 0x4140e282110192 0x78c01d840d00da 0x132c284839b030e)))) (q (q (q (w 0x19ea098c1930a0a 0xe6c043812b1036 0x5c415f89cf002a 0x1414098859f058e) (w 0x7cc0f881930a12 0xb1a043c03b03c6 0x41a050c1790142 0x41e0ba823f0342)) (q (w 0x21d433d87250d11 0x814265828103f2 0x554006813304ae 0x4ac03981048263) (w 0x1424282839b0996 0x4c2039c40d00da 0x31402a894900d2 0xec039818d132e))) (q (q (w 0x284206899900da 0x26b202ac087020e 0x1c6c41d88c7061e 0x1b61dc83b70102) (w 0x4e404089970a12 0x4050825f0072 0x97c04b808700aa 0x24434840398002)) (q (w 0x4ac2e986df0db2 0xe6c036813d00ab 0x142410d818b02ee 0xec4cb81df01c6) (w 0x401c826704be 0x26ac075823a80db 0x1c741bb867280e7 0x1cc00981bf10ea))))))) (q (q (q (q (q (q (w 0x21403480390076 0xc8c09b81130106 0xa6a036c00100da 0x1184290851f1132) (w 0xee40ed8767052a 0xa740c080db076e 0x401c825f00da 0x8ec075827880db)) (q (w 0x404042808302e2 0xe6c02a80e30362 0x64c00f85090a0a 0xe403681f303e2) (w 0xe612f803b0002 0x15606482430339 0x1b6078815f0435 0xe042d783210441))) (q (q (w 0x26842188927077a 0x6240cb8181053a 0xa52036c03900da 0x1b420640738406) (w 0x992036c29d00e6 0x20614e83811312 0x27ac2fe824b0119 0xc42fe4083854e)) (q (w 0x20c10c801313d6 0x86c06d81db03da 0x99423082810102 0xae41c083790fca) (w 0x228400f80730076 0x60401c89a100da 0x27c11b401f853a 0x5439482f10d06)))) (q (q (q (w 0x118444085208063 0x96c018826912ba 0xef4173821b048e 0x1b44508275003e) (w 0xa740c089a100e6 0x1c42fa401f8072 0x1b61cd82d48063 0x1c601d839b1065)) (q (w 0x8d405681f7070d 0x17d412580d30c62 0xe400f806d00e2 0x18fa036c0150076) (w 0x1b7c3018071812a 0xe401d801500da 0x1c401d406d803e 0x1b0401c86030dbe))) (q (q (w 0x20cc03d4071803e 0x6ec1de878f00e7 0x6340ba850504d2 0x76407481c50486) (w 0x96c1cd801f0342 0x3c01c803b00e2 0x1c9405e408180da 0x132c039827b0502)) (q (w 0x1414134813d0166 0x6340c38175009e 0x3c040823f0e2e 0x96c1cd801f0076) (w 0xe44d0806d00e2 0x1b60398268809f 0x7a403d888f02d9 0x1ae134806d00d6))))) (q (q (q (q (w 0xddc03580630d3d 0x1d7c0c982110026 0xec12d828b0a12 0x18e027801f0072) (w 0xc37486570505 0xd7418981d280d7 0x2bc125806a80db 0x180c344869f0df2)) (q (w 0x92c466406b8dbe 0x1ce2fa867b0d22 0x5b203dc06b1066 0x1ac03d807304c6) (w 0x210c466869080d7 0x1b7c05783fe80e7 0x1424197824700e6 0x132c035844d06ba))) (q (q (w 0x66400a406b8fb6 0x218c092802880e7 0x179c2fe83fb0e4a 0x1f6c26580730bee) (w 0x1ce00183d3002a 0x1cc1ae832f0345 0x7c0278063002a 0x1ce01d80710072)) (q (w 0x12244b882d904d1 0x1b428481d306be 0x1422036c44d06ba 0x25c40d8875f05b6) (w 0x78c44180e080f7 0x7dc1558123070e 0x1ec36b8031110e 0x1b436c872904d2)))) (q (q (q (w 0x1cc2fa867b0496 0x18c00a806b00e2 0x13c3ed84cb0376 0x7e01d8039003e) (w 0xc636f817d0719 0x26201cc24d0241 0x45401c867b0eaa 0x93401886f88073)) (q (w 0x541d1883305aa 0x59c4ad81228063 0x1c1c13f82a70556 0x19ec3ab86d90daa) (w 0x241201dc01f0062 0x210c419847105ae 0x1b740ff86f30dee 0xe401d86e70dfe))) (q (q (w 0xaf201cc003003e 0x1bdc23881df03c6 0x1bfc36e86f301aa 0xee00186e70caa) (w 0x25f2018c01f0061 0x23bc0cd84590802 0x13e36b81a702f2 0x126403283350ba5)) (q (w 0x69c02781e303e2 0x1b4c36f87570db2 0x1a0a027c0030c96 0x5f2031c6f70f6a) (w 0xcec39982150faa 0x1941d182ce80d7 0x17542e2886908e2 0x17642f085df11ca)))))) (q (q (q (q (q (w 0x196061800300d6 0x1ae4b7832901c5 0x10408b80191111 0x54c0a783990742) (w 0x1b6001835708aa 0xa9a038c07f0d6d 0x634010406f80de 0xe62039c25b11aa)) (q (w 0x1a0a03dc4a30462 0xc29a407f901a 0x20e00188608103 0x1d6a043c0030af5) (w 0xc294408d8006 0x25e001852c8123 0x9a04cc00313c9 0xc01a40278006))) (q (q (w 0x27e001810e806b 0x4200dc0030035 0xc01440118006 0x1de00180768053) (w 0x12050c0030549 0xc04940058006 0x2b600180f28127 0x8d2001c0030089)) (q (w 0x4a022c4fb018e 0x1d2400940b384c2 0x30e19d85ca817b 0x93427d84af0469) (w 0x35c08d8080818b 0x5441e8802901ba 0x31e1fe83ff02a6 0x19ba06ac3530d05)))) (q (q (q (w 0x77a06dc255017e 0x89c15340e183e2 0x2a2074c4df04a2 0x7a400d40a980e6) (w 0x8e01780228037 0x3ae0c381930861 0x53a078c0190101 0x6425140f3822e)) (q (w 0x80411c4017802e 0x8ac10085ec8203 0x17ac2f985f10e6e 0x17cc49685f0820b) (w 0x53c0888172820f 0x4142f2819d0532 0x17ac2fa810702da 0x17cc1cd87910152))) (q (q (w 0xe6402080f0820b 0x67406380f3029e 0xf441fb80290bca 0x17dc2f98357020a) (w 0x2a42f885f50bce 0x132c0c0839b0f22 0x1f6c2fa80af0f22 0xbca057c39b0f22)) (q (w 0x2040a6806d002e 0x179c2f281170106 0x1242f985f50be2 0xbfc014808d0b0a) (w 0xe841ce85f71086 0xf4c43b83570fe6 0x17c405785f30bea 0x4a014c791003e))))) (q (q (q (q (w 0xe6c1d2801500e6 0x18c2024c0290f22 0x1acc36180290ae6 0x107c01240818092) (w 0x211406980710732 0x12c403984010cf6 0x1b0c04083570d22 0x132c02486b30052)) (q (w 0x961cd87910fb6 0x96012801f0f21 0x6ac31880ef00f1 0x1b3a014c0250276) (w 0x2fc360404988aa 0x1ac441983fb04aa 0x42038c6bf0d66 0x19c12a87ed0082))) (q (q (w 0x1154324862f0d9e 0x33c0144067804a 0x73c012807100ce 0x19e05f83fa8053) (w 0x11fc436832101d5 0xc743a140799282 0x11fc03c886d03ca 0x15e14c805680f3)) (q (w 0x42038c02500e1 0x36c0d5401184aa 0x1b3a040c0250c7a 0x10432486c50022) (w 0x33c0a9814f012a 0x4603880250102 0x18c412a81a1070d 0xf1c068803480e3)))) (q (q (q (w 0x13741a88375072a 0x1a4201ac2270512 0x154c2db803500e2 0xa9c0e082270a6e) (w 0x9436184fb0556 0x1acc369864b0052 0xd600886dd04aa 0x4644b28323132d)) (q (w 0x93c060804480e3 0x674008867b0dba 0xd400a8029004a 0x9422a85f08023) (w 0xbc02b40298022 0x42c48f8744806b 0xd42f581c3029e 0x178c01487090bda))) (q (q (w 0xa600885f31012 0xa401ac8330c05 0xa600885f3004a 0x6c013861913d5) (w 0x9ac08f82690bfa 0x179c2fb85ed01f2 0x2dc07f401b8022 0xbc10588a90282)) (q (w 0x94c02a82410036 0x35c0648601048e 0x67400885f10bca 0xe3403c85fc8037) (w 0x4430080250036 0x10c04c81568037 0x1c7413882a3050a 0x6842f6811d04da))))))))) (q (q (q (q (q (q (q (w 0x154120816703ee 0x179c2fb824704a6 0x35c0ce80c90c02 0x442f885e501ba) (w 0x11fc408886c804f 0x6c013838d0bfa 0x442298601004a 0x942fa8029006a)) (q (w 0x6e00885f30bca 0x11ca013c0c50729 0x942fa85f30006 0x17942f885e70bee) (w 0x242014c0110007 0x81c29882710352 0x1bc06b80dd050a 0x7d42f6811d0e12))) (q (q (w 0x70c12983d50bc6 0x19c1fd8247049a 0x18042f385f7004a 0x17d401485fb0be2) (w 0x442f2801b0be6 0x180c01283c48037 0x442fa80110036 0xa6400580a88023)) (q (w 0xf5430880bd0412 0x1ac41fd800f079a 0x4c00a8011004a 0x20cc359400b8d66) (w 0x2c35886c1004a 0x10418180aa8017 0x54c1fd82d10032 0xa3c3618397029e)))) (q (q (q (w 0x3e22a86490d8a 0x7c012800b019e 0x1154347400b8022 0xa6485802c8037) (w 0xb4415b85510125 0xd61fd83ff08e6 0x18cc021c62f0c62 0x2c012841b0c5a)) (q (w 0x1cdc0fb8146808b 0xb0404385b501d2 0x6741e783d108e6 0x115441983fb0192) (w 0x18cc00884ef004a 0x18bc318862d0c6a 0x4400f800b008a 0x1154007862e8017))) (q (q (w 0x24c0308090801f 0x7c0058002804b 0x1df40ae40038022 0x54c0168069048e) (w 0x60c2b1800b8006 0x54009862d005e 0x28340ae40118006 0x1a412381cb0efa)) (q (w 0x60c0a9802d0e12 0x522016c0030002 0x246c0ee826f0656 0x60c1ab802d0192) (w 0x132016c0030002 0x16040ad809702c2 0xb4c00c82c501c6 0x3cc03480410396))))) (q (q (q (q (w 0x21d4406872d0732 0x4016875501be 0x1d4c1ab841b0006 0xc0008011053e) (w 0x1d5c0b482aa8033 0xa016c67b10ea 0xd40164045814e 0x10c0e780df0cf2)) (q (w 0x73c00780c9008a 0x106c00180010022 0x8414940118032 0x412e818307d6) (w 0x54200cc0110006 0x8617e83450b12 0x10e00887230005 0x37c38080350cf5))) (q (q (w 0x5402181cf001e 0xd200cc41b0032 0x18c4316862f0e46 0x106c00180190c66) (w 0x3643d940118022 0x96450740198006 0x37c00d40358006 0x6e00a81cb0ce6)) (q (w 0x2cc06f80270091 0x10e16e86ca804f 0xd200cc0190029 0x49c001403582ea) (w 0x12606f8100808b 0x201fc03f0005 0x32a026c003008a 0x440f28743063a)))) (q (q (q (w 0x6e00d862880ab 0xe8c02bc72d0c79 0x259c1e3406f8eaa 0x18fa03cc11d004e) (w 0xd5c03780791066 0xa7c013867880f3 0x6400d80790c5e 0x400881e50116)) (q (w 0xfc02a804d0006 0x9e00881e51186 0x18c4348872d0cf5 0x64013803f8d86) (w 0x400881e50116 0x4035804d0006 0x9e00881e50006 0x18e2026c06b0069))) (q (q (w 0x15631e8163071a 0x35c06e86430041 0x15408e845501be 0x9341c6402180de) (w 0xa7c36786cb0cf2 0x64229801b0042 0x794013804d0116 0x8600180010022)) (q (w 0x24403b80931071 0x54c16982c30236 0xe64007814f01e6 0x1a4c322867301be) (w 0x71c31486990d2a 0x1e61ab80030002 0x1c742848069132d 0xc000800304be)))))) (q (q (q (q (q (w 0x80440184b48103 0xd5c02680810c4e 0x440f2808b0032 0x1152040c0030002) (w 0x11c31f408381be 0x120c041863901da 0xad446382f508ce 0x6403c80810736)) (q (w 0x794013804d0116 0x8400180010022 0x1a41cd80f4804f 0x5940a9800f048e) (w 0x18bc34786790e02 0x22c00c8021004e 0x400881e5009a 0x22c00c803f0006))) (q (q (w 0x400881e5009a 0xc000806b0006 0x242010c01103ca 0x2013c0d701ba) (w 0x6201ac003006a 0x6bc0664019942e 0xe8c07b803f801a 0xc3d980e50736)) (q (w 0x8c3d980c9001e 0x11e00180010032 0x324073800b0c61 0x1ecc005c0030002) (w 0x3ca026c0030002 0x12c410f8005014a 0x18c41ab821700c2 0x59c25182c30d86)))) (q (q (q (w 0x1b5c36a8103009a 0x98402386b30c96 0x840088229006a 0x11e0f9808e800b) (w 0x6c3aa8057053d 0xe6c07b80150746 0x11a00dc0050006 0x400d83ff065e)) (q (w 0x1b0a00dc0210006 0x1a4433d8103016a 0x84008801b009b 0x1b200dc005002a) (w 0x18d432686c703d6 0x74176808c80af 0x66c00b80f30122 0x37c43a835700c2))) (q (q (w 0xa7c06686f30caa 0x5e0e780150eaa 0xe6c001800101ee 0x7407b863c803b) (w 0xe6c1d1839d0742 0x1a02036c0150006 0x1c0406b8643004a 0xd2a012c015128a)) (q (w 0xa34076822d0f7a 0xb0c1c880250c4e 0xfec02f83cd0582 0x73c02b806d001e) (w 0x4400d8005002a 0xdcc00e406d8042 0x12c403d84ef05a6 0xd5c10b802d128a))))) (q (q (q (q (w 0x19ec08186c30c62 0x8403686d70daa 0x4400d8005002a 0xe8c039803e800b) (w 0x324072800f0736 0xc00080230f66 0xc00080350032 0x91c02e40198042)) (q (w 0x3240fb80770482 0x35c06e871d00c2 0x18c41ab8709042e 0x40e386910d86) (w 0x6e32586b30006 0xfc2005c00b0489 0x59c0bf870704ba 0x12c40fb84cb0016))) (q (q (w 0x6c3618357042e 0x1b5c36a86d90206 0x1400180190d66 0x142005c0210022) (w 0x12dc0448041060e 0x21d4406804902de 0x35411240198402 0x1a0439686968037)) (q (w 0x190c013401d8d92 0x276c384809300c2 0x73c1ab8079016a 0x8e00a80570806) (w 0x192434780190cf1 0x73c00e84030046 0x2c00d801500ae 0x660088021000a)))) (q (q (q (w 0x189c3c080b50c51 0x6200ec0150c5e 0x15c00d801d0b9a 0x540108011000a) (w 0x84008804d0016 0x3f200cc00b002a 0x6e001887500d2 0x241c33c84cb1361)) (q (w 0x400b801b0466 0x5e1cd80150006 0x18f41ab88030961 0xe8400b862f0f02) (w 0x641cd83a3073a 0x2c010801500ae 0x28415540178022 0xa341e781fb045a))) (q (q (w 0x18bc31186270c72 0xb041618391004a 0x3c1fd83ff00be 0x140e78057002e) (w 0x2c00a80210022 0xb42d9801a800b 0x19ec361863106ae 0x40058015000a)) (q (w 0x96403e40058006 0x30c097400b8006 0xe3412383eb03e2 0x1a4434e81cb00b2) (w 0x3e00180010026 0x1b2c14f87330ba1 0x3241f5870903e2 0x3c00980a704b2))))))) (q (q (q (q (q (w 0x4600180010016 0x324034826f1235 0x4436187090e3a 0x4005800f0306) (w 0x3e002801f0006 0x164008c833013d 0x1a54349869d0396 0x400286910d1e)) (q (w 0x158c38440178006 0xc0008045002e 0xcdc05080ac802f 0x1edc11183750a22) (w 0x4a409783e1013e 0x1b1c367829f0d96 0x5c32486c50d86 0x1400780450026))) (q (q (w 0x7a007c0030002 0x4a007c00f000a 0xac3474017825a 0x12a00cc6790e02) (w 0x1a0c15f803d066e 0x26c21882971192 0x4c002899702f2 0x1d541ff86430cfa)) (q (w 0xbf403480df01ba 0x47438e8709005a 0x4c0018001002e 0x203434440198032) (w 0xcac3ba401b9066 0x1cb43aa401d8136 0x6e08e80130036 0x1eba00cc00f0031)))) (q (q (q (w 0x7440238033030a 0x8600281f300e2 0x19fc33e809f0d0d 0x1bc03f872d0047) (w 0x400d850d0042 0x6400980050006 0xb40078017023a 0xa200bc00f0026)) (q (w 0x19e438086cf049a 0x3c0018001002e 0x4ba007c005003e 0x2c12c810d0e26) (w 0x18c400980030002 0x7402a400b8c7a 0xe8c00180010016 0x3c31880130c7a))) (q (q (w 0x18cc00886388017 0x4c1d18635008a 0x46002862f0c7a 0x58c41980670c7d) (w 0xc000800b0022 0x4c31e83a30c5e 0x1400f800f0c62 0x9bc07280fa8017)) (q (w 0x60c017821103ce 0x187a007c0050006 0x1d541d1863d0b72 0x4600a83fb053e) (w 0x4e001801d0001 0xc000811301c1 0xfdc39981a4802f 0x540eb80110e56))))) (q (q (q (q (w 0xc000800b001e 0x40bc80170026 0x3ac09f40178006 0x10c33c40198596) (w 0x640dc803b0062 0x5c009809d02f2 0x4002800f002a 0x1400f800b0006)) (q (w 0x14c0db840c8027 0x14740a24017800a 0x5543b482a10176 0xca405c800d0476) (w 0x10340d880e3010a 0x83200dca17000a 0x4cc3d787d70a3a 0x340ea820503de))) (q (q (w 0x1450b81f3027e 0xbec03a82c88043 0x42448782030776 0x72400381430162) (w 0x4e401b818f02b2 0x1ac006813f010a 0xc00080050016 0xf8c4a28022800f)) (q (w 0xfdc395850d069e 0x4410680a30502 0x1c0ea820503ae 0x285c00d805b0042) (w 0x40028017002a 0x7c009800b0006 0x1d2411d4007800a 0x4620680e3010a)))) (q (q (q (w 0x21a419d87c90b49 0x78c00a80630556 0xe403286ca802b 0x7cc3e28273002a) (w 0x4fc042813903c6 0x1ac00f81bd001a 0x1c00b8a170022 0x4002800b0026)) (q (w 0x6e4106400d8006 0x44006800903aa 0x1c002801f142e 0xc000800b0026) (w 0x2c0078428800f 0xc00086310d86 0x13a004c0070d66 0x6436e809d0372))) (q (w 0x3c004801f003a 0x1c00580030002 0x5c0164009800a 0x2c0018001003e) (w 0x1acc0048631000a 0xe 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h32 h55 h59 h61 h64 h79 h84 h95 h96 h97 h103 h119 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076223 := ⟨⟨⟨⟨⟨(R u1 Z13 1),Z1248,Z2488,Z3938⟩,⟨(R u103 Z336 103),Z1500,Z2782,Z4045⟩,⟨Z613,(R u34 Z1911 34),Z3113,Z613⟩,⟨Z960,(R u98 Z2154 98),Z3644,Z960⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1299 18),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3960⟩,⟨(R u1 Z411 1),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R Z2907 u119 119) u128 128),(R Z4081 u107 107)⟩,⟨Z638,(R u111 (R u103 Z1989 103) 111),(R (R Z3225 u125 125) u128 128),Z638⟩,⟨Z1032,Z2228,Z3765,Z1032⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1390 u95 95) u123 123),(R Z2673 u20 20),Z3981⟩,⟨Z486,Z1754,(R (R Z2959 u123 123) u125 125),(R Z4123 u107 107)⟩,⟨Z718,(R u103 Z2041 103),Z3422,Z718⟩,⟨(R u18 Z1087 18),Z2283,Z3896,(R u18 Z1087 18)⟩⟩,⟨⟨Z282,Z1447,Z2733,(R Z4024 u109 109)⟩,⟨Z532,(R u98 Z1828 98),Z2992,Z4143⟩,⟨(R u18 (R u1 Z838 1) 18),Z2089,Z3521,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2343,Z3917,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1260,Z2513,Z3943⟩,⟨Z363,(R u32 Z1504 32),(R (R Z2804 u86 86) u114 114),Z4049⟩,⟨Z617,(R u34 Z1923 34),(R (R Z3122 u123 123) u128 128),Z617⟩,⟨(R u84 (R u82 Z998 82) 84),(R u98 Z2161 98),Z3670,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u65 Z127 65),Z1341,Z2623,(R Z3965 u79 79)⟩,⟨(R u1 Z423 1),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),(R Z2911 u128 128),Z4095⟩,⟨Z652,(R u111 (R u103 Z1999 103) 111),Z3317,Z652⟩,⟨Z1043,Z2233,Z3799,Z1043⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1395 32),(R u84 Z2682 84),(R Z3997 u109 109)⟩,⟨Z512,(R u103 Z1779 103),(R (R Z2964 u123 123) u125 125),(R Z4128 u109 109)⟩,⟨Z722,Z2053,Z3449,Z722⟩,⟨Z1130,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3901,Z1130⟩⟩,⟨⟨Z300,Z1464,(R (R Z2748 u119 119) u125 125),Z4029⟩,⟨(R (R Z560 u79 79) u107 107),Z1850,(R (R Z3015 u90 90) u114 114),Z4151⟩,⟨Z934,Z2117,Z3582,Z934⟩,⟨(R u32 Z1191 32),Z2354,Z3922,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1280,(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z3950 u107 107)⟩,⟨Z380,(R u32 Z1514 32),Z2875,(R Z4056 u112 112)⟩,⟨Z622,(R u98 Z1942 98),Z3196,Z622⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2185,Z3697,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨Z139,Z1355,(R (R Z2645 u119 119) u123 123),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u65 Z441 65),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2933 u59 59) u61 61) u185 185),(R (R Z4114 u107 107) u109 109)⟩,⟨Z698,Z2025,Z3323,Z698⟩,⟨Z1064,Z2241,Z3817,Z1064⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1406 32),(R u84 Z2693 84),Z4009⟩,⟨Z521,(R u34 Z1800 34),Z2969,(R Z4132 u109 109)⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),Z2065,Z3493,(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2331,(R Z3908 u109 109),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z314,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2755,Z4033⟩,⟨Z565,(R Z1874 u39 39),Z3086,Z4159⟩,⟨(R Z938 u20 20),(R u34 Z2128 34),Z3602,(R Z938 u20 20)⟩,⟨(R u84 Z1214 84),(R (R Z2377 u109 109) u112 112),(R Z3929 u107 107),(R u84 Z1214 84)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1286 u81 81) u90 90),(R u34 (R u18 Z2561 18) 34),Z3956⟩,⟨Z402,Z1536,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4061⟩,⟨Z632,(R u98 Z1950 98),(R (R (R Z3201 u61 61) u64 64) u190 190),Z632⟩,⟨(R u84 Z1021 84),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3726,(R u84 Z1021 84)⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2653,(R Z3977 u79 79)⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),Z2946,(R Z4119 u107 107)⟩,⟨Z703,Z2029,Z3357,Z703⟩,⟨(R (R Z1072 u81 81) u86 86),Z2269,Z3854,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z238 65),(R u84 Z1428 84),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4017⟩,⟨Z528,(R u34 Z1811 34),Z2978,(R Z4137 u112 112)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z2077,Z3500,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨Z1167,Z2337,Z3913,Z1167⟩⟩,⟨⟨Z329,(R (R Z1495 u95 95) u125 125),Z2776,(R Z4040 u109 109)⟩,⟨Z598,(R u103 Z1894 103),(R (R (R Z3093 u59 59) u64 64) u188 188),Z4164⟩,⟨(R u84 Z950 84),(R u98 Z2145 98),Z3635,(R u84 Z950 84)⟩,⟨Z1236,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3934,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1254,Z2499,Z3939⟩,⟨(R u103 Z342 103),(R u32 Z1501 32),Z2787,Z4046⟩,⟨Z614,(R u34 Z1916 34),(R (R Z3118 u123 123) u128 128),Z614⟩,⟨Z961,(R u98 Z2157 98),Z3651,Z961⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1303 18),(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z3961 u79 79)⟩,⟨(R u1 Z417 1),(R u32 Z1617 32),(R Z2908 u119 119),(R Z4083 u109 109)⟩,⟨Z640,(R u111 (R u103 Z1993 103) 111),(R (R Z3226 u125 125) u128 128),Z640⟩,⟨Z1037,Z2229,Z3773,Z1037⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1392 u95 95) u123 123),Z2678,Z3983⟩,⟨Z498,Z1766,(R (R Z2960 u123 123) u125 125),(R (R Z4124 u109 109) u112 112)⟩,⟨Z719,(R u103 Z2043 103),Z3428,Z719⟩,⟨(R u18 Z1089 18),Z2285,(R Z3897 u79 79),(R u18 Z1089 18)⟩⟩,⟨⟨Z288,Z1452,Z2736,(R Z4025 u112 112)⟩,⟨Z534,(R u98 Z1836 98),Z2994,Z4145⟩,⟨(R u18 (R u1 Z840 1) 18),Z2100,Z3553,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,Z2344,Z3918,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1273,Z2525,Z3944⟩,⟨(R (R Z374 u16 16) u136 136),Z1510,(R (R Z2805 u86 86) u114 114),Z4051⟩,⟨Z618,(R u98 Z1936 98),(R Z3123 u128 128),Z618⟩,⟨(R u84 (R u82 Z999 82) 84),(R u98 Z2163 98),Z3689,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u65 Z128 65),Z1343,Z2636,(R Z3967 u79 79)⟩,⟨(R u1 Z424 1),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z2912,Z4097⟩,⟨(R (R Z666 u79 79) u109 109),(R u111 (R u103 Z2002 103) 111),Z3318,(R (R Z666 u79 79) u109 109)⟩,⟨Z1044,Z2235,Z3800,Z1044⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1400 32),Z2690,(R Z3999 u112 112)⟩,⟨Z513,(R u103 Z1791 103),Z2965,(R Z4129 u109 109)⟩,⟨Z723,Z2056,Z3488,Z723⟩,⟨Z1132,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3902,Z1132⟩⟩,⟨⟨Z302,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2750 u119 119) u125 125),Z4030⟩,⟨(R (R Z561 u79 79) u107 107),Z1852,(R (R Z3016 u90 90) u114 114),Z4154⟩,⟨Z935,(R u34 Z2119 34),Z3585,Z935⟩,⟨(R u32 Z1196 32),Z2374,Z3923,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1282 u81 81) u90 90),(R u34 (R u18 Z2551 18) 34),(R Z3951 u109 109)⟩,⟨Z384,(R u32 Z1515 32),Z2878,Z4057⟩,⟨Z628,(R u98 Z1943 98),(R (R (R Z3198 u61 61) u64 64) u190 190),Z628⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3703,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2646 u119 119) u123 123),(R Z3973 u79 79)⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1669 1) 34),(R (R (R Z2934 u59 59) u61 61) u185 185),(R (R Z4115 u107 107) u112 112)⟩,⟨Z700,Z2026,Z3325,Z700⟩,⟨Z1065,Z2242,Z3823,Z1065⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1407 32),Z2700,Z4011⟩,⟨Z522,(R u34 Z1801 34),Z2971,(R Z4133 u112 112)⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),Z2067,Z3495,(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2332,(R Z3909 u112 112),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z317,Z1478,Z2761,Z4034⟩,⟨(R (R Z588 u16 16) u140 140),(R Z1875 u39 39),Z3087,Z4160⟩,⟨(R Z941 u20 20),(R u34 Z2131 34),Z3613,(R Z941 u20 20)⟩,⟨(R u84 Z1215 84),(R (R Z2378 u109 109) u112 112),(R Z3930 u109 109),(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1290 18),Z2594,Z3957⟩,⟨Z403,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4062⟩,⟨Z633,(R u103 Z1985 103),Z3220,Z633⟩,⟨Z1023,Z2223,Z3745,Z1023⟩⟩,⟨⟨(R u84 Z187 84),Z1370,Z2655,(R Z3978 u79 79)⟩,⟨(R u65 Z450 65),(R u98 Z1739 98),Z2947,(R Z4120 u107 107)⟩,⟨Z705,Z2031,Z3384,Z705⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2270 u107 107) u112 112),Z3866,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z239 65),(R u84 Z1429 84),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4018⟩,⟨Z529,(R u34 Z1812 34),Z2989,(R Z4138 u112 112)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z2080,Z3505,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2339,Z3914,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z1496 u95 95) u125 125),Z2778,(R Z4041 u112 112)⟩,⟨Z604,(R (R Z1903 u97 97) u109 109),(R (R (R Z3094 u59 59) u64 64) u188 188),Z4165⟩,⟨(R u84 Z951 84),(R u98 Z2148 98),Z3639,(R u84 Z951 84)⟩,⟨Z1239,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3935,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1256,Z2511,(R Z3940 u79 79)⟩,⟨(R u103 Z345 103),(R u32 Z1502 32),Z2793,Z4047⟩,⟨Z615,(R u34 Z1917 34),(R (R Z3119 u123 123) u128 128),Z615⟩,⟨Z963,(R u98 Z2158 98),Z3661,Z963⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1305 18),(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z3963 u79 79)⟩,⟨(R u1 Z420 1),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R (R Z2909 u119 119) u128 128),(R Z4085 u112 112)⟩,⟨Z643,(R u111 (R u103 Z1995 103) 111),(R (R Z3227 u125 125) u128 128),Z643⟩,⟨Z1038,Z2230,Z3774,Z1038⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1393 u95 95) u123 123),(R u84 Z2680 84),Z3985⟩,⟨(R (R Z509 u66 66) u90 90),(R Z1769 u39 39),(R (R Z2961 u123 123) u125 125),(R Z4125 u109 109)⟩,⟨Z720,(R u103 Z2044 103),Z3441,Z720⟩,⟨(R u18 Z1094 18),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3898,(R u18 Z1094 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1453,Z2745,Z4026⟩,⟨Z541,(R u98 Z1837 98),Z2997,Z4147⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3559,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R u32 Z1184 32),Z2345,(R Z3919 u79 79),(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1274,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3945⟩,⟨(R (R Z377 u16 16) u136 136),(R u32 Z1512 32),Z2859,(R Z4054 u107 107)⟩,⟨Z619,(R u98 Z1937 98),Z3177,Z619⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2172,Z3690,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u65 Z129 65),Z1344,(R (R Z2641 u119 119) u123 123),(R (R Z3970 u79 79) u107 107)⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1663 1) 34),Z2921,Z4099⟩,⟨(R (R Z670 u79 79) u109 109),(R (R u103 Z2007 103) u119 119),Z3319,(R (R Z670 u79 79) u109 109)⟩,⟨Z1046,Z2236,Z3813,Z1046⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1401 32),(R u84 Z2691 84),Z4005⟩,⟨Z518,(R (R Z1796 u97 97) u107 107),Z2966,(R Z4130 u109 109)⟩,⟨Z735,(R Z2063 u112 112),Z3489,Z735⟩,⟨Z1135,Z2329,Z3904,Z1135⟩⟩,⟨⟨Z305,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2752 u119 119) u125 125),Z4031⟩,⟨(R (R Z563 u79 79) u107 107),Z1860,(R (R Z3017 u90 90) u114 114),Z4156⟩,⟨Z936,(R u34 Z2122 34),Z3586,Z936⟩,⟨(R u32 Z1197 32),Z2375,Z3924,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1283 u81 81) u90 90),(R u34 (R u18 Z2557 18) 34),(R Z3952 u112 112)⟩,⟨Z400,(R u32 Z1516 32),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4059⟩,⟨Z630,(R u98 Z1944 98),(R (R (R Z3199 u61 61) u64 64) u190 190),Z630⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3704,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨Z172,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2647,(R Z3975 u79 79)⟩,⟨(R u65 Z446 65),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4116 u107 107)⟩,⟨Z701,Z2027,Z3327,Z701⟩,⟨Z1069,Z2247,Z3848,Z1069⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1413 32),Z2706,Z4013⟩,⟨Z524,(R u34 Z1802 34),Z2972,(R Z4135 u112 112)⟩,⟨Z814,Z2070,Z3496,Z814⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2333,Z3910,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R Z322 u39 39),Z1479,Z2767,Z4036⟩,⟨(R (R Z590 u16 16) u140 140),(R u103 Z1881 103),Z3091,Z4162⟩,⟨(R u84 Z948 84),(R u34 Z2134 34),Z3632,(R u84 Z948 84)⟩,⟨(R u84 Z1227 84),(R (R Z2379 u109 109) u112 112),(R Z3931 u112 112),(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1293 18),Z2598,Z3958⟩,⟨Z404,(R (R (R Z1548 u86 86) u90 90) u96 96),Z2897,Z4063⟩,⟨Z634,(R u111 (R u103 Z1986 103) 111),Z3221,Z634⟩,⟨Z1025,Z2224,Z3747,Z1025⟩⟩,⟨⟨Z194,Z1381,Z2664,(R Z3979 u79 79)⟩,⟨(R u65 Z452 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2948,(R Z4121 u107 107)⟩,⟨Z710,(R Z2034 u39 39),Z3385,Z710⟩,⟨(R u18 Z1077 18),(R (R Z2271 u107 107) u112 112),Z3868,(R u18 Z1077 18)⟩⟩,⟨⟨Z244,Z1430,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4020⟩,⟨Z530,(R u98 Z1826 98),Z2990,(R Z4139 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2083,Z3506,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2341,Z3915,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z332,(R (R Z1497 u95 95) u125 125),Z2779,Z4042⟩,⟨Z610,Z1905,(R (R (R Z3096 u59 59) u64 64) u188 188),Z4166⟩,⟨(R u84 Z952 84),(R u98 Z2151 98),Z3641,(R u84 Z952 84)⟩,⟨Z1242,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3936,Z1242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1259,Z2512,Z3941⟩,⟨Z353,(R u32 Z1503 32),(R (R Z2802 u86 86) u114 114),Z4048⟩,⟨Z616,(R u34 Z1922 34),(R (R Z3120 u123 123) u128 128),Z616⟩,⟨(R u84 (R u82 Z997 82) 84),(R u98 Z2160 98),Z3665,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1306 18),(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3964 u79 79)⟩,⟨(R u1 Z421 1),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R (R Z2910 u119 119) u128 128),Z4093⟩,⟨Z650,(R u103 Z1997 103),(R Z3229 u128 128),Z650⟩,⟨Z1039,Z2231,Z3793,Z1039⟩⟩,⟨⟨(R u1 Z211 1),Z1394,Z2681,(R Z3995 u107 107)⟩,⟨(R (R Z510 u66 66) u90 90),(R u103 Z1778 103),(R Z2963 u125 125),(R Z4127 u109 109)⟩,⟨Z721,(R u103 Z2047 103),Z3445,Z721⟩,⟨Z1129,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3900,Z1129⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1455,(R (R Z2747 u119 119) u125 125),Z4028⟩,⟨Z546,(R u98 Z1839 98),Z3003,Z4149⟩,⟨Z917,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3560,Z917⟩,⟨(R u32 Z1190 32),Z2348,Z3920,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨Z88,Z1277,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3947⟩,⟨(R (R Z379 u16 16) u136 136),(R u32 Z1513 32),Z2871,(R Z4055 u109 109)⟩,⟨Z621,(R u98 Z1938 98),Z3194,Z621⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2174,Z3691,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u65 Z130 65),Z1349,(R (R Z2642 u119 119) u123 123),(R (R Z3971 u79 79) u109 109)⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1666 1) 34),Z2922,Z4101⟩,⟨Z671,Z2011,Z3321,Z671⟩,⟨Z1063,Z2240,Z3816,Z1063⟩⟩,⟨⟨(R u65 Z226 65),Z1404,(R u84 Z2692 84),Z4007⟩,⟨Z519,Z1799,Z2968,(R Z4131 u109 109)⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),Z2064,Z3491,(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1150 u31 31) u151 151),Z2330,(R Z3907 u107 107),(R (R Z1150 u31 31) u151 151)⟩⟩,⟨⟨Z308,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2753,Z4032⟩,⟨(R (R Z564 u79 79) u107 107),Z1872,Z3071,Z4158⟩,⟨Z937,(R u34 Z2125 34),Z3598,Z937⟩,⟨(R u32 Z1202 32),(R (R Z2376 u109 109) u112 112),Z3926,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1285 u81 81) u90 90),(R u34 (R u18 Z2560 18) 34),Z3953⟩,⟨Z401,Z1525,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4060⟩,⟨Z631,(R u98 Z1948 98),(R (R (R Z3200 u61 61) u64 64) u190 190),Z631⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3706,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u84 Z175 84),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2652,(R Z3976 u79 79)⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4118 u107 107)⟩,⟨Z702,Z2028,Z3328,Z702⟩,⟨(R (R Z1070 u81 81) u86 86),Z2265,Z3849,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1418 u20 20),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4015⟩,⟨Z525,(R u34 Z1810 34),Z2977,(R Z4136 u112 112)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z2076,Z3498,(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2335,Z3912,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R Z323 u39 39),Z1490,Z2768,(R Z4039 u107 107)⟩,⟨Z595,(R u103 Z1882 103),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4163⟩,⟨(R u84 Z949 84),(R u34 Z2135 34),Z3633,(R u84 Z949 84)⟩,⟨Z1235,Z2446,Z3932,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1297 18),Z2610,Z3959⟩,⟨Z405,(R (R Z1549 u90 90) u96 96),(R (R Z2906 u119 119) u128 128),Z4064⟩,⟨Z637,(R u103 Z1988 103),(R (R Z3224 u125 125) u128 128),Z637⟩,⟨Z1027,Z2226,Z3756,Z1027⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1389 u95 95) u123 123),(R Z2671 u20 20),(R Z3980 u79 79)⟩,⟨(R Z484 u2 2),Z1746,Z2958,(R Z4122 u107 107)⟩,⟨Z713,(R u103 Z2040 103),Z3412,Z713⟩,⟨(R u18 Z1081 18),Z2281,Z3895,(R u18 Z1081 18)⟩⟩,⟨⟨Z275,(R u84 Z1440 84),Z2732,(R Z4023 u107 107)⟩,⟨Z531,(R u98 Z1827 98),Z2991,(R Z4140 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2086,Z3517,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2342,Z3916,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z1499 u95 95) u125 125),Z2781,Z4044⟩,⟨Z612,(R u34 Z1906 34),Z3111,Z4167⟩,⟨(R u84 Z953 84),(R u98 Z2152 98),Z3642,(R u84 Z953 84)⟩,⟨Z1247,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3937,Z1247⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
