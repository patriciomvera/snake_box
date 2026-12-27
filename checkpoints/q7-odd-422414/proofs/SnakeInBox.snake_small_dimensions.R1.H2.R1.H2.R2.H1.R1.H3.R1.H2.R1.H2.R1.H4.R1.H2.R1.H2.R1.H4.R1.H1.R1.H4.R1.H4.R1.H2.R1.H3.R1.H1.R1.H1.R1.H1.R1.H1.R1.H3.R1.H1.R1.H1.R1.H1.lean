import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2574694 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369764960) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766601) (lf 66526426865689) (lf 3424567)) (node (lf 25839664226315) (lf 133603213598867) (lf 15101296848) (lf 3187075)) (node (lf 30238247673863) (lf 1876173) (lf 1974507) (lf 128653330300956)) (node (lf 85837127663781805736280084) (lf 44535523139599) (lf 14020102025498824900700) (lf 102266795671606))) (node (node (node (lf 4764852231) (lf 16644874360) (lf 4764852231) (lf 4764852231)) (lf 8633913991695816810658) (lf 120960977551514) (lf 3260741)) (node (lf 113809185431687) (lf 170427993604118) (lf 1876195) (lf 95667175669776)) (node (lf 12282159239) (lf 5436416071) (lf 64329148555347) (lf 15369224222)) (node (lf 87421510402190) (lf 53331750412361) (lf 3195139) (lf 119859250413626))) (node (node (node (lf 84122371432583) (lf 138554706460786) (lf 84122371432583) (lf 84122371432583)) (lf 166029410254862) (lf 139103053766869) (lf 3473755)) (node (lf 936828446616682632) (lf 1414163272303001642) (lf 66527500754985) (lf 85772107743256)) (node (lf 50031738724379) (lf 58829979639883) (lf 68727597867123) (lf 13825761358)) (node (lf 10625756950164884652048) (lf 1728595) (lf 3178773) (lf 1876163))) (node (node (lf 13624270987) (lf 63225610018867) (lf 9298154428528259072156) (lf 3457387)) (node (lf 14161436819) (lf 581699) (lf 15906726059) (lf 133051108442136)) (node (lf 120409073885339) (lf 5436448843) (lf 9150688575524852891828) (lf 16912769148)) (node (lf 1876149) (lf 6241820693) (lf 3178785) (lf 126457662455886)))) (node (node (node (node (lf 1597575) (lf 133055940280416) (lf 1597575) (lf 1597575)) (lf 32438747488267) (lf 1794139) (lf 3359035)) (node (lf 43432789811215) (lf 8929061900174174208146) (lf 1859683) (lf 3416479)) (node (lf 87421443301523) (lf 56630151028807) (lf 1925351) (lf 138548935098396)) (node (lf 990878240020267148) (lf 12322848423588720590862) (lf 139104597410012) (lf 119858981978166))) (node (node (node (lf 13355786375) (lf 16108011622) (lf 13355786375) (lf 13355786375)) (lf 7315234859) (lf 53332555817037) (lf 3244363)) (node (lf 113810124955787) (lf 12282290327) (lf 1892455) (lf 13087408144)) (node (lf 48929945346057) (lf 7047094345) (lf 1666395641519685682) (lf 133051511095326)) (node (lf 10671538318) (lf 114912858316945) (lf 3326211) (lf 126456320278586))) (node (node (lf 1138699) (lf 11745419407) (lf 139103053766813) (lf 3318163)) (node (lf 3422740499) (lf 102816351084699) (lf 136904835915977) (lf 95667712540696)) (node (lf 50029859659787) (lf 99740291233316286277107722) (lf 68727597867093) (lf 1335397)) (node (lf 417827) (lf 12470512450370236071954) (lf 3375385) (lf 1966147))) (node (node (lf 7453250302387237781643) (lf 63225610002451) (lf 6510338079) (lf 3482023)) (node (lf 29139004497941) (lf 1630403) (lf 1941613) (lf 10940022812)) (node (lf 120407194820747) (lf 7315529805) (lf 66528306077785) (lf 13087653934)) (node (lf 56628003282983) (lf 14295916693) (lf 3326245) (lf 136353267253326)))) (node (node (node (node (lf 1335443) (lf 15436914790) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 12765570287955624935450) (lf 3522875)) (node (lf 43433863536651) (lf 7852236853) (lf 106994141370980030466244642) (lf 3441023)) (node (lf 10268893319) (lf 13893181639) (lf 1892527) (lf 100066161770526)) (node (lf 1302559) (lf 14027448463) (lf 139104597410012) (lf 126456051843126))) (node (node (node (lf 11208417415) (lf 16108044394) (lf 11208417415) (lf 11208417415)) (lf 11611234445) (lf 68725987057749) (lf 3490127)) (node (lf 7600842263877932630150) (lf 2039991) (lf 1612345298024710182) (lf 9664503824)) (node (lf 10268893321) (lf 15638012103) (lf 134706483585203) (lf 11678277678)) (node (lf 53328528793629) (lf 123709085573265) (lf 3514795) (lf 136351925076026))) (node (node (lf 2885902347) (lf 1974447) (lf 123709890863261) (lf 3539297)) (node (lf 5570453523) (lf 12550750362) (lf 1117024664621449416) (lf 113259898847256)) (node (lf 87421711769747) (lf 129206375243915) (lf 139104933028083) (lf 15704809578)) (node (lf 1466531) (lf 14698569875) (lf 3244315) (lf 16643981379))) (node (node (lf 9887797121271134814221) (lf 92487031319405306755432466) (lf 1843297) (lf 3178869)) (node (lf 99516339658901) (lf 11953940565911115726914) (lf 13429788191944442740780) (lf 10469531676)) (node (lf 6862900449933387776138) (lf 15906480331) (lf 1693423836756508760) (lf 11677769774)) (node (lf 56628003266567) (lf 1720518) (lf 3440943) (lf 15369715802)))) (node (node (node (node (lf 1006706695) (lf 1966309) (lf 1006706695) (lf 1006706695)) (lf 102816082649227) (lf 120410684874907) (lf 3547567)) (node (lf 43433863667727) (lf 2007221) (lf 827491) (lf 83572547584016)) (node (lf 12282159251) (lf 13893165191) (lf 16175145169) (lf 113260301500446)) (node (lf 10551960966121102983182) (lf 13893165199) (lf 8658067553) (lf 136351656640566))) (node (node (node (lf 1122313) (lf 16242311282) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 123709890978005) (lf 3342675)) (node (lf 9731956877) (lf 136351657132184) (lf 15504007335) (lf 16107307024)) (node (lf 17044376608779) (lf 1044949476249747592) (lf 134156727763122) (lf 12483584058)) (node (lf 18143888220177) (lf 123709085524113) (lf 3490059) (lf 14631329882))) (node (node (lf 11476770955) (lf 1974417) (lf 9298167940976811344076) (lf 3457383)) (node (lf 12013723795) (lf 33539064438813) (lf 1630362445917470762) (lf 15369175064)) (node (lf 102814874558611) (lf 8043708269824413548682) (lf 139104664576181) (lf 16241680498)) (node (lf 1417379) (lf 5973385299) (lf 3440927) (lf 119860592590926))) (node (node (lf 112711552966797) (lf 133603213615283) (lf 106389051217826615441096736) (lf 3375481)) (node (lf 17044108140563) (lf 1679561) (lf 139104396091597) (lf 123155772080156)) (node (lf 8043618171440365453450) (lf 14027432077) (lf 2072701) (lf 16107552814)) (node (lf 819750800901554310) (lf 1622166) (lf 3162419) (lf 133055537627226))))) (node (node (node (node (node (lf 1138823) (lf 126458870415456) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 66526963769417) (lf 3473719)) (node (lf 25839664226311) (lf 6863008549520194945170) (lf 1843420) (lf 3219847)) (node (lf 30238650327059) (lf 1876181) (lf 1974503) (lf 16107405340)) (node (lf 85837127663781805736280076) (lf 44535523106831) (lf 14020102025498824769596) (lf 12214362166))) (node (node (node (lf 2617434119) (lf 16912449637) (lf 2617434119) (lf 2617434119)) (lf 8633859947400709554314) (lf 120410617757850) (lf 3293509)) (node (lf 96217938927759) (lf 1396146124410372118) (lf 1908965) (lf 100065222246416)) (node (lf 6715326495144419672198) (lf 5973286983) (lf 64329148424243) (lf 126454441230366)) (node (lf 87421510402190) (lf 53331750412305) (lf 3227907) (lf 123157785346106))) (node (node (node (lf 110511187435657) (lf 138555109113976) (lf 110511187435657) (lf 110511187435657)) (lf 166029410222094) (lf 121510733455517) (lf 3490139)) (node (lf 1204243) (lf 1414163272303001626) (lf 13282128667113555558440) (lf 86871619387416)) (node (lf 32437673615379) (lf 50033081278475) (lf 66528306159701) (lf 14630469667)) (node (lf 1335331) (lf 63228026200147) (lf 3227925) (lf 15435874371))) (node (node (lf 11476885643) (lf 63225878454323) (lf 9298167940976408625308) (lf 3178861)) (node (lf 7748434236364146507923) (lf 614467) (lf 15772442827) (lf 136349643374616)) (node (lf 102815008776339) (lf 6241755211) (lf 9298262528114529304756) (lf 100067235512366)) (node (lf 125356406571170) (lf 7852433429) (lf 3178789) (lf 128656685744206)))) (node (node (node (node (lf 1204363) (lf 136354475212896) (lf 1204363) (lf 1204363)) (lf 58827831894059) (lf 51133398278171) (lf 3391803)) (node (lf 43433863553039) (lf 1482805) (lf 63229100089443) (lf 3359103)) (node (lf 10268893331) (lf 56630151012359) (lf 1925327) (lf 10603487262)) (node (lf 120956816408724) (lf 12322848423038629232654) (lf 16980541676) (lf 123157516910646))) (node (node (node (lf 10134610055) (lf 133056342933606) (lf 10134610055) (lf 10134610055)) (lf 4094009357) (lf 68725987057755) (lf 3342667)) (node (lf 96217938911367) (lf 100617260679318) (lf 1612345848116297798) (lf 113259361976336)) (node (lf 10330573015638421454868) (lf 5436416009) (lf 1666395090623021106) (lf 136350046027806)) (node (lf 87421510402190) (lf 123709085573321) (lf 3350935) (lf 128655343566906))) (node (node (lf 1812062219) (lf 1433743) (lf 139103322218709) (lf 3375457)) (node (lf 5570224147) (lf 102816283967642) (lf 136905372803273) (lf 100065759117336)) (node (lf 50031738740763) (lf 120410416455883) (lf 68727597867061) (lf 1876131)) (node (lf 811043) (lf 14698586323) (lf 3424537) (lf 1966275))) (node (node (lf 15944059559947) (lf 63225878437907) (lf 6376087631) (lf 3359091)) (node (lf 46731190542357) (lf 1663171) (lf 68726792478797) (lf 95667980976156)) (node (lf 120409073901723) (lf 7315628109) (lf 70926621024345) (lf 113261375242286)) (node (lf 56628540153895) (lf 16443482325) (lf 3211559) (lf 138552290541646)))) (node (node (node (node (lf 1597587) (lf 15704342629) (lf 1597587) (lf 1597587)) (lf 102815948431499) (lf 12765570287405265141786) (lf 3178813)) (node (lf 25840603750407) (lf 1482931) (lf 8634112179769926238370) (lf 3473791)) (node (lf 12282175639) (lf 15503794375) (lf 1695919) (lf 102265185058846)) (node (lf 18144022454287) (lf 13893198023) (lf 1056863) (lf 128655075131446))) (node (node (node (lf 13355901063) (lf 133056611369066) (lf 13355901063) (lf 13355901063)) (lf 15906218155) (lf 68725987057741) (lf 3244369)) (node (lf 1187857) (lf 1482905) (lf 15638257891) (lf 15369109520)) (node (lf 84122707067016) (lf 13490512009) (lf 133605898215603) (lf 12214255651)) (node (lf 18144022437905) (lf 132506252353741) (lf 3547567) (lf 138550948364346))) (node (node (lf 80396297311661228071944203) (lf 1417361) (lf 139103322218653) (lf 3309923)) (node (lf 10403094675) (lf 102816283967642) (lf 1925227) (lf 119856968712216)) (node (lf 87421711769739) (lf 129207314800843) (lf 136905641320661) (lf 1966115)) (node (lf 1859747) (lf 16309182611) (lf 3391773) (lf 16644595832))) (node (node (lf 86321394720907) (lf 102816619602099) (lf 53332555800657) (lf 3277173)) (node (lf 954862087250813074) (lf 1646787) (lf 139104396091627) (lf 13087506460)) (node (lf 8043492070650799079562) (lf 13758980237) (lf 13872528070710125199448) (lf 15369355310)) (node (lf 56628540137479) (lf 14094483606) (lf 3457327) (lf 126458467762266)))) (node (node (node (node (lf 2617319431) (lf 16241279077) (lf 2617319431) (lf 2617319431)) (lf 129205167055019) (lf 120960977617098) (lf 3178821)) (node (lf 87420906365067) (lf 30239992635415) (lf 860261) (lf 85771570872336)) (node (lf 100615985488007) (lf 15503777927) (lf 1974481) (lf 119857371365406)) (node (lf 10551960966121102950414) (lf 936862535504150670) (lf 8658034785) (lf 138550679928886))) (node (node (node (lf 13745036271623) (lf 16644964472) (lf 13745036271623) (lf 13745036271623)) (lf 1433647) (lf 123709890977997) (lf 3359067)) (node (lf 114908697059465) (lf 1531963) (lf 15503777959) (lf 133050571571216)) (node (lf 32437673631771) (lf 1663051) (lf 1099011914909499570) (lf 1597475)) (node (lf 53328528777241) (lf 132506252353681) (lf 3326221) (lf 15033172035))) (node (node (lf 13624254603) (lf 131953073684624) (lf 8265136760400524181660) (lf 3211625)) (node (lf 14161207443) (lf 68723570860077) (lf 1630362445917274154) (lf 126454038577176)) (node (lf 120407060603027) (lf 8634004080183119200394) (lf 139104933028053) (lf 16643981347)) (node (lf 1482915) (lf 7852433491) (lf 3473695) (lf 123159127523406))) (node (node (lf 918828891648401546) (lf 102816619585683) (lf 106390194929471084095537184) (lf 3424633)) (node (lf 30238247673875) (lf 1745097) (lf 139104396091565) (lf 10469810204)) (node (lf 8043618172539877081226) (lf 15906611405) (lf 68727329366109) (lf 133052584837166)) (node (lf 1035927981531652258) (lf 14094483606) (lf 3277107) (lf 136354072559706))))) (node (node (node (node (node (lf 1204359) (lf 128657893703776) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 53332287234073) (lf 3506487)) (node (lf 43431850270727) (lf 8929061901273753084066) (lf 15101296848) (lf 3375485)) (node (lf 30238650327047) (lf 1026937276964864194) (lf 1974479) (lf 133051376877596)) (node (lf 121506572230805) (lf 12322848423588720623686) (lf 14020102025498287898684) (lf 13087719478))) (node (node (node (lf 9597689991) (lf 16913309820) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 1810525) (lf 3342661)) (node (lf 113810124972175) (lf 12282388647) (lf 1941733) (lf 102264245534736)) (node (lf 1253401) (lf 7047028807) (lf 1666395641519816786) (lf 128653464518686)) (node (lf 10671571094) (lf 12396576851988690042896) (lf 3260675) (lf 12483076154))) (node (node (lf 109960827576454) (lf 1360112928808026126) (lf 139103053766861) (lf 3539291)) (node (lf 1812111379) (lf 1414163272302936090) (lf 13282196222757233557544) (lf 10200834072)) (node (lf 50029859659795) (lf 58829174300683) (lf 66528306159669) (lf 14631067738)) (node (lf 319523) (lf 63228026183699) (lf 3277077) (lf 15436636262))) (node (node (lf 13624369291) (lf 32439284424723) (lf 6510338139) (lf 3244397)) (node (lf 1220629) (lf 680003) (lf 15772442795) (lf 138548666662936)) (node (lf 120407194820755) (lf 7315497035) (lf 9298276040562678857908) (lf 102266258800686)) (node (lf 1368103) (lf 14832804051) (lf 3195173) (lf 16107814990)))) (node (node (node (node (lf 1335435) (lf 138553498501216) (lf 1335435) (lf 1335435)) (lf 58827831861259) (lf 12765570287955625001034) (lf 3473723)) (node (lf 25840603750411) (lf 4094074931) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 87421443301511) (lf 12027628456416746422278) (lf 1925295) (lf 10940039198)) (node (lf 120956816408716) (lf 14027448523) (lf 16980541660) (lf 12214640694))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 53332555816989) (lf 3359055)) (node (lf 113810124955783) (lf 1499317) (lf 1612345848116297766) (lf 119856431841296)) (node (lf 10330573015638421454856) (lf 7047028745) (lf 134706483716307) (lf 138549069316126)) (node (lf 18144022470681) (lf 114912858284177) (lf 3449251) (lf 16107651130))) (node (node (lf 2885804043) (lf 1433773) (lf 123709890928797) (lf 3490145)) (node (lf 3422773267) (lf 12550815914) (lf 1117024664621465828) (lf 102264782405656)) (node (lf 50031738707987) (lf 113813212455051) (lf 112434676543674628493180980) (lf 15436374118)) (node (lf 1368227) (lf 16309199059) (lf 3490073) (lf 16241279043))) (node (node (lf 24740957921293) (lf 92484965266054652776169490) (lf 6376087583) (lf 3391859)) (node (lf 10182981059645553156114) (lf 1728707) (lf 68726792478765) (lf 100066027552796)) (node (lf 120409073868947) (lf 14027432139) (lf 1693423836756607080) (lf 119858445107246)) (node (lf 30239724199943) (lf 14832803989) (lf 3309867) (lf 123159932829786)))) (node (node (node (node (lf 873787397950750854) (lf 15705350250) (lf 873787397950750854) (lf 873787397950750854)) (lf 129205167038635) (lf 121510733439179) (lf 3309885)) (node (lf 43432789794823) (lf 16443154611) (lf 8929260084949279064226) (lf 3506559)) (node (lf 100615985488019) (lf 13490512007) (lf 1080992568866095278) (lf 10603749406)) (node (lf 17044242358287) (lf 113813078204559) (lf 25636634718) (lf 16107618358))) (node (node (node (lf 13356032135) (lf 136355146301546) (lf 13356032135) (lf 13356032135)) (lf 1417357) (lf 68725987057693) (lf 3162451)) (node (lf 10035389081661512728588) (lf 2039989) (lf 128108608643271) (lf 126453501706256)) (node (lf 1269787) (lf 15638077641) (lf 134156727894226) (lf 12215148598)) (node (lf 53328528793625) (lf 123709085556881) (lf 3383707) (lf 13825065027))) (node (node (lf 9597722763) (lf 1974445) (lf 139103053717661) (lf 3342691)) (node (lf 12013707411) (lf 33539064504349) (lf 59930564976683) (lf 123155503644696)) (node (lf 102815008792731) (lf 120410416439435) (lf 136905641320629) (lf 1966243)) (node (lf 434217) (lf 133605361344659) (lf 3359007) (lf 16912449603))) (node (node (lf 95118293049483) (lf 133602945179827) (lf 53332555800609) (lf 3309941)) (node (lf 954862087519248530) (lf 1679555) (lf 139104127639757) (lf 113260167282716)) (node (lf 8043618172539944263826) (lf 14832771277) (lf 16712114409) (lf 126455514972206)) (node (lf 88859811084653856798556166) (lf 1720470) (lf 3506479) (lf 128657491050586)))) (node (node (node (node (lf 1543626759) (lf 16242221170) (lf 1543626759) (lf 1543626759)) (lf 129205167022219) (lf 990912328639266970) (lf 3195205)) (node (lf 113809185431691) (lf 170427993702438) (lf 893029) (lf 86871082516496)) (node (lf 10671546503) (lf 8486430125394151096454) (lf 16175177937) (lf 123155906297886)) (node (lf 10551960965571011592206) (lf 1712209) (lf 3162371) (lf 13087752250))) (node (node (node (lf 40133852274697) (lf 16913399932) (lf 40133852274697) (lf 40133852274697)) (lf 25841409253391) (lf 139103322218715) (lf 3391835)) (node (lf 14026940559) (lf 33539064487963) (lf 1044962122311188646) (lf 136349106503696)) (node (lf 50029859676187) (lf 50033081294923) (lf 133605831098546) (lf 1597603)) (node (lf 53328528777233) (lf 8855378520966094717072) (lf 3457297) (lf 15033983072))) (node (node (lf 10403045515) (lf 1466419) (lf 9298167940976811344028) (lf 3228009)) (node (lf 12013756563) (lf 68723570860061) (lf 1630361895557480490) (lf 128653061865496)) (node (lf 102814874558603) (lf 8634058123378647646346) (lf 139104933028021) (lf 16644333688)) (node (lf 1482925) (lf 6241853525) (lf 3490079) (lf 13825253454))) (node (node (lf 918828892453707914) (lf 133603213631667) (lf 106390194929471084095471648) (lf 3449251)) (node (lf 17044108140551) (lf 1876169) (lf 8855504637150434525356) (lf 15369207836)) (node (lf 1286173) (lf 14832738445) (lf 68727329366077) (lf 136351119769646)) (node (lf 1035923583015338118) (lf 66526963769429) (lf 3309875) (lf 138553095848026))))) (node (node (node (node (node (lf 1335431) (lf 16107962464) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 66526963769369) (lf 3522871)) (node (lf 25840603766799) (lf 8929043885775664726162) (lf 1843408) (lf 3391869)) (node (lf 10256632912558071889926) (lf 1630279) (lf 1974447) (lf 136349911810076)) (node (lf 86321998758028) (lf 12322848423588720623630) (lf 139104664527069) (lf 113261912113206))) (node (node (node (lf 10134560903) (lf 128658296356966) (lf 10134560903) (lf 10134560903)) (lf 4094009387) (lf 53332555817045) (lf 3211591)) (node (lf 96217938911371) (lf 12282388631) (lf 2007269) (lf 9664225296)) (node (lf 48930482233367) (lf 5973352521) (lf 1666395641519816754) (lf 16107421726)) (node (lf 10671571086) (lf 123709085573325) (lf 3293443) (lf 15369453626))) (node (node (lf 109961364447366) (lf 1433771) (lf 121510733389981) (lf 3244381)) (node (lf 3422724115) (lf 1414162721943142426) (lf 136905372803303) (lf 10939990040)) (node (lf 32437673615371) (lf 99739700883462732043010058) (lf 68727329415253) (lf 15033720928)) (node (lf 352291) (lf 12470404363979179180050) (lf 3211543) (lf 15705071722))) (node (node (lf 13624500363) (lf 63225878470707) (lf 6510338127) (lf 3285391)) (node (lf 15944596496403) (lf 811075) (lf 1062978719843958954) (lf 86871887822876)) (node (lf 102815008776331) (lf 6241787981) (lf 2039929) (lf 11677491246)) (node (lf 30239724216359) (lf 16443416787) (lf 3309861) (lf 133054732320846)))) (node (node (node (node (lf 1597579) (lf 15435874405) (lf 1597579) (lf 1597579)) (lf 90067113590792198824411146) (lf 12765570287955625000986) (lf 3506491)) (node (lf 43432789794827) (lf 7852171315) (lf 106994141352965631956762658) (lf 3408255)) (node (lf 10671562903) (lf 12027736542807803314182) (lf 1892559) (lf 95668115193886)) (node (lf 120956816359564) (lf 14027448519) (lf 16980476124) (lf 15369420854))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 1417387) (lf 68725718605853) (lf 3457359)) (node (lf 113811198828687) (lf 1499289) (lf 1612345848116068390) (lf 123154966773776)) (node (lf 10268893333) (lf 14027399367) (lf 134706483716275) (lf 11677319203)) (node (lf 18144022470673) (lf 132506252353743) (lf 3482023) (lf 133053390143546))) (node (node (lf 5033287691) (lf 1433745) (lf 139103322218701) (lf 3514795)) (node (lf 5570256915) (lf 12550815898) (lf 1080992019110461640) (lf 13087473688)) (node (lf 85231410240267290920763402) (lf 120410282221707) (lf 112434676557187076642734132) (lf 15704342563)) (node (lf 1400995) (lf 16309248211) (lf 3522841) (lf 16241942642))) (node (node (lf 9887797121271134789642) (lf 92487031301390908245950482) (lf 6375989279) (lf 3424627)) (node (lf 86321931657363) (lf 1859779) (lf 59930564993069) (lf 102265050841116)) (node (lf 120409073868939) (lf 14832738507) (lf 1693423836756607064) (lf 123156980039726)) (node (lf 56628540203047) (lf 14161600663) (lf 3408175) (lf 14630559834)))) (node (node (node (node (lf 1105927) (lf 1966181) (lf 1105927) (lf 1105927)) (lf 129204227498123) (lf 121510733439131) (lf 3350935)) (node (lf 43433863536647) (lf 1482901) (lf 8929278099347788546210) (lf 3539327)) (node (lf 10671546515) (lf 15503843527) (lf 1974509) (lf 13087522846)) (node (lf 10551960966121102983190) (lf 13893197967) (lf 8658067577) (lf 133053121708086))) (node (node (node (lf 7305658333200028598407) (lf 138554169589866) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1941677) (lf 105181121517887267174711324) (lf 3277139)) (node (lf 10035389081661512728584) (lf 2039961) (lf 15504007367) (lf 128652524994576)) (node (lf 17044376608787) (lf 14027399305) (lf 134156727894194) (lf 12482723875)) (node (lf 53328528793617) (lf 132506252353737) (lf 3227913) (lf 13826023502))) (node (node (lf 10403029131) (lf 16174653585) (lf 139103053652125) (lf 3424615)) (node (lf 10403111059) (lf 68723570860085) (lf 1630362445917470794) (lf 10201374744)) (node (lf 120407194837147) (lf 129207314768011) (lf 139104664576213) (lf 16241279011)) (node (lf 10773348927599370633250) (lf 8929206032956583854226) (lf 3408159) (lf 16913031292))) (node (node (lf 95118293082253) (lf 102816485367955) (lf 106390194929471084095537232) (lf 3252619)) (node (lf 1237015) (lf 1745091) (lf 139104127639725) (lf 119857237147676)) (node (lf 8043618172539944263818) (lf 15906513101) (lf 16712106216) (lf 128654538260526)) (node (lf 127005875298439) (lf 14094483606) (lf 3522863) (lf 16107913306)))) (node (node (node (node (lf 2617368583) (lf 16643981413) (lf 2617368583) (lf 2617368583)) (lf 6862972516324592599178) (lf 120960977617050) (lf 3227973)) (node (lf 87420906365063) (lf 170427993702422) (lf 958565) (lf 10939924496)) (node (lf 12282224791) (lf 1646665) (lf 1990771) (lf 10604027934)) (node (lf 87421577519247) (lf 53331750412365) (lf 3187075) (lf 113262180548666))) (node (node (node (lf 9740205152083120300038) (lf 136355683172466) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 166029410254886) (lf 123709890977949) (lf 3440987)) (node (lf 14026940557) (lf 32439015923739) (lf 1908841) (lf 138548129792016)) (node (lf 50029725442067) (lf 58829174317131) (lf 2007157) (lf 13825064995)) (node (lf 53328528744465) (lf 8855446076609772716176) (lf 3522833) (lf 1597541))) (node (node (lf 11476787339) (lf 32439284441139) (lf 9298167940976811278492) (lf 3391851)) (node (lf 14161240211) (lf 11658900734476825231388) (lf 15906726115) (lf 16107372568)) (node (lf 120407060603019) (lf 1679437) (lf 9298276040563618513076) (lf 16912449571)) (node (lf 1876141) (lf 7852499029) (lf 3522847) (lf 15369617486))) (node (node (lf 1171471) (lf 133602945163411) (lf 106390194929471083827036192) (lf 3506553)) (node (lf 30238650343447) (lf 1745101) (lf 9298240007367613317292) (lf 126454307012636)) (node (lf 51129237069845) (lf 1695823) (lf 68727329235005) (lf 138550143057966)) (node (lf 7046766631) (lf 53332287332377) (lf 3408183) (lf 15033213024))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x902422c3cf07e1 0x1a342ea4847810e 0x212633e85f08bab 0x101c36d484b8cae) (w 0x201c20386de909b 0x2134401484f9076 0x19f433d484d905a 0x1fcc0a587a88cf7)) (q (w 0x214e2ea864a90a3 0x1a2c2ca48558336 0x1a3434548578b6a 0x21662ca864b0d17) (w 0x1a34304485b88fe 0x188c32485e68c13 0x196242ec2f103ae 0x217e25886598b5e))) (q (q (w 0x106a345c68b0cf1 0xeb41824861879e 0x37429e43a98752 0x177e2d985de90c7) (w 0xb42432c1ef047d 0x219e12081350406 0x21a63fb842d0e05 0x16c4435c6950b29)) (q (w 0x19a42ed486d8bba 0x4441fc486f8be6 0x21ce0a5819890e3 0x21d623284690e35) (w 0x21d43f6846d0e39 0x21de105824090eb 0x5243cc70f0e26 0x17e243dc1d10502)))) (q (q (q (w 0xa642b245f98d02 0x21fe19783f890fb 0x662440c4bb07f1 0x3fc0cd488390de) (w 0xa4c1414885836a 0x170e33b85c2910f 0x14e2444c43d0905 0xacc0f1488b8aa2)) (q (w 0x223e1d78486911b 0x6a2448c10f0349 0x22443874893821e 0x225e0878132912b) (w 0x19322dac5b50d09 0x19a4317464d8c9e 0x121a44cc6930c5f 0x193c318489b876e))) (q (q (w 0x180244ec5f50c63 0x214c23e489f8b5a 0x18ee346863a9143 0x16c430748a38c96) (w 0x2296344860a8c1f 0x52307c60f0c85 0x1a123a2c7b90e8a 0x1f5c00a48a78c76)) (q (w 0x1ef400a48a98ec2 0x1ce400a47bd8e8e 0x5440a988ab8f3a 0x22be1d58304915b) (w 0x120c243844f0896 0x22be21d88ae9163 0x16b4348c6910b29 0x113c22583048b5b))))) (q (q (q (q (w 0x22d611b858e9167 0x22de222834b0841 0x22e63a280a90fb1 0x90c2d7c5af0be5) (w 0x1ef405487da9177 0x5dc0058174917b 0x5de1d3830482eb 0x22fe007801302e1)) (q (w 0xc14460c74b0029 0xbac176841a9187 0x12942538588918b 0x232644f85d8918f) (w 0x232e3c287350029 0x16542f986690d25 0x17da466c2430be7 0x111418245f78b66))) (q (q (w 0x23463448686919f 0x69a2d8c5b10bb9 0x23560b388d38152 0x5246bc24d03c5) (w 0x1e1439a878711aa 0x236e30d82f091b3 0x23760e781d10599 0x129446fc4a70b15)) (q (w 0x223646e888d11c3 0x1d86412876103c5 0x17a246ec2b3111a 0x10822d5c1d70b56) (w 0x29c0d345e986aa 0x239608481a491c7 0x74415548e782c6 0x58c3a248e9839a)))) (q (q (q (w 0xfea475c16b02ce 0x52476c2e905da 0x17fa477c16702c6 0x154429b48f1914a) (w 0x23d60b281a491e7 0x18f2316c68d0c59 0x15442bb468d8d12 0x23e631785da91ef)) (q (w 0x165c40548fb8712 0x166c39548fd8b32 0x166c3cc48ff8e3a 0x235c3b749018f16) (w 0x18023a3c7471002 0x235e12188499092 0x240e3b5846f0e1d 0x52482c3550835))) (q (q (w 0x52483c7310ed2 0x3d2474c8ed11d2 0x34e06983ed030a 0x1d063db87410029) (w 0x1fb2484c48b0e49 0x20b2485c6f9027a 0x14d2486c8030b36 0x66a487c4a1094e)) (q (w 0x7f2488c24310de 0x4ec37f41fd839a 0x1a52489c7a90e46 0x66a2eec5dd0c9e) (w 0x166c41d469590da 0x9cc1664915900e 0x203421787ec922f 0xddc27f49198df2)))))) (q (q (q (q (q (w 0xbfc1df491b894a 0x82c16243bf85f6 0x77415c491d85ba 0x19be33e866e923f) (w 0x5201bc319006d 0x7bc3f94921815a 0xf2c18249238f12 0x16d433549258672)) (q (w 0x45c00a45b58b06 0xa4c167466b823a 0x24a6424829c924f 0x24ae133820b048a) (w 0x24b63ed846b0fd9 0x178c497c6810b39 0x15ba498c1d70002 0x101c2b745438a86))) (q (q (w 0x24d62a0872a9267 0x91249bc6890cd9 0x24d439649398416 0x167c2ce8000926b) (w 0x167e2a085288b3b 0x1ef249dc8f10545 0x1a242f7493d82ca 0x118a305c60b127f)) (q (w 0x7340fd494187ca 0x1ec4105877c83f7 0x202423387e69287 0x1e2c2338786928b) (w 0x1fac233880c928f 0x119423387d89293 0x7bc150492d925a 0x253618383f29297)))) (q (q (q (w 0x9124a7c267058d 0x16cc308495183de 0x184607b81aa8b67 0x12524a9c1ef0961) (w 0x1a1224ac1d30942 0x2b40d446098c12 0x255e21a858092ab 0x97413382d30f45)) (q (w 0x256e08e87bc92b3 0x1c624aec16502d2 0x1c724afc46708d2 0x257e4af87db08de) (w 0x16324b0c53f0b11 0x1fc12049638a7e 0x1e2c234871092cb 0x25a602f81a692cf))) (q (q (w 0x1104467496b80c6 0x25b606d81a4919f 0x2582336c93f0cd9 0x1aba4b0c52509d2) (w 0x10944b1496f810e 0x1986334866092e3 0x197a4b9c20b09b5 0x17fe2ff89758d12)) (q (w 0x25de3de84670e81 0xb0228ec51d09f9 0x24fc32f49798b66 0x251c05489208cbf) (w 0x22e239ac7850e6a 0xdfc05688bd08ca 0x11943d148b9925a 0x24860b281630f42))))) (q (q (q (q (w 0x24fe40184650fe5 0x108a4bdc3eb0b1d 0x1f824bec2eb05da 0x24a24bfc80308ce) (w 0x1a0431a492983de 0x1faa340c61b0c6b 0x10e445749818a82 0x260e1d78480915f)) (q (w 0x2be05680af120d 0x108a4c2c31107f1 0x19f432b4987879e 0x262621d83048caf) (w 0x6aa4c5c03507f1 0x974155498d82ca 0x26461f28304931f 0x158e2bb82990ac5))) (q (q (w 0x6924c4c4391311 0xb4a4c9c3f501be 0x16d4294499584ba 0x164e2c9826705ba) (w 0x135a2dac8f1053d 0x14fc2bb48f192c2 0x133c2bb4961897e 0x266633084da932f)) (q (w 0x246a0bbc3ab02ed 0x7bc3e2491b846e 0x267617483f09337 0x524cfc1fd0555) (w 0x2672363c6cf0d8e 0xf941f846cf85da 0x120c1c781771343 0x1b3c00a874b090e)))) (q (q (q (w 0x45c3a2846b0e82 0x129c14185368e97 0xc141eb81e10942 0x120c1d583a707ca) (w 0xfc21d3c3ef0736 0xe9c4d1c487071e 0x2a40d3806511de 0x3c0068117023e)) (q (w 0x1f7c23587f0874f 0x253c13385b4934b 0x269e0ee825a8b6b 0x26c4d4c0470181) (w 0x4497861a9357 0xf401d861b85e2 0x4ac09680eb01ce 0x82c2da403b8372))) (q (q (w 0x1dac3f3879f007b 0x1e82075c7870fc6 0x1fd43b687f9007a 0x23bc075846b0f12) (w 0x14d404d81a7026a 0x140c25b83eb077a 0xc7418285090a22 0x120c1f8832f06ea)) (q (w 0x3408f80f7090e 0x1d2c1d389a5001e 0x14442868492807b 0x97c132893081d7) (w 0x247c14c81e291df 0x26b603a8186925f 0x3cc0f189af82a6 0x15dc2a8855508c2))))))) (q (q (q (q (q (q (w 0x3ac29b49b1801a 0x247c15c825b0526 0xcd41db89b1125e 0xdd41eb83050772) (w 0xf4243848307ca 0x3400783a7134a 0x47c08781170e96 0xfd41f28482807b)) (q (w 0x1d2e4768305074f 0x1d2c1da824b0161 0x1741c8887f134a 0xf40d481a5090e) (w 0x1d2e20b8482807b 0x150416985930e71 0x7443ac86e90eba 0x5446588a9039e))) (q (q (w 0x1ce61db83048b27 0x26c15c81e1134e 0x164e0d38593014e 0x247e2bb84a70ac5) (w 0x247c25183350609 0x10fc21e843b0b26 0x43c2438483084a 0xf443a581a5023e)) (q (w 0xbb41e083cf0796 0x26c0d34593807a 0x140c0b483bd0e97 0x45c197831d1186) (w 0xfd424383f11346 0x164c4ce843b0872 0xaaa01ec483007a 0xbc1fc459384fa)))) (q (q (q (w 0x474497c1a91187 0x120a01ec03d133b 0x253a4d2c48706ea 0x35c0d449b18c16) (w 0x9f416949b3834e 0x26de19a8486936b 0x2012249c4a10925 0x117a4dcc7e308ce)) (q (w 0xfd222ec45d05fe 0xfac29a445f879e 0x1d8c04386a29377 0x26fe429847a937b) (w 0x2706211836f083d 0x15ba4e1c6890bad 0x1504345c5950d16 0x271e42c847a938b))) (q (q (w 0x10344e4c68d0d1d 0x166421589cb8b2a 0xd0c30d49cd88ca 0x1941ad49cf867a) (w 0x66a4e8c41f0836 0x14aa4e9c29f1192 0x11a4eac4dd057e 0x65a023c0290666)) (q (w 0x270c31e49d78296 0x52c20889d70c7b 0xece1d987389387 0x1ce61a0813d0821) (w 0x65a4ecc85308fd 0x6bc36049db8276 0xc5c1fd49dd8d32 0x2786215841093bf))))) (q (q (q (q (w 0x228e20788a308f5 0x17762ca85dd0331 0x69a4f1c27d0a6d 0x16b430049e582ae) (w 0x21b40cb45ad853e 0x27664ec81968c03 0x11fa4dac21d1369 0x101c23d49e78742)) (q (w 0x27ae0da86c893d3 0x271a4f6c68f0b29 0x10ac4e349ef886a 0x1a1c344868e93e3) (w 0x1a3e2c086878b2a 0x6aa312c62505e1 0xe741c249f38152 0x27de2d9869693eb))) (q (q (w 0xfc24fcc595058e 0x1da428589fb863a 0x181e30c860693fb 0xce1f8803307e9) (w 0xb7416149fd93fa 0x27f628489fc93ff 0x27ea500c6070545 0x1a4c2ca49fb8066)) (q (w 0x188c32486748d27 0xbc22a6c2f10a9a 0x131c2bb461f8c3e 0x28161f385769407) (w 0x162a1a8c35109cd 0x15442c44a078aa2 0x27ae4f5870e8b13 0x1cc400a866b0216)))) (q (q (q (w 0xac43b1466b8ed2 0x28260a582c68e63 0x1042505c2b70d91 0x188c1784a0d8296) (w 0x14f414a85648c47 0x7fc2624a0f8a6a 0x1b220ffc4ab0962 0x131620383f50216)) (q (w 0x1a82340c68105e1 0x284e0db8a1184b2 0x108a321c64f0c85 0x27dc2ca4a1582de) (w 0x216423e49f78586 0x16544e4840e942f 0x286618b83f09393 0x121a50dc3cd13f9))) (q (q (w 0x1da450d830506ea 0x1740d44a1b8ee6 0x286c2414a1d834a 0x287e04486949437) (w 0x66244cc8990b29 0xde40c74a218112 0x22447d819886f3 0x1256177849491f7)) (q (w 0xa22249c1d30925 0x7340fc428983a2 0x1586253856083f3 0xa1a24bc1d3092d) (w 0xbb41eb428783a2 0x87e0e7821e87af 0x88a110c1cf0441 0xbac1ac4223839e)))))) (q (q (q (q (q (w 0xc76174831c86b3 0xa122afc4a70abd 0x744141428583a2 0x21f6253887c8507) (w 0xd722b2c4a70ac9 0x129427e435d85d6 0xd6e175835a89fb 0x133a266c4a30999)) (q (w 0x128c26844cf8946 0x13fe25284fe89a3 0x21d2443c1d1110d 0x2a405748759172) (w 0x3ae0e980ea815f 0xc3a24dc49b0985 0xb8c1a4430f85c2 0xd1e17183468693))) (q (q (w 0x9c2261c49f0a9d 0x72413742718392 0x9b60e4826c84df 0xf1a278c49d09e1) (w 0xb941e443c785ca 0x83e0e3820e8793 0xc320fac1c503e9 0x72c247430d85c2)) (q (w 0x12360e5848c891f 0x2212248c1cb0921 0x166c499454f88d2 0x1476252851c910b) (w 0x275a39ac73512cd 0x11944f048b988da 0x259e22684829267 0x27c24e7c2e3139d)))) (q (q (q (w 0x11a44ec49d788ca 0x228e23288a293b3 0x247dc46f11f5 0x16a400045a78b4e) (w 0x16862d080008b53 0x22d1c5a30001 0x16e402940018b4a 0x16962f181d680a7)) (q (w 0x75a2dcc5e503ad 0x187417841d78bce 0xbc631082f08bc7 0x174a2cac6970b29) (w 0x19f42e545d38d12 0x16f633485bc8b97 0x14a2e6c64f0b99 0x18642df40538c9e))) (q (q (w 0x173e30c85ce8b7f 0x16e22d0c6830b41 0x1a0c2f145b98d06 0x16de33b85b68bc7) (w 0x168a2f2c6770cb9 0x19dc30f45a38cee 0x633380008bcf 0x169a178c66705e1)) (q (w 0x192431145a78c92 0x16ee30b85ba8c33 0x522d4c6170b51 0x76c00a41cd839a) (w 0x74e0e9801483b7 0x520e1c1c30029 0x74400a41cf839e 0x7660ec801483a3))))) (q (q (q (q (w 0x5230bc7490029 0x1d3400a461d8e1a 0x18863ac80148c3f 0x52311c7550029) (w 0x1d7400a46498dd2 0x19763a880148c9f 0x78a00ac69f0029 0x340f14007800e)) (q (w 0x4600881e2801b 0x123a0f1c73d03c5 0xb9c246448f85ce 0x12461738490891b) (w 0x1232247c499091d 0x1264248448d8932 0x199e3e088c08923 0x125a334c2ef0925))) (q (q (w 0x128407544978942 0x74e17781d281d7 0x185a0e1c73b0385 0x1f040f146178f7e) (w 0xdde1bb851c83c7 0x187a28ec7170c39 0x1f3c310461d8f8a 0x18863e586228c3f)) (q (w 0x193a311c6f30c91 0x1f1c32e46498fa6 0x5635480148c9f 0x275a32ec46d1385) (w 0xc6c0e846778b32 0x5044ff467d81c2 0x1a2615388868d07 0x14d234bc0d907e9)))) (q (q (q (w 0x1a7e50d87690926 0x1a7c374c3eb0905 0xf343b48773060a 0x1a7e3b48773060a) (w 0x1c36006800703a1 0x27b234fc9a50d3d 0xd044e5473b8d1a 0x1d2603182228e7b)) (q (w 0x27ea3a6c0df059d 0x3dc1fa47518a0a 0x1d662d385fc8eab 0x10ec20d836d0909) (w 0xf944dd475d879e 0x14dc1f3853c8f7f 0xe2c47c81988f83 0x26ee09a81a69183))) (q (q (w 0x1efc4e1c4b707e1 0xc1434f848307ca 0x104a34fc7690ee6 0xe7424349cb8c7a) (w 0x27862a98a0293af 0x1de234fc9a50d3d 0x17c11149f18a06 0x286e2d486389407)) (q (w 0x340088007120d 0x28961e085389447 0x2c4513c00502f1 0x28a60d481a5143a) (w 0xfea515c73b0821 0xc2c1c44a2d8636 0xc1c1c24a2f810a 0x229e453840e9463)))))))) (q (q (q (q (q (q (q (w 0xc143bc83e50ea1 0x1d464f887690ee6 0x28ce3b982b51445 0xe2a453c8a70b05) (w 0x148c2074a358c5e 0x163251bc5830d06 0x1d442414a3987ce 0x28ee07b86008ea3)) (q (w 0xfc251ec1970e1d 0x196c24d4a319462 0x140c3ba449b8b72 0x28fe04f81a88b73) (w 0xfd401980d7120d 0x290e300870e9483 0x106c20f80651481 0x241a523c3cb148b))) (q (q (w 0x1082524c16902ca 0xf041fa4a4b826a 0x10bc0a08a36949b 0x4f4217840e946f) (w 0x29464d28750949f 0x18fa529c25d059d 0x17c168463f8cde 0x1dec4e2877c94ab)) (q (w 0x2966212858c94af 0xfc252dc627061d 0x297e1838a5d8782 0x298626b822909e1) (w 0x1dcc5114a6389ba 0x29962ab858c9447 0x1dda533c6810791 0xd042064a698a02)))) (q (q (q (w 0x27ec3bb83c114d7 0x29b64f685010d1a 0xc3a537c4250b1d 0x122c2dc40218042) (w 0x1ddc1a084e909ae 0x1484345430f89e6 0xf0c2f3866514c6 0x27b44ba83410e7a)) (q (w 0x16e608783f48a43 0x298e22a84570609 0x11f42dc81930e1d 0x19341e08411070e) (w 0x21ac39e868d0c62 0x288a0c9c34113da 0x189c010425784ae 0x11cc2f18387070a))) (q (q (w 0xe7c29040218806 0xf5a290c4770742 0x29c61fc83f101b6 0x14043bc4a738626) (w 0x16a253bc77714eb 0xc1c0a4838b012a 0x1d9c2dc83f10e1e 0xd0420886310e5e)) (q (w 0xf141e0886b0c86 0x64c1cf86250e7a 0xff420386c914ee 0x1df43b387710806) (w 0x1ddc4e2852094ef 0x21ac3268a770a02 0x1de43be87670ee2 0x163c187877e8a43))))) (q (q (q (q (w 0x10944f689750efe 0xc3e3bc85210856 0x1c3c0a286370791 0xe7c2dc841105e2) (w 0x27b40c983c10d1a 0x1d9c3b883410e7a 0xff420386c914d2 0x1df418787790806)) (q (w 0xc3e08783f88327 0x28421e4c31b10e1 0x21ac32684770746 0x290a0c9c7790326) (w 0xf0420580cb0b72 0x1c3c08781a28817 0x102c2098135028a 0xc2c03f804d0b52))) (q (q (w 0x136c0108385070e 0x21ac34689750c62 0x13cc3bb834113da 0x1dfc39784e90ef2) (w 0x189423984750856 0x10a43b387710806 0x163c20386c9084e 0x1df4215877f084a)) (q (w 0xf3429a41a38326 0x258c345440b8aae 0x10ac290c4250efe 0x64e0d181930efa) (w 0x27420d1c5590a6d 0x6f45084a438a02 0x179c323843694d3 0x149406883c6886f)))) (q (q (q (w 0xd5c52046478a4e 0x241a53bc41b083e 0x106c21083d102be 0xc6c08883fa94f3) (w 0xe14027834894f7 0xdcc0604a7d8712 0x29161e78a4494ff 0x1db452b8a81884a)) (q (w 0x14843be4a578326 0x28443bc452194ae 0x4444f54a578746 0x28b2335c66b023a) (w 0xf2453c49eb8242 0x1dc43ba80210676 0x101c36483fd0ece 0xf444834021884a))) (q (q (w 0xf261ab8a7710e2 0xfe41e4811114f1 0x122c3bb8a7d060e 0x179c31484730042) (w 0x100c1fe87670ee2 0x1db421284070d92 0x191c21a86eb0866 0x1a44435866f0c62)) (q (w 0x10cc2a088db0c6a 0xff420187670ee2 0x3dc0878a3c8043 0x179e4f887748793) (w 0x12ac314c30707f1 0x149409a85690792 0x274419d83c10842 0x163c27484f909ae)))))) (q (q (q (q (q (w 0x1ddc245877d0ed2 0xdac1b184d68793 0x177c1e4876c86d7 0x1a4433786570b2a) (w 0x29d43bc89ed12ea 0xdfc010877f0bce 0x1b2423a8193084a 0x1dec3be8521080e)) (q (w 0x64c3b68425148a 0xf262f286648043 0x13e64c3815f08c5 0x14d428185010925) (w 0x14fc2a0877b079e 0x1df2290c7690d16 0x13ec2c545e58d16 0x112453486ea8bcf))) (q (q (w 0x17962f2853f0b1a 0x1dfa332c31307e1 0x1de44e385210bca 0x64c3b680210efa) (w 0x13ac34086468a43 0x160428087770916 0x1a444f6866f11a2 0x1dec2a085030eea)) (q (w 0xff420187670ee2 0xbe417d84f88bcb 0x13e61e789fd06ae 0x140c24987bf141d) (w 0x1314019890709f2 0x15e42f283cf148a 0x8423887730ed2 0x1df429081930eda)))) (q (q (q (w 0x191c0688a1a8043 0x15a40f985250a4e 0x1d8c25584b10092 0xcc0898307120e) (w 0x1d9c26283f507e2 0x101c36483fd0e5e 0xcfc27784d6898b 0x16a42ce86250b4a)) (q (w 0x241c13481eb0092 0xfe408981110ec6 0x12ac25683070616 0x149429585690a8a) (w 0x1dc426283c107a2 0xff4201872f0ece 0x122c20386c90eda 0x19bc4ba85030eea))) (q (q (w 0x1ddc34889ed0cae 0x1df4290877b0a02 0x22450840498326 0x1c3c37581b10d2a) (w 0xfd42dc844901ee 0x1dfc02483cf148a 0x1b240c9876d0042 0x863be8521080e)) (q (w 0x1de2024c5ad0ec5 0xd5c21040218042 0xcfe18d83f88327 0x65a262c31507f1) (w 0x57416844ef9142 0x241a10ec21d0a43 0x12122f2c1110216 0x3843a646818766))))) (q (q (q (q (w 0xb3c11787488e9b 0x284610a82d09143 0x286e17d832f14e1 0x29ca516c89b14a1) (w 0x286c2434a3d85f6 0x29ce07b8a4c94d3 0x1de40108a2d0edd 0x28b629f868a8043)) (q (w 0x111e22384430609 0xcfa505c1bb1415 0x4741fc4a77823a 0x26c0df86a094fb) (w 0x22540d3866b0d92 0x69244ac70f034a 0x15ec26b4a8382ae 0x10841e0833b0a4a))) (q (q (w 0x10d43758157083e 0x295e52b847c8af7 0x19bc4ba864d0af6 0x122c34889ed10d6) (w 0x1c3c3b689f10eea 0x241a2bdc77f0eee 0x69c015809b022e 0xe8c3508a85834a)) (q (w 0x2c402a818c950f 0x6940d38a850056 0x2a16387815706fe 0x29d43b7857b0ef5) (w 0x2a1450586ea8af7 0x55c44a4a858042 0x15ea44aca0b0dd6 0x15ee3b7876d150a)))) (q (q (q (w 0x10841e0833b11e1 0xa4c14448f1883e 0x46c0fb8a858556 0x262e4c582aa9513) (w 0x97413387630236 0x2a2c4b185269517 0x23c40b58a490eca 0x1a444f6866f12ea)) (q (w 0x1dec4f887750916 0x1c3c2bd876d0eee 0x2a2c4ff457b94ea 0x29240ab87650dd6) (w 0x11f4543813502d6 0x19344f688a50efe 0x225438749ff90d6 0x1094387802113fe))) (q (q (w 0x19342128a56912b 0x1bac50589ff90d6 0x842bd88950892 0x15ee3b6876f0ef6) (w 0x158a44ac121067d 0x132c2b14a0b87d6 0x13242b14a4985f6 0xcec20a8a3094af)) (q (w 0x163c27a83049463 0x1bac0d889fe89eb 0x4a40cd49ff8892 0x56c20f40b7816e) (w 0x29e41a7890707a2 0xbfc1f38a428253 0x1dcc3b485630aee 0x334047859c9487))))))) (q (q (q (q (q (q (w 0x1baa53cc6950c02 0x19ac0d880030252 0xd7c2a388db14f2 0xc1407b85250a56) (w 0xfc452383f90782 0x12ac183830b0612 0x1da45248a43097e 0x1cbc3b387710ee6)) (q (w 0x122c3bf802106fe 0x1dd4348866f0cae 0x1ddc3bd876f13e2 0x29d42bd876d0ef2) (w 0x14944b084aa8253 0xfd41fc83c1060e 0x23c409a860101ee 0x1a4433786570042))) (q (q (w 0x284c24589ed12ea 0x7e2478c5030eea 0xfe425e80310552 0x4a447887788553) (w 0x1db42bd8a750eee 0x29e2094c76f0ef6 0xc1c18583f901ee 0xd7c1d084ab11b6)) (q (w 0xc1423e8547097e 0x6c4292852b0ac6 0x27ec37583c107ca 0x195c3378a49088e) (w 0x1de442b86910c96 0x1da44f887750916 0x1cbc3b387710ee6 0x1ddc3bd802106fe)))) (q (q (q (w 0x4a44ff877f084a 0x15ec3b7876d14ea 0xd7e27b858e8253 0xb3416880dd050d) (w 0x15ee28484948a8f 0x23c617d83350ac5 0x121a4b0c4830251 0x10ec3a8877311e2)) (q (w 0x84094876d12c2 0x4a6094876d1112 0x2586348866f0a49 0x1d424ffc3c10b71) (w 0x186a509c2fb05fe 0xc2c184805109d6 0x122c25584dd09ae 0x24cc3bc84c70eea))) (q (q (w 0xf14321865712ea 0x21ac34889ed0786 0x1cbc3b387710e7a 0x1ddc1a0877b0042) (w 0x290e25f81290856 0xbec3bc850313f5 0x1da439e83c10ac6 0x1ddc010837f0ee6)) (q (w 0x1dfc52181290856 0x1de2521ca750ede 0x29ba263c021098e 0x1cf2523c4d709d2) (w 0x12ac1838a4714ba 0x25d426387750916 0x1dec34889ed0cae 0x4a453a87770682))))) (q (q (q (q (w 0x291a263c4bf1486 0x25d44f887750916 0x1ddc1a0877b13da 0x290e521812914ea) (w 0x97415f82d30ec9 0x80c2bb853f0a4e 0x25d420884dd026a 0x1a444f686430cde)) (q (w 0x27c43ba848b10d6 0x1dec01084c71486 0x4a453a87770682 0x1dcc52b8a50898f) (w 0x290e2638a130042 0x247a523c30714e1 0x195c52384ab097e 0x290c3ba848b0d22))) (q (q (w 0x29d43bb877b0812 0x131c50980210252 0x294645984829487 0x131c3b987690992) (w 0x120252bc0211486 0xaa4459830713ea 0x1dcc4358631147a 0xd043b484970812)) (q (w 0x290c0948a750eee 0x13c24fac4c714ae 0xda411481ff0792 0x12ac26b84dd0652) (w 0x18c432b8975070a 0x291c435869113da 0x15e44fa87750916 0xd042638a131486)))) (q (q (q (w 0x159c3b88a750eee 0x1dec09484090042 0xf2609a81a48253 0x131e4fe833107e1) (w 0x65a278c3d50a79 0xf044fd49f581fe 0x12615380489427 0x1da43bc84cb14d9)) (q (w 0x1dbc215802106fe 0x299a4f8c77f13e2 0x11dc1c283d90646 0xe8c12b86a09487) (w 0x13ac49980cf1486 0x14043bb83410e7a 0x14fc2aa85810ef2 0x18c432189f10aee))) (q (q (w 0x215c435864b0d0a 0x4a428f87670ee2 0x1dbc3bf842b0042 0x7cc53c88da84af) (w 0xa841cf870f07fe 0x11f408b86c9053e 0xc7c3ba876308f6 0xac433589070bca)) (q (w 0x1dc427c89fd0a12 0x1a4444f872f0ece 0xfd407b8033148a 0x192c12b876d079e) (w 0x84094876f10ae 0x14f412e804889d7 0x13ac3bc85030926 0x1da41e783f501ee)))))) (q (q (q (q (q (w 0x2a0409482570eda 0x12609482570eda 0x15443bc85e71465 0x12601081290092) (w 0x4a402489b70d3d 0xaf42d6873084af 0x103c09a82cf0eca 0xfc407b83c10a62)) (q (w 0x190c3b6802107f2 0x215c342858310d6 0x121a15ec1290a7e 0x15dc15e8493865e) (w 0x124094869f04ae 0x103a15ec77f0042 0xb743b244eb832a 0x10fc520816f0dd6))) (q (q (w 0xf3c5228a310846 0x21ac34286310b06 0x14fc3bf82bd10ae 0x4a402482570aee) (w 0x95e02489d70042 0x95c15ec4250905 0xac401042578092 0x1d9427282d289f3)) (q (w 0x103c29b81350282 0x21ac2d6864304ba 0xf0407b84f90ec6 0x1bac19884c707f2) (w 0x120421e876d08a6 0x1a7c2a88577066a 0x95c02480210252 0x1324265837f0a2a)))) (q (q (q (w 0x1a7c12b85510aee 0x109401081290092 0x15442bb83350902 0x4a4024869f04ae) (w 0xb7451b40218042 0x4a605281a68093 0x95e08b81510349 0x843b585050ef1)) (q (w 0xbec2ad89968043 0x14ac14784c2898f 0x13dc2c544cb8a4a 0x160619a857689f3) (w 0x29c22f2c4470841 0x160a335c2fb0622 0xbec22d469f8a82 0x13040f584ac8d43))) (q (q (w 0xf4c08c83f48983 0xf342a985348e5f 0x1d8e1e983f48e63 0x6723b2c065034d) (w 0x52c20887718c7a 0x1dde1b789908eeb 0x1372136c5fb04d9 0x35c4ef45fb841a)) (q (w 0x18d4323499181be 0x191e17f84fc8c6b 0x26de18883d307e1 0x4ca4efc87b059d) (w 0x4540d249f18216 0x28c60bb848693fb 0xfc2307c60f0589 0x10f42424a378622))))) (q (q (q (q (w 0x1de412a8a329483 0x28ce3b7859b0efa 0x15da521c3e513f5 0x3fc4e946e98dd2) (w 0x29162ac858c93a7 0x28ca523c5590b15 0x1ba252bc021090e 0x1de43be83b30a32)) (q (w 0x843b987690b2e 0x1df62d982c48dd3 0x120a52eca1b1165 0x1dfc3bc83b30896) (w 0x1da45198a570dd2 0x162a010c0210ee6 0xa642c546e9846e 0x1dfe05281a88ed3))) (q (q (w 0x732519c141081d 0x108a018c03101b6 0xe561e883fb072a 0x16a252bc11d0351) (w 0xc12536c143028e 0x232a537c451089a 0x29d63c78011001a 0xb4253cc44b0b1d)) (q (w 0x9240fc4a8182c2 0x1c53a4249805a 0x108406f841a94eb 0x2a2e0aa81a6950f) (w 0xb3a53ac78f14e9 0x11c0604a8d8502 0x232c43d84f0808f 0x155429b44f18f0a)))) (q (q (q (w 0x3741664a8f84f2 0x50448e4a9185a2 0x2a561598a749527 0x2a5e09e846d0331) (w 0x1b9a54cc5050e4d 0xc641fc4a9b837a 0xc64050839a953b 0x2a7e54c895e8143)) (q (w 0x15da550c8cf083d 0x99c2934a0b9416 0x133e26785629547 0xfe22b1c295050d) (w 0x742018c3f10062 0x201a552c0d90056 0x257c54f84690a0a 0x2a7e2fb824092bf))) (q (q (w 0x23d2553c8770f45 0x45c4c648f5822e 0x24840b3895a931b 0x1e8c4af81a9034e) (w 0x2aa606c81d09243 0xa0a555c169034d 0x2ab629e8535052a 0x69a431c3d310c5)) (q (w 0x5a44bb4aaf82a6 0x26340d481a7023a 0x25da558c92d12be 0x2ac405380ab11ea) (w 0x14f2559c92d12be 0xa5429e4ab5879e 0x14f255bc3cf0a6a 0x2ae61e78ab70506))))))))) (q (q (q (q (q (q (q (q (w 0x25da559c5131565 0x24b44af816902ca 0x47408b87449577 0x2afe287892c957b) (w 0x21d405680dd133d 0x257c08f81a9034a 0x2b0655f892d1566 0x2b0e06f839907f5)) (q (w 0x2a443a8abd034a 0x8fa562c92d12be 0x142c3fa8ac78416 0x7bc15086030b5e) (w 0x1e840d480f70eda 0x182e30582c49593 0x69c08e88eb1591 0x2b043c48ac50352))) (q (q (w 0x2acc4af8abf127e 0x2b1c4024ac5925a 0xa8430185af0a16 0x47408b88bd1242) (w 0x7bc4af892d06fe 0x2acc56284650ede 0x69456188749243 0x24b449088758352)) (q (w 0x3dc43a492192be 0x1e2c4af892d1242 0x119455f893f1582 0x5a449e4875958a) (w 0x24b624484dc9243 0x201a49ec2ab128d 0x227c14f493f8a02 0x82c1208abf8be2)))) (q (q (q (w 0x3dc559876f1372 0xb443d1894512b2 0x25dc030805f130e 0x47c4a3811d022e) (w 0x257c558807f034a 0x24f249fc93f10ea 0x2294163894f04ba 0x1dbc10582410bde)) (q (w 0x1e8c09a807f1566 0xf3c4a2802d02d6 0x67c55d802f07f6 0x21d44af8ab1127e) (w 0x25664d88240927b 0x252445a850104b5 0x90a4a4cab305ba 0x14244bf89b183de))) (q (q (w 0x18342d78ab30ede 0x251c13389490586 0x251449e8805150a 0xbc1fd8417079e) (w 0x1e8c37c809f005a 0x55c0b28abb033e 0x1fc49f813502d6 0x24f64af88751562)) (q (w 0x24ee133893b129d 0x6a443a895d034d 0x45c0d2493f92be 0x1ef443a8921128f) (w 0x24f449f80ad0152 0x24ac455492192be 0x193c30e82cf03de 0x142c28781d10c3e))))) (q (q (q (q (w 0xac03f80a9015e 0x2124151492b834a 0x1f92424c1ef12a2 0x21244bf893d8a06) (w 0x119c559876b0416 0x235c15148499242 0x26e4284897f03de 0xb443cf82671092)) (q (w 0x1dac3a0894500be 0x261c08f87351256 0x119c559842301b6 0x21d44be807f1242) (w 0x257c0d2802b01ee 0x18408b89769093 0x6940158849072e 0x22ec306484992be))) (q (q (w 0x25244bf82c303de 0x119c559876b0a12 0x82c4ac460d9242 0x1cd4133860d1372) (w 0x105c1e78a85128a 0x27c016802f07f6 0x1dac55d879f0dea 0x1fc49084671566)) (q (w 0x5940ab816b026a 0x257c424819f10ea 0x82c4ac861e8c1b 0x23a43278ab90e6a) (w 0x2b428588ab03a6 0x5940cf860d015e 0x212409a816b02d2 0x183603f887512be)))) (q (q (q (w 0x1b1a39ac2671155 0x18340d4476b822e 0x24ec30f484992be 0x7bc4558ab90416) (w 0x193c30e813502d6 0x74c285850f034e 0x3dc55589071196 0xc1245dc11d023e)) (q (w 0x22ec55848d78626 0x21d4559895f1092 0x257c306898d0c1a 0x7f4542460d90ea) (w 0x7c40f489309093 0x162c1bd845a90eb 0x24dc29448bb8b1a 0x24862fb823e920f))) (q (q (w 0x24c2495c2670539 0xfe249dc2e70932 0x22c12143318662 0x21240168a84927f) (w 0x25160f788029093 0xbec2208a391541 0x97c16b82c09293 0x121c226817684bf)) (q (w 0x1ac0368930929f 0x1b6245852680d7 0x254604580990d39 0x254438c80870d55) (w 0x240e481802092b3 0x9124aec0ff0d29 0x26434a45f38be6 0x23360f788cc92bf)))))) (q (q (q (q (q (w 0x14d24a2c9450f15 0x5540d24977879e 0x1c6409d86f492ff 0x4ec38149b98f3e) (w 0x11ea51cc7ad0e4e 0x25e42ca4aa1886a 0x83c2d385ec92f3 0x34003861e841f)) (q (w 0x93400345ed903a 0x2ace126870c9563 0x1e9c00680071155 0x2b060b582d29577) (w 0xb3255dc0111575 0xf941eb4ac383a2 0x3428e4417882e 0x1c840088721000e))) (q (q (w 0x162c1f58560958b 0x14dc3e0887c9593 0x2b361e883f29597 0x2b3e05380ab03b5) (w 0x2b4615580dd13f9 0x2b2627b8ac906bd 0xb324bdc97b0ac1 0x25ec2af4ad38526)) (q (w 0x25ee1d187e48abf 0x2b56215842d0e11 0x1e8c0b381630f79 0x58c3d3801095af) (w 0x2b6e1e7817895b3 0x1b2256ec11f0351 0x14da375c6eb0376 0x101c3604adf81d6)))) (q (q (q (w 0x101c3694ae18e0e 0x37c1fa4ae38ff6 0x1e8c21686ee95cb 0x2ba608b899295cf) (w 0xe12575c62d070d 0xd041c343858682 0x11441bc848495db 0x2bbe12786a486f3)) (q (w 0xd6a4a3c163128d 0x19021adc4231382 0x28d62068307146a 0x1a578c11f11d1) (w 0x27c4744af3856a 0x23a257ac11f0136 0xb4257bc1671186 0xf5c1fa4af982d6))) (q (q (w 0x10d43fe4afb85fe 0x1f9a56acad50dee 0x150435d49819302 0x145c2c54afd8d7e) (w 0x59c52a81a695ff 0x140428186689603 0x2c164d284609607 0xa4c1654b078906)) (q (w 0x69c55282ce9613 0x2c2e2458790954b 0x1a8a552cb011549 0x2ac52b4b0d8116) (w 0x2c461238ad2961f 0x86c589c37b09f9 0xa64569858d0b16 0x289629f8a24962b))))) (q (q (q (q (w 0x25b6005896d06b5 0x2c5e17c82fb08c1 0x120a48ccad51231 0x2c4c2c64b19962e) (w 0xcc0914b138b16 0xee41824b1b87ea 0x14bc24a43b5876a 0x2c7e0328170963b)) (q (w 0x1042590c66f0a55 0x1418e4b238682 0x1362592c3d714e2 0x10ac38d4b278416) (w 0x2cae26483049653 0x23f4406859b1085 0x122c42f869291fb 0x28ae0a08a2a90bf))) (q (q (w 0x2b12596c24d1589 0x4545684b2f855a 0x14c40708288822b 0xbfc1de4ad1852a) (w 0xd0441b4b3185f6 0x2cd612a8ac49667 0x27d259bc2b51589 0x4432749f5835a)) (q (w 0xad440a8af3001a 0x2cee12a8a749673 0x120a59ec25314e9 0xed412d4b3f887e) (w 0x2643c34b418766 0x125e17784969687 0xdda075c2ef01d5 0xf43064377846e)))) (q (q (q (w 0x105e06f8416807b 0x1dda54ac2af1529 0x11b4506477785da 0x1c36008870c941b) (w 0x28fa34fc5970d3d 0x11ac39c4b45821a 0x19f6176867c8e73 0x2882527c46d149d)) (q (w 0x11b44394a2188de 0x292617e8a4890e7 0x24ea5a3c60d0041 0x774564493b8396) (w 0x274646289d09693 0x299a507c90f141d 0xc0c26342e585ca 0x299e0028a88898f))) (q (q (w 0x2c52107c1c7041d 0xac1fa4a8983ba 0x25b60b2896c962b 0x27124d5c0031355) (w 0x71443a49c58b2e 0x1c360f1870c90eb 0x1cf23bac46d0ee9 0x1e9c55d473d88d6)) (q (w 0x1f042b285369577 0x12b624584ac9697 0x1afa513c003144d 0x1bd25a6c7eb0746) (w 0x288a5a7c69b0746 0xc741fc4b51855a 0x27f60a889fc96a7 0x12025aac0dd0349))))))) (q (q (q (q (q (q (w 0xbec17f83e5077a 0x2d6605181a896af 0x18725adc2b10e55 0x934558800d0022) (w 0x34008864896bb 0x13725afc821000e 0xf9c1fa4b618682 0x245c3a482ce96c7)) (q (w 0x9f45654b6583ba 0x2da627d858e96cf 0x2dae27d855f0bcd 0x208440e85411049) (w 0x22a42a085ec9043 0x1c00680110c92 0x73c16648219042 0x1c340068011104b))) (q (q (w 0x74a5b6c1e3000e 0x1284003800d0022 0x2dc6139870c96df 0x2dce41e85411071) (w 0x2a44168806502e5 0x133e1f584ce96eb 0x60407380e900d5 0xf3c019406b8306)) (q (w 0x4e409b85a881cf 0x3f607e85a881d3 0x139a09bc3571429 0x9f416641398af6) (w 0x60e0ac82ca8303 0x14722bdc22f0445 0x157c2c54b7780ba 0x15825bdc23716f3)))) (q (q (q (w 0x191e5898b790c8e 0xac5bb4b7d8532 0x191e5bd864696ef 0x1a7a5bdc0d70a39) (w 0x160a343c5970d0e 0x190c342840f144a 0xa7a2c1c86b10ae 0x13841114a2584ce)) (q (w 0x261a5bfc2330a22 0x9025c0c06300ce 0x4743b5460b8c16 0x3400886c68ed7) (w 0x2e0e36c80070db2 0x4400680070c9d 0x1c0e74b85902a 0x2dbc5a54b878022))) (q (q (w 0x1c3a04b898562 0x2e2e3ef8011001a 0x2e363f081ef0f0d 0x21cc5c7c13b0ded) (w 0x19b411f4b918332 0x17dc43b466d8a4e 0x1f6c1a087ec9727 0x2e3e0a58b8e972b)) (q (w 0x7bc59385ff0539 0x2e5e1a0865c8bff 0x13ec511c5071445 0x122c2ff4b99856a) (w 0xb3455d45ff84ce 0x2e64281861d0bfe 0x2e14479861f039e 0x343868011000e))))) (q (q (q (q (w 0x13ec53a8b6f03c6 0xad425284e909e6 0x16bc56344f38562 0x7bc133829d0c06) (w 0x17fc2808b388bff 0x23cc2f682cd1576 0x29d40e881cf0c3a 0xad40f18b6f0562)) (q (w 0x17fc46f80068bff 0x322ffc4f3056a 0xad427985ff11be 0x17fc46f80108bff) (w 0x288c28182b509e6 0x1f9a279c255056a 0x82c3c945ff8116 0x166c50b46038f02))) (q (q (w 0x166c20389c691bf 0x288e30687a30d9a 0x188c3de842d0e89 0x4400387bc958f) (w 0x6f400a4b99801a 0x6ec34c4b9b8c46 0x15c03d4b9d837a 0x1b9a03dc18f0316)) (q (w 0x1c625cfc1410296 0x1bba5d0c46b08da 0x6d43574ba3827a 0x21bc4394ba58366) (w 0x3400a486f8482 0x2e664008b98974f 0x3400880070c39 0x442f64ba99022)))) (q (q (q (w 0x90444e83868bdb 0x13a419d84da913b 0x2eb6043886e9757 0x16525d7c9210b29) (w 0x33c2954bb19726 0x2ed619788449767 0x68a460c46f1181 0x8540c04bb784f2)) (q (w 0x2eee01581a49773 0x4440e74bbd834e 0x18f45274bbf8216 0xcdc05d8044949f) (w 0x129c25185768177 0x2f060f788268947 0x2f0e12188770f26 0xbbc17682f7141d))) (q (q (w 0x2f1e1098180978b 0x662307c60f0821 0x2eb25e4c14b010e 0x10c430c4bad8416) (w 0x2a9655281a49797 0x10c621984310c49 0x2f2a4f3c40313cd 0x194c2474bcb8866)) (q (w 0x8e01181f4979b 0x1362094c1550251 0x54c3a541f58cc2 0x2f460a3859c979f) (w 0x121a3bec77d0b29 0x11341da43b18762 0x285a5e9c4870906 0x13542084bd58746)))))) (q (q (q (q (q (w 0xc9c17244d58b0a 0xf0429f88a68b0b 0x16161ec8584914f 0x13ba5ebc1050b39) (w 0x1664234814b0856 0x2f6e172840e97b3 0x28ca5eec235030d 0xf6c2614bdf885a)) (q (w 0x2f862a8858c8987 0x285a5f1c86d1441 0x123c5934be5885a 0x2f9e0f3829c891f) (w 0x2fa612281950545 0x79c2d2814317a1 0x97c5f482db03da 0x181c2fb89f90582))) (q (q (w 0x2f5a12fc5950b66 0x79c47742db8206 0x2f46102820903da 0x14aa4bcc20b12f1) (w 0x149a261c5270986 0x194c0eb848d0a8a 0x24c04685a68a8b 0x142424b84bc97af)) (q (w 0x2fae1a08a0c892f 0x271a160c20b0581 0x22c1c34bed884a 0x9d613a81a297df) (w 0x68409a898f058d 0x21dc11f807f03ca 0x6862fb85b30416 0x25ca4c7c09910e5)))) (q (q (q (w 0xee445949738682 0x182a5f8c4870906 0x1d64138460b8416 0x215642a847e8eb3) (w 0x1d62290c2190a41 0x1ae23acc1c9019a 0xe8c3ec497b92f6 0x11ec23f842b17e7)) (q (w 0x2d0e5a1871097eb 0x2e1a5fbc0990335 0x5ca5c3c1e3001a 0x14a25fcc011001a) (w 0x20742f6496392c6 0x2fee215873c8bdb 0x2ff635f842b0d59 0x1fda594cb290e59))) (q (q (w 0xb4a5ffc703027a 0xfda600c70d170e 0x177c54b431d863a 0x300e0a5860087ef) (w 0x2a5a602c25d13ed 0x8542a34c078b62 0x1a341b084109813 0x302e21489ed142e)) (q (w 0x5ca606c0770319 0x2e9a607c003000a 0x5ea5d3c0070022 0x1e02608c003000a) (w 0x3c40c54c138296 0x250e4a1883481e3 0x2302083c5c7020d 0x27da171c2e105c6))))) (q (q (q (q (w 0x17440a745c784ce 0x4ca067c0cf0b46 0x9e4167414f87da 0x1c00886228b47) (w 0x4431045d1801a 0x2172460c00d000e 0x21763a988170f92 0x282224dc1e70935)) (q (w 0x10b439c4a098416 0x305e1178b86982b 0x1912256c1ef0959 0xfde60a81b107ee) (w 0x20dc41884f31069 0x1c945e486b6982b 0x2f243554c198f56 0x6c45c84bc98e32))) (q (q (w 0x1f6438d86f70132 0x9545af4c1b8f42 0x6c40db869a983b 0x30860ee8b12983f) (w 0x210c3838a930ff5 0x306a549c7b1106a 0x166441e4a97952e 0x1eb410588309847)) (q (w 0x307c54d869c984b 0x1e7c04c87129537 0x309e4368b90983f 0x1bba614c1b113b5) (w 0x30ae5c88a97952e 0x1a6a616c1af0df1 0x1fd2617c6a50276 0x263c3614c199832)))) (q (q (q (w 0x30c636886d30d9a 0x4400680070e89 0x30d61298b829867 0x30de0db81b50d32) (w 0x30e60da81b10d81 0x30e436181bb0dcd 0x230640c88c09873 0x30ee36884070fd1)) (q (w 0x30f63d6898f0fed 0x1ec2619c7f11865 0x30c44c78c3f880e 0x1a62618cae31876) (w 0x30ec1d186bd080e 0x2da620c47b08fa 0xb3205bc5df0b7e 0x16fe4708b71170e))) (q (q (w 0x1a6a621c6b3174d 0x2e765ce86c1037e 0x31165c181bb0ba1 0x311e37284071085) (w 0x2a5e3898c1f152d 0x2d3261fcc3f0d99 0x312623f847b0856 0x312e620842b188d)) (q (w 0x313612982591181 0x11ea624cc4b1891 0x1b0a625c471109e 0x1a62627c1b7037e) (w 0x3146627869d036a 0x314e3ec808b0d59 0x10ac3724c558486 0x315e5fe81bf0da6)))))))) (q (q (q (q (q (q (q (w 0x1c0a62cc9c50bd9 0x1bf262dc6df0376 0x31166228b830376 0x31760cc863d1645) (w 0x61c0c683ed01e5 0x94c12a897a98bf 0x25644bd885498c3 0x318e21587f690ab)) (q (w 0x1802632c70d11e5 0x2daa633c95f1372 0xab45c34b6b83ba 0x2dac634cb71059a) (w 0x312a635c8e109e6 0x4d4212819710a6 0x12ec1fd48538836 0x214e42984228977))) (q (q (w 0x106a636c2fb13f5 0x14e4271887d07d6 0x138c20d4c6f9596 0x31ce153845e98e3) (w 0x2112637c3cf18de 0xfd263acacb096e 0x31b443e4c77854e 0xbfc1f589d098f3)) (q (w 0x31e44bb4c7b90fa 0x140c2808669079e 0x31ba63ec2b1178a 0x31cc29c4c6f8562) (w 0xac41e78c6f18f6 0x21141c9841a98df 0x283a1c9c3cf0f7e 0x143c33483930562)))) (q (q (q (w 0xe4e637850b079e 0x177c54b88b91835 0x31be48c8c4b0ca2 0x31ba639c075031d) (w 0x4d42774c6f88e2 0x31cc2128c61030e 0x74c07b8c6f00ea 0x306a630c23b133e)) (q (w 0x177c31d8c2b09d6 0x31bc62586510c96 0x262a275c4711232 0x2b2c5c48c610242) (w 0x262e15680f30a02 0x63c22c837b06a1 0x85e2388075042e 0x1e411c835909cd))) (q (q (w 0x5ec0c382318462 0x262c29988c1042e 0xf3415680f309d6 0x140409283c107a6) (w 0x6d41c982b10a12 0x31e463b8538842f 0x14241588bc5042e 0x2e145fd8760842f)) (q (w 0x2fd211ccc331716 0x31245fe87fd15c6 0x27a454943519882 0x175c2ea88a50c96) (w 0x228a275c4711232 0x30c454b8c1b0296 0x494238891909d6 0x101c45144eb836a))))) (q (q (q (q (w 0x21524c5c42b0296 0x19442ef8c3104a6 0x1d40c784251896 0xaac07b812103b2) (w 0x2f145658b890972 0x27a615680f30a06 0x1d8455d898b16bd 0x12f24c5c1b51866)) (q (w 0xc1433e83318662 0x1e60ef807900ea 0x25640cc813517b9 0x109462586510bbe) (w 0x262c03c8253031e 0x27a429982a5054e 0x49428182ad01e6 0x13ac1e683d3178a))) (q (q (w 0x85c0da82b10782 0x95411c40798726 0xf0403c8515055a 0x1e611d8393042e) (w 0xac463b89c31595 0x31b4507423980f2 0x2f1403c82390cd2 0xb9203cc2170562)) (q (w 0x11ec06883ff080a 0x1a343258a09081e 0x175c2ea8361114a 0x6d445c865d17b2) (w 0x20f210bc14b0856 0x1ff211cc47b18c6 0x213a275c7b30296 0x1e232ec12508e2)))) (q (q (q (w 0x65412040798a0a 0x19f62fb85b3058e 0x19f211cc65d0471 0x216411c467d8416) (w 0xac403c8393036a 0x1ab40a586a480f3 0x8e60cd8197010e 0xe4e5dc82ad1711)) (q (w 0x4840e9485984fa 0x2f1c16780d71317 0xac44e1cb4b16de 0x27a613e885916ca) (w 0xac45b384b90cd1 0x21644f48a938b26 0x46608c898a93d3 0x1e611d89e900f1))) (q (q (w 0x2d7a4c5c425137d 0x8e24dfc76118b2 0x57c20e49e990da 0x1f9c1d186ba952f) (w 0x1e7c5e487d89713 0x2d7c20389be978f 0x1e415882ad04aa 0x20f44e28838937f)) (q (w 0xac432e8bc99076 0x20da03cc9bf00f2 0x1f9232ec7b30416 0x7dc47449bf92be) (w 0x9cc5b24a85950a 0x2f6619f88e896cb 0x2bae32583a315d5 0x163a5fac31707f1)))))) (q (q (q (q (q (w 0x26427d819b1316 0x262e27987e916be 0x262c1538a2d0a6d 0x1414581827501ee) (w 0x28b62798c1c9317 0x2fee3868007133d 0x140c581827504aa 0x262c615c8e1183b)) (q (w 0x754076498b8476 0x18cc2db85c3007e 0xf840bf80c5074a 0x24c096812b0656) (w 0x257c3008695010e 0x21ac2e6836701ee 0x2dac4638bfa807f 0x109401f82ad09e6))) (q (q (w 0x8ec28189c710b6 0xfe0da80791316 0x5fe58182751459 0x19cc0ff8a5f0995) (w 0xd942f182f10cb6 0x24dc32b84dd09b2 0x122c4f6869112ea 0x5fc41f8503109a)) (q (w 0x11c42bc823b1286 0x140441a881f0fa2 0xd044e5417f89e6 0x4d457183c10332) (w 0xb3c55a853d0132 0x141413e8b031876 0x140441a817f18d6 0xfc1ff8405080e)))) (q (q (q (w 0x1e40da812509e6 0x5fe1298b6e807f 0x5fc42a41ff956a 0x307c0a587d882ff) (w 0xe960cd81970132 0xfbc2b984bf0551 0x5fc2c6853d0a7e 0x10942ec867b0476)) (q (w 0xe942ea864b08f6 0xa9c42a81ff01ee 0x5fe156850f01ee 0x315460c8aed178d) (w 0x25642fb85df0c5a 0x94c328864b12f6 0x3445a842508f6 0x12e40e68537094e))) (q (q (w 0x142415581e503ee 0xab41e788ed0a1e 0xcc20ffc3f507a6 0x162c1bd83050626) (w 0x2b4458981df0b1a 0xf340ff82a50a66 0x20ec0bf88ed07ea 0xfc0da85090562)) (q (w 0x1ba4589417f80f2 0x2ad4271885283ff 0x137c2c742a5879e 0xfbc19c84f48663) (w 0xcc429e87c105da 0xe4212839d118e 0x192c096847b08fe 0xe942ec85d50b96))))) (q (q (q (q (w 0x49411d8515054a 0xa9626680f7036a 0x27a4198c2531181 0xa942858669156a) (w 0x3dc15682b1054e 0x5fc03c803f036a 0xc18c8030854b 0xc01a80308973)) (q (w 0x8ec47682ab133e 0x230456884f88063 0x145415682a50062 0xfc0bf80790476) (w 0x267a018c2a507ea 0xd647682ab0972 0x3064328867d0f59 0x109443689e908f6))) (q (q (w 0x6d4589858d04a6 0xf3c01a825d15a2 0xa94018850b07ea 0x1e401f823b02fe) (w 0x11c4158884e8063 0xfc0928031006b 0x6d407b89be8063 0x16420bfc50f007e)) (q (w 0xf5c0ee84fd07ca 0x384568828915f6 0x15845f6858c8513 0xaaa152c3f50796) (w 0xfd428482891102 0x6d415682b1054a 0x5fc03c8031007e 0x5fc092803482ff)))) (q (q (q (w 0x2b2428a4035807e 0x8ec15682b11182 0xd4018803f00f2 0xa2657387a082ff) (w 0x180434a809314d9 0x132c1e083f501ee 0xd9430c86250cea 0x25d449b8b2709ba)) (q (w 0x250c41a89ed0916 0x20fc3e8875b103e 0xa962858c3f109a 0x22dc20f83ef1249) (w 0x180409681350072 0x231443585cd01ee 0x12e65b185608073 0xe646380390b1a))) (q (q (w 0x3940c58869138d 0x1734300812b026a 0x6d44e3842510d6 0x3dc25c8a5881cb) (w 0xe74212803901ca 0xab40da885b138e 0xa9201cc2b1099a 0xe41ff8405080e)) (q (w 0xc401a817f0562 0x6d409284710476 0xc601f80790af2 0x7dc0e6874d07e9) (w 0x3dc04c85930f6e 0x19442ef81970332 0x2dfc2c7842508f6 0x9f41678063026a))))))) (q (q (q (q (q (q (w 0x9d45c340358302 0x238428a8bb909ca 0x225432440398302 0xd450384070e5e) (w 0x6d411d803916fe 0x60413e82cf00c6 0xd4285857a806b 0x9f40c082cf00c6)) (q (w 0x1e4018803f0476 0x2d941588646806b 0x5fe11d850901cb 0x8ec28a8b4918d1) (w 0xfc0bf82b111c2 0x5fe01a80790062 0xd411d850b01c9 0x1e40bf8031007e))) (q (q (w 0x19dc63e871a8063 0x1ca201ac0310e5a 0xac43958035138a 0xc439380310e5a) (w 0xab41298ac4806b 0xd4627869d0062 0x2d6a01ac031024a 0x14140188035080e)) (q (w 0x1c9a01ac0310e4e 0x179c393403f8a06 0xab43458ac50a7e 0xd4158872b080e) (w 0x19a45b340318062 0x1e61178180806b 0x1ae416e80870c15 0x1eb44188a390e06)))) (q (q (q (w 0xacc5d340e5907a 0x96a0bfc1b70d66 0x2dcc03641cd846e 0x1652036c8391062) (w 0x1b441058099153e 0x1b0c28085050dba 0xabc36f80310d9a 0x4ec2ee42758062)) (q (w 0x276c45c86f6854b 0xc415886e28997 0xe8c1c444cd855e 0xfe418383170da2) (w 0x21ac34a863101ee 0x94c0188699010e 0x138e01882ad1706 0x13d65b388590cd1))) (q (q (w 0x2844292848b0db9 0x6641fa81350782 0x21ac2d8869501ee 0x1b42292c9ed126e) (w 0x2642b9c6df0a0a 0x13d437085410a4a 0x159c13a84e30db6 0xab45c186e5099a)) (q (w 0xab461a44cd8062 0xc426681b70d32 0x138e4418240899b 0x133227ac6fd0ba1) (w 0x31ac36f44cd855e 0x9d41568b8300f2 0x9d601882af099a 0xc413a82af0d85))))) (q (q (q (q (w 0x9d608f81a48063 0x13365a68435169d 0x87a292c15311a5 0x26c555421f92d6) (w 0x170e04d87648b6f 0x271a2e8caf515b9 0x27f457845dd98b6 0x54c13a45e38062)) (q (w 0x178c08d892e84eb 0x1ec208dc03104ea 0x14cc25e42759446 0x2c44c888e88a67) (w 0x2b6c4f545e380ba 0x6a402e85e3000a 0xc411d811f034a 0x7f408a45e78236))) (q (q (w 0x1740bc41fd800a 0x18ce1e78b148c33 0x6a402e817911d2 0x179c0fe811f034a) (w 0x46e018823b0236 0xc408d872f0ba1 0x2a140a981a48237 0x6a22f3c9fd023e)) (q (w 0x196e08f81a50bc6 0xc411d867394ce 0x21240d446758236 0x19d433ec11f03fa) (w 0x46e08d80310476 0x174233ac5030cf9 0x264c2e846e993fa 0x46e018811b023e)))) (q (q (q (w 0x2ea2ffc5ff0d75 0x67c5bb40bb804a 0x1dae087876a8eb7 0xe123e8c81116b9) (w 0x11945ef438588d6 0x21262348c2888cb 0xb3a429c4f316d5 0x119c4f3427384e6)) (q (w 0x21562cc895688cf 0x23c242cc44b0b19 0x7245e8488185fa 0x17964be85e49107) (w 0x23ba234c46909dd 0x11bc4af41c98392 0x22562378be289df 0x1aa05bc1b3016d))) (q (q (w 0x35c3ad406b8372 0x119e2cd84668eb7 0x2162235c46b1645 0xe8c1c348598aae) (w 0x69457b81a8918f 0x1b441448ef928e 0x23bc08d406d9076 0x2e1a018c031023e)) (q (w 0x22c463411b8466 0x19a2463c6a50f3e 0x23845fd48f189be 0x249460e8b6a924b) (w 0x14044708b650a06 0x8dc57a825a924b 0x24be1568b79128e 0x24bc33e8ae51509)))))) (q (q (q (q (q (w 0x47c0d281a900ba 0x14c40e6858a925f 0x23a458a802d0556 0x6940d4805d15ea) (w 0x24bc3b1802d823e 0x30ac33a42ab823e 0xaae08f82ab124a 0x2c7a33ac161059d)) (q (w 0x14f420f841b04fe 0x24965e787bc84ff 0x24be12a82ad1731 0xf224abc5af10ed) (w 0x17405843c981ee 0x2a440ae81d092bf 0x60a4b5c2d1059a 0x6cc34d418384f6))) (q (q (w 0x262e4ee86c284f7 0x267e39381ad0e05 0x9ee4c581ad04f5 0x257e0d4895f0349) (w 0x13dc08d8b710599 0x46e4708b790c8e 0xab40c0822f0b7d 0x9b6000826c9397)) (q (w 0x2a6c3578c2d0e39 0x27762838b5093b7 0x1b7a01ac5010069 0xa9c167499f933e) (w 0xe3c4d183f9082e 0x201c24384830a2a 0x206418249e78062 0x10fc50d8a7105d2)))) (q (q (q (w 0x26942438483089a 0x1de64f3877893d3 0x23ba4f3c1ad0df1 0x49c5e448ef823e) (w 0x1c9c0cc819d0dbe 0x256412d8a11026a 0xab4626886b0b62 0x843bc850b11de)) (q (w 0x19a45b28b4a8ef3 0x9f41c988ef84fa 0x93446043938ef2 0xabc15683930ef3) (w 0x288e57086f88727 0x1fc0438add0e4d 0x1ae4126802110ee 0x23042ca85f704a6))) (q (q (w 0xe4c15688310f5a 0x29661de8486945b 0x121a542c3cd13f5 0x27ea555cb19176a) (w 0x94c55d4ac9879e 0x2b761268b8295a3 0x21c243839d016d 0x2f242ca8727100e)) (q (w 0x934010867d0062 0x230436f82530d72 0x2de1c982ad055e 0x47c0d488c312bd) (w 0x30f407b845e9187 0x230c39381b309de 0x94c2ca86b90bbe 0xabc3f288c10dbe))))) (q (q (q (q (w 0x1434010850b055a 0x2de1c98a2d016e 0xe4e0d28a1d02f1 0x270a44ac13b1129) (w 0x9f42888a9316ca 0x12dc1fd48c38a12 0x31ec15385351387 0x269452c4a2d98ea)) (q (w 0x174419f85e294b3 0x47c4a381a50352 0x121c43f83bc8bc7 0x26fc07b8a93934a) (w 0x1c9c13d89bf900e 0x8401882af15cb 0xcc405b850f0bc6 0x37c25d45e3855a))) (q (q (w 0x69432d85d1022a 0x2b9232dca67023e 0x2643054a678a1e 0x2e2c55d82dd0276) (w 0x182e12984f5170a 0xe9e47683a70769 0x143c01082ad0c15 0x2b9e129876095cb)) (q (w 0x196c533872715ca 0xc415782ad016e 0x2dc28485e30042 0x1456d8b148bc7) (w 0x1cbc474465b80ba 0x6940d4805d0cb6 0x394393465b823e 0x14241e78a2c81cb)))) (q (q (q (w 0xab4305872691d3 0x143c0728ae70042 0x230c01082ad0cb6 0x144405b85e30a12) (w 0x27ac31040e5816e 0x574403896707ae 0x8bc0c18c5f02c2 0xab4157825b046a)) (q (w 0x2e620c1c0210062 0x60c12985e393d2 0x230c15680210062 0x26fa0c1c0e5016e) (w 0x1c9c36f86b90366 0x3942f380310a1e 0x2dc0c182af0042 0xc415685e28bcf))) (q (q (w 0x3942f382530042 0x6940a98bd88bc7 0xc122f3c11f13fa 0x6cc5d6460b8cca) (w 0x20c436f86b90fee 0x143c47487270f5a 0x179c2848021055e 0xab446045e7816e)) (q (w 0x179c332c2530cb7 0x144407281830bc6 0x4d416840b7816e 0x223c44d8a1281cb) (w 0x20845d4848b12c2 0xab40f18b850bda 0x2dc018892e8307 0x2dc12a81828bc7)))))))))) (q (q (q (q (w 0x2dc01085e30a02 0x283a0c1c0b70a06 0x47c0d045e38f7e 0x9745a541a18b2a) (w 0x179e2ca85b31412 0xf3c55a890f0e19 0x68459785e71866 0x9541568abb170a)) (q (w 0x140401a86690042 0x176a01ac0b70306 0x140c01a418392ae 0xd605b8507016e) (w 0x2de01a82ad0235 0x142c03cc0790445 0x60401c82cf00c6 0xe601a80b704fa))) (q (q (w 0x2de5b582ad0b7d 0x604167806300f1 0xe405b850104fa 0x91c48b4039806a) (w 0xd401c850d0c8e 0x68c10885be80c7 0x143413e81810cd2 0xd401c850700c6)) (q (w 0x21dc129896e8073 0x1e8c5cc88050e3a 0x1e643c872480c7 0x2de225856103fd) (w 0x16542fb80630906 0xc401a82ad0cfa 0x196a08dc0390042 0x46e01a811b1692)))) (q (q (w 0x13d404c81ad0549 0xa965c18b8b158a 0x22ca13fc43d04fd 0xbb415381df130a) (w 0x14d429b8b130b1a 0x9fe1e7827e8b7f 0x179e153853107e9 0x2dbc252870d0a6d)) (q (w 0x1eb232dc4f90b16 0x19f64ac8727184e 0xf3c21e8c7104fd 0x7f60fe802c90f3) (w 0x179c29e82ed1161 0x145440385bf094e 0x46c01080310cd2 0x5bf806a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(16,11677712430),(17,10847144907794660253719),(22,76473524289209645703356562),(24,824229107063308335),(25,1720455),(26,1135043457821179998),(27,7637699726526800527495),(28,9150620991290851983454),(29,381132868086438622483239765877504878977034),(30,1302623),(31,15503441950),(35,7674741834561635860620),(36,63145348290971402350547985950191345693),(41,129660024460957366941220875),(49,747786514153796255365011865647),(53,3166841946425577600608726120151796729356886022),(54,916151800548492188690220367922),(60,91282533294896197566447630),(61,8117486221324723585168),(80,936862535503716487),(87,932332543839166510),(91,626472622208523650351742296244),(93,14026924169),(103,1683603422718953213516427619811334),(105,121508115734677),(114,12550750235),(115,16309248135),(116,123615100178952994481725446),(117,1859759),(120,990891434361176217),(126,1012654900665982928595003260938),(131,14462490561363849658374),(138,100616455315603),(140,124806851911818),(141,614091408353108385326907261022),(148,932347937874485393),(155,1058466323049701515),(156,1090000867967975594),(167,995412625906122888),(186,981886983952629915),(187,8412728724089973891266),(191,6346369091270420471839),(192,133603213631658),(193,1292591920887226382),(201,1058466873409224843),(208,55314222888504306864447535),(209,1139544311555596466),(225,80273610948643),(228,2028404386284037923462673126735878),(230,131957301559440),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(235,14905419600110310195234),(236,873793445264703622),(237,873797843311214726),(241,13087703212),(250,1914089222441812010),(252,100067236438150),(253,126456052433063),(254,76473524289235484830711967),(255,139104597442794),(263,163425616307353245215308726278),(267,11693407050408671278448536379123954359634059534358),(270,129205166907531),(271,837765199746654367),(272,1053944579064430763),(273,1053937981860438154),(280,581900130816645208529855160458),(284,5801308944721869864786460504481814),(292,12215181455),(299,10671595667),(303,1427417850506677007530128195947216313386287135),(310,1338782651207984607975840436797446),(311,11289920813158069854226),(312,11289920815357093109778),(313,102816619602074),(314,74961665795205130460020768),(317,5829873772406635765791),(319,5132051336895576141522558476599452),(321,837769598330101906),(322,1089973376620331187),(323,1089971177462849682),(324,8265123232005697019962),(338,34231272151089372868063703240943296559),(340,1044962122311188654),(341,1139547057448927391),(350,1843293),(352,11585037196439035723823),(365,117570471175457090184601610),(369,2914887322415409610766),(370,34458075586179676921987090),(376,14794739153262386675778),(390,1468216364308684806),(391,13288857753),(398,8486448143091262210182),(408,16107602065),(415,15503376519),(419,12175256455500821782538),(420,12175328519691929477130),(424,479159448337125967234458777065634606596128),(428,981897982156300426),(429,8634062630277010899082),(430,1053962173263995018),(431,139103993299117),(437,1630361895557636173),(443,15906717905),(444,123708816728212),(450,12322906976431257542726),(457,8043618173089700036754),(458,8080606234080112173199),(466,47524322924691855586246767918727815190),(467,1026944424125579409),(468,8412670175645416308881),(472,15101190289),(473,8892357587952331268290),(474,8412728724089973784721),(479,1080987070167130256),(483,1522266157712302098),(484,10670530583),(491,1089990970819895442),(507,32342344752912628957028366),(517,139104530219221),(523,133055739748507),(536,123315045737123898500644930),(539,2515266406971510306941989988876316),(547,8412710713539151020189),(558,1135030266232520860),(559,16309248150),(562,12765583798204147130397),(563,12987052816778052313120),(564,316941969902744220258676195350),(565,12765628834750780792858),(582,194620672491619),(583,896375582583995310105178890287),(584,194621209395299),(585,15101141191),(586,16242229475),(587,1089998668676251814),(589,17448186498066363853450889720930557986),(593,2040037),(598,108203104088588605979025455),(604,1117027414004105366),(605,127007687237782),(608,13208413748962376736809),(609,921139219441970303187357696050),(610,13490110599),(611,1139547611030405333),(613,708167594684214036332414230550),(614,76169927396920719559073873),(615,5111783788315420822729689170419912),(616,136355549880520),(618,517286689427102108695301729244003095109658),(625,28411490944055492919640078),(629,9298140900131283918875),(631,4722722293080878473238),(632,601707171482019217629267410998),(633,16980582641),(634,98967590502428),(636,139104597401773),(638,1080994218401956012),(639,1135039063399170220),(654,711649014735487006),(656,102816082534539),(658,113810125070475),(665,73450803871286449283686566),(673,13872528070710057959509),(674,549957784193497929607120731413282958934050),(675,1089973926376145066),(678,2515308503280075497729613917339700),(679,10551974489564368805902),(687,1117027414004564148),(688,1117027414004367540),(689,1103514961828012178),(690,1135043461982617780),(697,10201186328),(701,128654538793098),(704,136905573933257),(705,4929066279031579845472555744329754),(706,34458075608697675394416658),(708,1139547611231781084),(713,1094477526070509718),(714,28992077918),(718,14351864145614343323654),(719,13651153631026661179442),(720,14499438098204019736582),(721,133603213615258),(722,14315123789751604543522),(723,14942159955973048975366),(724,15089733908562725388294),(725,15089887040847405711394),(726,576512433041326102),(727,3481903),(728,3514655),(729,3547451),(730,4243016879570600280086),(731,120407194738827),(732,14094164121),(733,3350797),(734,3481873),(735,614090803668837649127805288542),(737,111611101716619),(739,38689869402176441069002778),(741,3449113),(742,3514649),(743,3547417),(744,100615985447057),(745,3416349),(746,3383583),(750,594258372572334214982023217240),(751,3547423),(753,9298276039463033086162),(754,8412701696994047139994),(756,990912328437547147),(758,133052987965554),(761,4722789847075960176654),(763,3547439),(764,3186995),(765,13355924648406880313355),(767,8929151952371149299727),(768,4722789838828884672534),(769,8633913996085943459883),(771,3547447),(772,3121467),(773,8523422699331180396738),(774,1835103),(775,232760536037143348928926007322),(776,87421510336535),(779,80273610948709),(780,8043618171440365453455),(781,2028448957264014187361744988487686),(782,1035908187906162790),(783,1089951383434608754),(784,131951194357894),(785,702641815480746012),(786,15052993570294320398402),(788,1228871),(790,3383631),(791,3481935),(792,3514703),(793,133605360787591),(794,117581687070618017579352148),(797,3383643),(798,2842911),(799,3039579),(801,3514715),(803,9335169527061636006068),(804,1116972981198831736),(806,3514721),(807,1053922586415644778),(811,3449191),(812,3481959),(813,1139544862452703412),(814,9298212957725321977899),(815,2973999),(816,3481963),(818,16107626641),(819,125903880405126),(820,15705358563),(821,133055538389193),(822,35063091961341453690814502),(823,3449203),(825,73148535320217266565669008),(826,120409074057373),(827,563003285842886688),(829,3449209),(830,326707297885623003687560428189857536663584),(832,8892357587952868163778),(833,11585118278274758623261),(835,4612231017210527318076),(836,102266595106962),(837,576527280542302296),(838,3416411),(839,4722929496601989464156),(840,28186771550),(841,28455207006),(842,4722789838828884639758),(843,14094327955),(847,14020088512500852293692),(848,8265136760399987286172),(867,684627416971264024),(871,195),(884,100615985537169),(885,6420169582762187407393),(902,125356406628524),(919,16308953235),(920,136905506963669),(922,56220437682920203387068467),(924,104576031414278396255133725),(925,23287824478),(926,4722848418613416312911),(928,927821796849270862),(930,981864992377716826),(931,123157382692910),(932,1053937981860438171),(933,87421510361227),(934,14161502355),(936,1013422079767593006),(938,1720343),(940,282270278373146871828672757766),(941,85222285762590),(942,133605764063437),(944,138550546104444),(945,16308682899),(946,111611101692043),(948,16980476085),(949,87421308977176),(952,12802463742563576889358),(954,27808651491856696255627278),(955,1026942225236975816),(956,16107602095),(958,4722789854223926640666),(959,113810125013137),(990,1008886590141939808),(991,133605831188693),(992,133605831123122),(1000,126455918223462),(1040,9298276038910189863029),(1042,7158178971595958206598),(1058,16309248198),(1059,1360112928807968785),(1060,10551974491763392094230),(1061,2941231),(1062,9150621011629736509529),(1063,1117024664016846937),(1064,8486484160886587252763),(1065,139104463233197),(1066,14020088509751603503133),(1067,27717009502),(1068,139104530211029),(1069,4722803383716452892704),(1070,72538648572195291275821096),(1071,38689869460746878073749542),(1072,133605428519114),(1073,133605830647955),(1074,1360143716006092842),(1075,1360189894957424654),(1076,1080983767806124125),(1077,28723642462),(1078,19261292638),(1079,27505239323725785829990414),(1080,13288808583),(1081,10551947470165694996494),(1082,2089335797133173826439968242941962),(1083,1360145915297783822),(1084,5132051339615659235655474119688348),(1085,8965991420966902775942),(1086,138555110105300),(1087,14027399318),(1088,1135044011537080521),(1089,247607957310063223079140941863),(1090,1693419988130209817),(1091,102266796662930),(1092,16980386011),(1093,1139547611231568050),(1094,139100771680409),(1095,16175079631),(1096,10671571097),(1097,10671562894),(1098,38688541078961751981269009),(1099,87421443276936),(1100,22482518110),(1101,16175079625),(1102,28412708595820634780811278),(1103,3449143),(1104,1053945129088696491),(1105,316941969902793790644325449754),(1106,3416379),(1107,4969712802281476021418593589100570),(1108,1134987379708313724),(1109,837749804301860922),(1110,6862904954082770862138),(1111,68917073748282960456048834),(1112,1139536065151492290),(1113,9335079445721964413122),(1114,16980345005),(1115,1139531116141191322),(1116,10551947470165694996502),(1117,9335151502766045298844),(1118,67705712620638843091812430),(1119,878304192523108507),(1120,16107602092),(1122,14765744323),(1123,6774834895136207209545971211386927),(1124,2547999),(1125,819735405792378934),(1126,4722830405312002252814),(1127,9335079443522806939842),(1128,3416445),(1129,113810125045899),(1130,113812004135051),(1131,8523422699330777702594),(1132,56523997397979358288265270),(1133,14315123807345938333762),(1134,102815881175164),(1135,4464548966684787605536),(1136,2072805),(1137,96217939001483),(1138,87421510426771),(1139,102815008759955),(1141,842260551895662682),(1142,1597590),(1143,623996742166819354150025224366),(1144,15906685155),(1145,1139547611231699122),(1146,14698143891),(1147,139104933011688),(1148,2744607),(1149,24181431293125797785845777),(1150,138555109933185),(1151,1117015863494451230),(1152,1117015865105063990),(1153,113261375897646),(1154,990912328639307915),(1155,1878064824006098994),(1156,8633787858466026315806),(1157,8265123215508995563547),(1158,1117019166458519654),(1159,16309330130),(1160,28411490926041094410125326),(1161,8486340030308973068315),(1162,136355549806721),(1164,1135030266030686301),(1165,138554573168849),(1166,94905289007684416478355482),(1167,1135044011537268948),(1168,238047421874214),(1169,8486484158686758821927),(1170,67705712670180088998838368),(1171,12550840474),(1172,1364647315633487919),(1173,1396179110363324454),(1174,1630427866859126826),(1176,2028404384168011861222355525255174),(1177,12765709902292852490266),(1178,9298275992726473170974),(1179,3416435),(1180,11142315338119445266446),(1181,29922832695026112912244742),(1182,15503835214),(1183,1360130521329614865),(1184,9298167940976341516444),(1185,9150639005139001606187),(1186,8486511180284925698087),(1187,12550660243),(1188,9335079442422892609690),(1189,1396172513025056790),(1190,14094090311),(1191,8412728729037641891997),(1192,711647911263723535),(1193,13208332681418425950255),(1194,113810125013127),(1196,927828394320977935),(1197,8264857500385557954656),(1198,38689094463269564758302734),(1199,7600842272124739649670),(1200,4722888963654916227154),(1201,13651730146204790177842),(1202,166035852746794),(1204,94018915745931),(1205,873801143456866438),(1206,1053962723153666195),(1208,16979501149),(1209,109411771653779054783848495),(1210,3416427),(1211,134156727894235),(1212,38689574254271261716135983),(1213,1080977169931051089),(1214,14698438810),(1215,102815008792726),(1216,9298248997517256466510),(1217,132506252443855),(1218,13893181590),(1219,133605361270938),(1220,8412728729038447247554),(1221,5829873772406635765784),(1222,120407194755214),(1223,86441553765684210439553055),(1224,127007485812883),(1225,10671538323),(1226,102815746965555),(1227,9187577558973267345608),(1228,1914089222441615402),(1229,1035935120370294823),(1230,1302663),(1231,1080950782457741345),(1232,14832804038),(1233,15101214927),(1234,1843405),(1235,131953543463056),(1236,62871522002217068389302406),(1237,62871522033746114272919691),(1238,779209057533853835),(1239,779210157246808203),(1240,1360143716006092814),(1241,10671513742),(1242,8966176068551893532811),(1243,133604555956371),(1244,7600896314770914394139),(1245,10671472667),(1246,6715398548333900587023),(1248,120410617782426),(1249,127008828440726),(1250,563016481593081944),(1251,4722803383716721393696),(1252,4722789871818260496410),(1253,139104529899703),(1254,563003285842837578),(1255,2028466290842674116885172300431366),(1256,8634067138824709456076),(1257,28411786127989469291421710),(1258,7505387856700126030729720984199195),(1259,1843281),(1260,316941969755170267668999782422),(1261,1008893188419747873),(1262,132503433478190),(1263,8965991420965225054342),(1264,1121529914053157077),(1265,1099011914909311159),(1266,120407194837134),(1267,8264843959342521901081),(1270,27918336094),(1271,38690238350587407785787421),(1272,84122572841096),(1273,932332544376094859),(1274,86441664338046867269173273),(1275,4722789854223926706202),(1276,4722789853673566847002),(1277,1035943376842195138),(1278,100615985537171),(1279,10671562835),(1280,1950088878576943126),(1281,1053937981860438159),(1282,136904768659667),(1283,139104933011692),(1284,94904624852840169098043423),(1285,9298280542513307353309),(1286,12765561280205473407007),(1287,9298276039463033012434),(1288,129205167038618),(1289,1035941177416237139),(1290,986403780672577675),(1291,4722803383716721328160),(1292,15503868111),(1293,133055538405577),(1294,10671538315),(1295,38689094571355955815170065),(1296,10551893412126692425745),(1297,9150593952648576835612),(1298,1396179110363324438),(1299,981886983818403975),(1300,539804123671108462435275817104),(1301,38689094629935189449990173),(1303,100949106390483070995275783),(1304,1026944424327372994),(1305,104575551798932480008347677),(1306,492728548786953075409384194062),(1307,14094557385),(1308,1080966175754780699),(1309,5571493222691782254618),(1310,133056410894537),(1311,87421241925767),(1312,139103322202320),(1313,8486497686535857045698),(1314,139104530170037),(1315,139104530301109),(1316,1135044011537342665),(1317,120960977551387),(1318,1228883),(1319,10588994098295986184221),(1320,1139536065151434946),(1321,12550619187),(1322,102814673133707),(1323,10671472775),(1324,1080987619453108368),(1325,1765467133854670854),(1326,626470808303217833202406793410),(1327,680007),(1328,901329760961706433388141428779),(1329,9335079443521531822237),(1330,139104530170069),(1332,133056008241353),(1333,104576031423286146071412815),(1334,123615100291544634567647238),(1335,8412728729037172129949),(1336,133055538430150),(1337,679959),(1338,100067639132214),(1339,15503450247),(1340,139104060448981),(1341,127007687123079),(1342,13288857735),(1343,7674768884196946591880),(1344,120409073991837),(1345,120407194837142),(1346,8966153564848951722178),(1347,120960977551507),(1348,1139542659670909103),(1349,102815008792718),(1350,133603213394067),(1351,1121529913046163637),(1352,12550750355),(1353,1080987619452698768),(1354,11543978038),(1355,8117553796212875042955),(1356,13892829214),(1357,711654512695975969),(1358,13892763783),(1359,238047421874190),(1360,871548477895258300936769241117),(1361,13651113095330338922551),(1362,106665178554522),(1363,91282164359977885575274510),(1364,873796744135131270),(1365,1135040711861280924),(1366,8966135548799832473746),(1367,87421711663243),(1368,125356406595719),(1369,8412589094907325833362),(1370,133605831172274),(1371,133605831172277),(1372,8966135553747634798738),(1373,102266662387770),(1374,981872140075745370),(1375,166579703005206),(1376,986391134678106271),(1377,7158178967197911695494),(1378,98967590518814),(1379,67707889381477186628796509),(1380,8966153568147486605506),(1381,1135043461848514738),(1382,120409812025491),(1383,7158151948349799022735),(1384,102266662166586),(1385,12550840490),(1386,1135026963334570077),(1387,8264857502583775559738),(1388,6641602573092923793466),(1390,98967791796248),(1391,1099011912761753775),(1392,9150287705671201398812),(1393,9150566928848098377817),(1396,1302675),(1397,106691282672723124969152526),(1399,102266325909520),(1400,824246152782233734),(1401,136904499888263),(1404,120409073991839),(1406,9298248963432396005392),(1407,16980541681),(1408,12550660235),(1409,1974499),(1410,9298172444576438714524),(1411,1135030815786959004),(1412,102816485294234),(1413,8486321992267675230262),(1414,6715263404610951700495),(1415,11745353863),(1416,12550840495),(1417,1139544862251368620),(1418,14094033031),(1419,1135028616763613340),(1420,1135030815786868892),(1421,945855987910377618),(1422,134705611301043),(1424,1896078671618916402),(1426,73148498570860252624437448),(1427,13355929156955920621615),(1428,9298140884736309698590),(1429,75264229494205887253414082),(1430,98967791845406),(1432,1080981022584717456),(1433,9298212923638247186507),(1434,132503232036894),(1435,136900741677086),(1436,136904902541418),(1437,132503366434870),(1438,100067638911030),(1439,15101288605),(1440,68917073707745065244672172),(1441,7600878300365559554063),(1442,87421443252359),(1443,15033810990),(1444,1139547061408850093),(1445,9298276039463032750258),(1446,9298086833846011830353),(1447,7600761199081552486428),(1449,1035941177415876742),(1450,98416962224275),(1451,8855450582408893153424),(1452,96217938968721),(1455,136351522848888),(1456,13355924648408021327914),(1459,9298276039463032807607),(1460,139104395952301),(1462,125356876398764),(1463,15235186860),(1465,1135040163111444597),(1466,8043694749677467713692),(1468,1139547061408858292),(1469,5829869268256850755614),(1470,76473708779200820958544044),(1472,133605361016971),(1473,98967590469656),(1474,128654941454442),(1475,125356406571179),(1476,8929151952371149709393),(1477,113261778665550),(1478,8486430115490425069607),(1479,981870484633411611),(1480,708167594684214036332414230542),(1481,1950117466483318798),(1482,8265123242997524987979),(1483,264946977058585753522872246294),(1484,123157383315552),(1485,47153494062834282639663137),(1486,702645114417979425),(1487,711654509138894875),(1488,113260301639771),(1489,6862891406993494630427),(1490,1008885483583037465),(1492,126455918198886),(1493,1630433370859986986),(1495,576512432504389670),(1496,4722848419710780170254),(1497,13651108582381641228307),(1498,133605361328329),(1499,1139544311555645621),(1501,87421510344839),(1502,10671571079),(1503,873792346222944394),(1504,8634112112688173015079),(1505,91282533493058972573622286),(1506,138555110088899),(1507,47524322924691855586471973741706731552),(1508,9298276038914215755864),(1509,122408351372412926619615298),(1510,222109000056931),(1511,87421711687819),(1513,1026944423119003793),(1514,38689205319407381053177873),(1515,122406174417886809864421391),(1517,470969739345992489385703566724623493185554),(1518,95118293155988),(1520,139104933011676),(1522,38689205319406831364472861),(1523,1396146124410445865),(1524,6288294709540321106910483858055195),(1525,104576031414278396255363103),(1527,100948774286038799349047313),(1528,1139536065151385745),(1529,8043708210992957235217),(1530,15503843478),(1531,86441664446142054620454934),(1532,68916815309192501853913243),(1533,69521647167396488634794134),(1534,9298140877039728304144),(1535,1080983767805583387),(1536,1026923531458674842),(1537,38689094625413994817773590),(1538,6604510890821396422682),(1539,15827716260403152658446),(1540,8929282580404407533741),(1541,38689205319406831163146266),(1542,990887036314665105),(1543,981871590655615111),(1544,981886983952621703),(1545,6863008500583537827867),(1546,128651182932074),(1547,15302295723),(1549,47524322924691855586526018587576713263),(1550,76473524293737984946454678),(1551,7600896314764337471503),(1552,1139544862251368629),(1553,138554572284001),(1554,1080992565912002603),(1555,539789009958180624066190499854),(1559,6862891436128740794384),(1561,119858848432218),(1563,810731502320230431),(1564,711654513232846881),(1565,9150512885652569923662),(1567,9150422813660022513722),(1568,58491062362195244701993486051009331232),(1569,98967590404112),(1570,6641602571443454615585),(1571,9298275989428407902297),(1573,7140022271286031101436025530712096),(1574,1474705),(1575,711652310518079505),(1576,711652313672720417),(1577,8043708236831480209423),(1579,76170370100764090078830625),(1581,1080949682677227553),(1582,2170450588126765901213887908495374),(1583,6641535016349532831884),(1586,76473745663674071601545388),(1587,34231393810884068181906870472183898134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574694,get4 s2574694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262c37381b90d39 0x4ec51d427b84f6 0x2aec27a8ac517f6 0x8443c867d04a6) (w 0x7340f183b48bcf 0x114c2c7848506be 0x13d40d68ac48cfb 0x21e613d82531706)) (q (w 0x155c403867d0bce 0xab4018865b094e 0x7f415785bf0a16 0xd401c80210236) (w 0x7f60a0846a8237 0x46e08d82ad0ef1 0x2e2c2dfc09910ed 0x6842fb8ac50a0a))) (q (q (w 0x9545c28abb0b2a 0xe40108501055a 0xe608d85070236 0x46e15689cb0c8d) (w 0xab42ca85f700c5 0x94c5cc40638062 0x8415580628bcf 0xd401c85090236)) (q (w 0x844ac8bb080c7 0x1c0444a86b68557 0xfea323c7e30e4a 0x106c25b80650232) (w 0xf3c21e827f083e 0x2b640d08b848233 0x19cc0d285d104a6 0x142401082ad023e)))) (q (q (q (w 0x114c24141a18072 0x9ec155864684ff 0x9fc15782a504a6 0x18c28781a10f5a) (w 0x142408d8021055a 0x4520d0c0350072 0x47c01683d30976 0x1c9c5c784e2822b)) (q (w 0x9ec41889590416 0x4543d682af0232 0x143c284811b0042 0xd40d080630072) (w 0x12141bb858e84ff 0x60c5c842a588a6 0x2e0c5628099035a 0x94c5c28b8b09ea))) (q (q (w 0xa94157811904fe 0x68428781150f5a 0x18c156811b0042 0x144401a80390a12) (w 0xe601c85030072 0x76403a815f18bd 0x19a41398b4a80c7 0x2d9a03ac27d136a)) (q (w 0x57c2f2411583a6 0xc4445b83048233 0x60e0aa8aa48237 0x6860b181550c45) (w 0x9ce3cf8c030fb1 0x107a13fc3cd0a71 0x10c06042ab8892 0x190c526840e8087))))) (q (q (q (q (w 0x2f3c32443fb90d6 0x1d603a81148977 0x1c6208ac42b07f5 0x2d821fdc72508d6) (w 0x11bc3ec45d18916 0x1f7a323cba10e36 0x1f92339c72108de 0x27ca33ec72708de)) (q (w 0x11bc3a0489582d2 0x11b4393446f8a3a 0x155c13f446d8fee 0x230e2a9899684ff) (w 0x106a474c3cd07e9 0x121c306434f869e 0x245e241860c8837 0x11ba497c8810779))) (q (q (w 0x2742237c00f0026 0x24237434f869e 0x255e07b8a2488df 0x5da323c5050c8d) (w 0x48c476485990b2 0x19f24b3c0090026 0x245c21c846f0766 0x11be20d86730c1a)) (q (w 0xebc3678819115d 0x106c48b846f0c1a 0x106c23686470837 0x11b626789968837) (w 0xf941f58a19132d 0x2a92237c3ab02ee 0x47451f44cf82d6 0xf601e841a8c1b)))) (q (q (q (w 0x255220dc1170ec5 0x5a40c94647821a 0x30411a807c8327 0x211436788d680fb) (w 0x8d618c8a7c8183 0x1e4c376891d0f01 0x19ce4f08a848633 0x19f60b181670c41)) (q (w 0xc1246bca6f0905 0x2ab248bc8190f96 0x247617782ed0026 0x6aa4b7cbb51311) (w 0x3d20d5c11d015a 0x215a4c5c133052e 0x165c41e49b5807a 0x1fac23587fc937f))) (q (q (w 0x1cec23549e1906e 0xbc01583f893d3 0x27ae2cb883a805f 0x1ab24f9c89b14dd) (w 0xf460186950112 0x1c6439e8724945b 0x28b41394a3b8e36 0x52c2074273807a)) (q (w 0x22435f4a2d807a 0xf0439e4a3f870e 0x22e431e8a2c94cf 0x29f639d8a2c8c7b) (w 0x1b4461d81bf138d 0x2a1601e87db0d56 0x1b741d181bf142d 0x2b6601e88050d6e)))))) (q (q (q (q (q (w 0x2b6439e8c531761 0x287a542c03d150a 0x82c4374ad981fe 0x21be59a8b851866) (w 0x314436a8ba50e39 0x2b9604c88cc95b7 0x2b9e01e814b13d1 0x183a576c03d0e75)) (q (w 0xd0401e814105ba 0x1fdc5f587268c1f 0x2bde08e8aa895eb 0x160a57dc03d0071) (w 0x2ab258fc03d180a 0x27b41e08975125a 0x146e28d8486925b 0x1162591c673160d))) (q (q (w 0x2c2597c2f905f6 0x2bac23e4b51805e 0x2bae01e83a30116 0xf415d892d1399) (w 0x6a40a98b50925b 0x2a125adc10f034a 0x2a1601e802111fa 0xd042cc81bf15d5)) (q (w 0x30cc5c28b99002a 0x2e2c003800d1706 0x106c5ad8a85056a 0x1404283802104aa) (w 0x11641808259007a 0x19a44fd87bf0782 0x117421285030a02 0x1afa542c51b165e)))) (q (q (q (w 0xf43f58b4d17de 0x1904317825916b7 0x20dc1e08341081a 0x140c280802113f6) (w 0x20343f587fd0a0e 0x146c5978425150a 0x7bc2f94a85807a 0x284c51645f3807a)) (q (w 0x28ea509c9ed0d1a 0x109428189fb0782 0x2d76542851b165e 0x27a63ed89e91009) (w 0x27a25b1c2590d45 0x140c50949e9807a 0x146c597842516ba 0x22443b4a13807a))) (q (q (w 0x96412886af1206 0x19142fb871d0fb6 0x20145ca871d141a 0x146c2128a130b32) (w 0x2e62481c501150a 0xc72509c255056a 0x17ca18ec00501b2 0x2d763c480990416)) (q (w 0x1ab41d181b7142d 0x1c6c3f6842504b2 0x1fb42cc803d0fb2 0x240e542851b1206) (w 0x28fa18ec31d110d 0x19043178259169a 0x109441b89e10682 0xf43fe87eb101a))))) (q (q (q (q (w 0x89c03780b4947f 0x16ec06882c70586 0xcf41ec8625139e 0x283451684790686) (w 0x229434685bd0c96 0xc242eb85db0baa 0x23ec0448a210616 0x1f543af8b4d0d7e)) (q (w 0xf40a587eb1046 0x14e4158831c80df 0x1ba05ac3e507d6 0x20bc12c86bf036e) (w 0x1cb40a58a3f0a12 0x2a14481880d0ffa 0x109428d845d02fa 0x3461dc891680df))) (q (q (w 0x2c7a184c90f0c15 0x90218ec2dd0282 0x16b4010807f057e 0x193c09a88e3155e) (w 0xf0439e840f0f26 0xcbc07b811d07e2 0x121c06883bd10fe 0x17dc01c841b134a)) (q (w 0x27ac4f6868d0b2a 0x28b451d4479807a 0xcbc1f883c10b7b 0x114424380d1077a) (w 0xc74381844d08f2 0x10944f6868d0fca 0x34601e806f13d6 0xfd415f80f70b59)))) (q (q (q (w 0x201c3ca83c1125a 0x1a341a0873d08d6 0xf420d89eb13da 0xf44f580391062) (w 0x11e457a883088f3 0x27ac4f6868d0fca 0x1bc21280d1007a 0x121a068c06f0fee)) (q (w 0xf9458243b98772 0x2c5c284847993f6 0x100434545db81a2 0x43c4e786df0a92) (w 0x103c2068727029a 0xfc451783c1145a 0xc7c43f832f0d72 0x205c4148917076a))) (q (q (w 0xe7440c87e50ea6 0x21ac31889ed0d1a 0x12845a5431f807a 0xf4c141440183c2) (w 0x27ec0f084010943 0x142418f454994de 0x176c2268451090e 0x1bc4f580d1084a)) (q (w 0x14344668020863f 0x1cac09a81a700fe 0xfc41e08a2d081e 0x20b43cc8487065e) (w 0x176c18f868d0a92 0x109401c850913da 0x34403789eb0576 0x2f3c4d3431f807a))))))) (q (q (q (q (q (q (w 0x317c56781db0a93 0x69c0d2802b021e 0x27ec1e0840f026a 0xf44f589ed0d1a) (w 0x28b422c837d0e4e 0x27ec1e083d307ca 0x1a34597845d084a 0x34418f850913da)) (q (w 0x34601e806f13d6 0x346068806f0fed 0x11442518b2b0aed 0x1604243431f889a) (w 0x30943074581932e 0x176e15d88310e06 0x14f4305c0d90d11 0x229c4cb468987ea))) (q (q (w 0x109458b8b9f13f6 0x121a3afc03d0946 0x6743eac0f710fe 0x229e25189969047) (w 0xfac3df84b30aed 0xc4c29682a88967 0xc14184831f0992 0x144425984610553)) (q (w 0x2d4583431f8946 0x1de428a48fb962e 0x2d044d781d89207 0x47407989030a1a) (w 0xad4537887f056e 0x121c18f88fb089a 0x128c03782bb134a 0x188218fc0d10836)))) (q (q (q (w 0xadc62f815314ee 0x106c259845906fa 0x139a496c45d056a 0x1ddc1bd8903182e) (w 0x2d44fd84590a5a 0x2cbc15a892d114e 0x128c03782bb063e 0x12cc583431f81a2)) (q (w 0x1144154490381a2 0x144448182a9889a 0x14d2481c0d10946 0x85a496c577096a) (w 0x1f8c368878701fe 0xf43ed87dd0e32 0x2b9c4184217856e 0x8415882170e4e))) (q (q (w 0xf428f84250a22 0x34403789030a12 0xad42504217863e 0xac4250c5350a6e) (w 0x1d7c16e87029207 0x265e04c80208ebf 0x3cc6088bdd15e5 0xac415b83d30246)) (q (w 0x29bc243868910fe 0x1efc48185550ebe 0x34425182bb0cd2 0x1a260378217063e) (w 0x23ea2c0c4a30b01 0x34410b875f8576 0x2bcc1188c5e91f7 0x14b409180031822))))) (q (q (q (q (w 0xac415b83f107a6 0x29bc243832f10fe 0x1a242c0855511f6 0x344251806f0576) (w 0x28ea118c217063e 0x1c62344c03d14fa 0x273e01e88fb94fa 0x1c442ca81ef1241)) (q (w 0xf4391871d0062 0x26454f86448063 0x844e78031145a 0x1a2427382030a1a) (w 0x229c4fd83c10a5a 0xc141bd836f007a 0x85c1188b2f016a 0x1bc15d8425063e))) (q (q (w 0xaa2018c0d10946 0x176a05ac5110946 0x144401080b50a12 0x201c3f280d1084a) (w 0xf403780310b32 0x4744d78620842f 0x1c9c0d9863c8463 0xf041e980f30462)) (q (w 0xfc407b88c10dbe 0xcbc43f82b70d72 0x1d7c5378487076a 0x85c2c083eb0aaa) (w 0x128c0188599100e 0x1fdc068806f084a 0x1bc41e403180de 0x26fc42140318062)))) (q (q (q (w 0x34601e8a1680df 0x5210bca6b0e49 0x263c38e42318116 0x28cc38042a98fda) (w 0x27b4346803d0e7a 0xcbc187431f807a 0xc5443845db890e 0x11ac0a08702862b)) (q (w 0x1a2601e89ed0d1a 0x1f6c3ec84650de9 0x2ab406c853c8ebf 0x28b410b484387ea) (w 0x26be39d8217807a 0x1a824dfc0ef13e1 0x48426246a185f2 0x190c5198702898b))) (q (q (w 0x21b24e7c03d10d6 0xaec3fd8c1b0b36 0x226c350486d807a 0x113c225891693e3) (w 0x201434487da922f 0xc243344a2f922a 0x1fd45ae87f2947f 0x21ac32185bd0fb2)) (q (w 0xc22dec03d1476 0x29ae01881ff15fe 0x17cc369807f1125 0x1fcc3c4820b110a) (w 0xc7c3fd87ed0fea 0x21ac33c86430ebe 0x1fa242bc03d10ae 0x2d7a53ec7db0b36)))))) (q (q (q (q (q (w 0x954542cb990b36 0x27c421288b310ae 0x140c58188430782 0x29ac2ac84a70a7e) (w 0xaec01885070042 0x12dc4214857807a 0x21ba567c3f113f6 0x26412c825513b6)) (q (w 0x140c2de88ff14fa 0x10944598acf0782 0x845358559094e 0x215c15d80310a0e) (w 0x30ca42bc9f1007a 0x95443c83c10c7a 0x109445989fb11fe 0x3dc28180390ab2))) (q (q (w 0x141c60e8113023e 0x215c0188a6b094e 0x1d7a31ec9f1007a 0xae239dc03d0e76) (w 0x47c3afc393021e 0x156415d841b0726 0x319a42bc03114d6 0xf437a87190362)) (q (w 0x1c94424870090df 0xf443586890b62 0x245415d8a2f10de 0x1a2443687ec8d13) (w 0x27ec07b85110042 0xc7a344c03d07ea 0xf0439d87f7122a 0x109445989150d12)))) (q (q (q (w 0x18f453584a70062 0x28fc421431f90ae 0x1cee3ea8b968d13 0x13d43eac1af0029) (w 0xae41268871001a 0xed41978387132e 0x1c9c39d8487073a 0x85c1a086410c5e)) (q (w 0xf4c3f288310fee 0xbe415d86890782 0xed413d4849807a 0x1c9c39d8487055e) (w 0x21243f288310fee 0x18f442b831f0d42 0x15642ab84a7084a 0x4ca18fc03114d6))) (q (q (w 0xc3c0d28333030a 0x61653182b9021e 0x82c4a1859b1009 0x18f601e82bb0042) (w 0x1cee3fd859b0fd9 0x9142f7868d145a 0x240404c81ef0c7a 0x16f447f890d14fa)) (q (w 0xf428385030042 0xf447d87d88b7b 0xf448a89ae9093 0x16f448a88490fee) (w 0x109434483c1030a 0x114c2ac85570576 0x129c018831f08ae 0x954386455794d6))))) (q (q (q (q (w 0x52c3b845bd8a7a 0xf0439d803d042e 0x47c47f80990b7a 0x141c0108c1d01ee) (w 0xe448a8a7d1606 0x156418f84530aae 0xc42128a6b094e 0x269c3af4217807a)) (q (w 0x106c2868487076a 0x140448b82fd0896 0xbf615d8031042e 0x12c418fc1ef0f29) (w 0x12240ce85d90cae 0xfc442180f7060e 0x122601e82bb07ea 0x28b432285df1045))) (q (q (w 0x2e7c41484890782 0xee44ac87f70e4e 0x109448b82fd0a12 0x85c280850d0042) (w 0x273a17ec03d0062 0x27ec1e087f7122a 0x140417e86a10a12 0x196a17ec217084a)) (q (w 0x74a244c1e1094e 0x152620d81850a92 0x6742abc0990fc9 0x21ac2d887270296) (w 0x3dc2a487f7007a 0x841fa80331086 0x114c28089150576 0xc428682fd0912)))) (q (q (q (w 0x68a2a4c03d042e 0x614443876909be 0x28b439341858912 0xf448a886b0c86) (w 0xf041e981850fee 0xbf422985010a92 0xaec0188217084a 0xee2b5803a830b)) (q (w 0x195416c82d50b55 0x7c40f4849100d6 0x1ae401d84af0956 0x205c3a987030dbe) (w 0x174c2e586571076 0x175c2ec833d0686 0x9ec0ce877505c6 0xc1c3938b9f12b2))) (q (q (w 0xfc407b811f0226 0xf43f2851f07ea 0x21cc157827a8077 0x256451686450bbe) (w 0xec1e0802d0e4e 0x20a422989170772 0x142428089150fee 0x840c280390e5e)) (q (w 0x109410b84d30a1a 0x2b6a016c03d0062 0x2684182403b849e 0x19a41bd84c9096a) (w 0xad45b784f9140e 0x154425185771206 0xb601882bb005a 0x1f7c4878a671029)))))))) (q (q (q (q (q (q (q (w 0xf4c4e188628063 0x1ae0878393034a 0x7fa089c25915b5 0x68e15c81858ab2) (w 0x247429e82a711d9 0xaec01682ef05da 0x7a643e89e2805b 0x178a10bc1351391)) (q (w 0xa9e1f283f1096e 0x2c1a037c9eb00dd 0x2c5c23c845d054e 0x2c5c59142a788ba) (w 0x230a171c2a708ba 0xb8c58384a30966 0xa9e22e82a7162e 0xb8e35a81ef0d45))) (q (q (w 0xbf613c82110e19 0x277a19ec6971635 0x21406743938a42 0xe1c206846b0096) (w 0x11f4325862d0c76 0x1a7401e83410746 0x21639287150e16 0x33e16882fd059d)) (q (w 0x1eac13a89ff0e79 0xf462e42758f3e 0xe2c1e0894c85fb 0x117601e83410e7a) (w 0x1de03980770445 0xfd41fc83c11469 0x4842c94479807a 0x128c4f9412183ee)))) (q (q (q (w 0x1e2c572871c83ef 0x2242244c03d1006 0x299c507449182aa 0x165c28186690f7e) (w 0x1e7c3d587b30f62 0x103a255c02d084a 0x1a4c34685af10ce 0x60c010895913da)) (q (w 0xf0428d88fd04b2 0x140c33487bf141e 0xa9c28384250956 0xecc24344ab807a) (w 0x96444c88c6895f 0xd0425787a30b32 0x1e7c3d587b30042 0x1b42259c03d0f4e))) (q (q (w 0xf438c878712ba 0x1abc56c871c896b 0xf456d878b0daa 0x3dc22e86b6896f) (w 0x21450b84ef0746 0x2b6c349862f096e 0x2b6c4ac84b5007a 0x1f6c2cc87ea88bb)) (q (w 0xe1c47c854e896b 0x1e6c5a686e50682 0x284c2cc88370e5a 0x844ac845d096a) (w 0xadc0be84250306 0x1efc25981f704b2 0xb428385030cd2 0xac401e82a70956))))) (q (q (q (q (w 0x314c466445d8956 0x1db4477878904b2 0x165c28187f30a0e 0x11743d087fd0ff6) (w 0x2f52255c03d005a 0x9643568183189e 0x1efc25787ed0b32 0x12ac15b85030cd2)) (q (w 0x1fc43ec87fd0f42 0xa9c016842508ba 0x5640e9445d807a 0x21ec0ac88248957) (w 0xe4e29083930967 0xb34168815d10f5 0x12ae0ae84aa896f 0x12ca28dc46b1061))) (q (q (w 0x14864ef84b382ba 0x1c9c36f80ff17ed 0x322a4c03d0f2a 0xb4449382130062) (w 0x1bc21284b313be 0xa9c016845d0f5a 0x109403782168ad7 0x85e01e80330782)) (q (w 0x85c2c9c57b05a1 0x144401687ad0006 0x11743fb856b08ba 0x16413c8c5e842f) (w 0x14841688a8d059e 0xbf202cc2b70966 0x94c1688adb026a 0x1c7404c8af3045e)))) (q (q (q (w 0xadc2128801100a 0x2b6c0cc808485fb 0x177c626803d12b2 0xad4611851b0c8a) (w 0x21409a8592810b 0x16400187e505fa 0x2d1c15b817d084a 0x2d43d685110306)) (q (w 0xa9c01682170fee 0x2c44559405988ba 0x109428a8acb0062 0x283c3d683d300de) (w 0x117402c86690f7e 0xc622e87f7005a 0xe4a042c219039d 0x2a3c25185151562))) (q (q (w 0xb4153845d0f5a 0xc602c86690062 0x1664fd8531114d 0x1eb210bc50d0061) (w 0xc417ec02d0a02 0x12ce280803088bb 0x21fc18a8bbf12d5 0x87424389a70572)) (q (w 0x11740188a6f0772 0x146e25982a7042e 0x974348889f0539 0x1e3c3b9840103de) (w 0xc4284851b1022 0xf4259806f042e 0x131425580748a37 0x10040f48a6f0e5e)))))) (q (q (q (q (q (w 0x113428d827d0a12 0x1d622e8031054e 0x103c1e0887d0a71 0x290c21282cf026a) (w 0x45441741e9807a 0xa745c681ef0912 0x1e5401e8691113e 0x4440038a11026a)) (q (w 0x97413c887b0572 0x23f44f6868d03d2 0xf40c18021043a 0x1d428484b3165e) (w 0x85c153845d0062 0xc041818458822b 0x7a401c811483d3 0x1d601e807511fa))) (q (q (w 0x113401684af0f59 0xb3208ac2a70946 0x8dc11784e7163a 0x121c2c08b4106b2) (w 0x45410b84af043a 0x2d4228844d0062 0x2d603a84a3054e 0x317a08ac31f1051)) (q (w 0x15542078135056e 0x27ec45383c107a6 0x166428089ed0d1a 0xb421287b30f46) (w 0x290c22c837d054e 0x1d405a8b2f0a12 0x1a10bc03d0062 0x155416681cf042a)))) (q (q (q (w 0x27ec453805907a6 0x201a02cc21d0a02 0x16410b427d9846 0x14245978075054e) (w 0x16605a81e90062 0x16401885010fed 0x16628387ac8063 0x8404589d7070d)) (q (w 0xee402c803d0d4a 0xd0420686410c5e 0x109434487ab0782 0x22cc225844f0f42) (w 0xc417e803d0f4e 0xfda02cc02d0f3e 0x1d63cf8713183e 0x9d40dd806b0d99))) (q (q (w 0x1e84288802100ea 0x1e8c3d8859b0f56 0x27ea035c03d0dde 0x1eac212806b14ce) (w 0x1ec42cd879f0f42 0x164350802d0f46 0x1cf41e0868880d7 0x11543d8859b0f56)) (q (w 0x1e8c212806b08ae 0xb43cf87a100b2 0x13cc3d640598062 0xbf402c802d0062) (w 0x1ae01e869080b3 0xff4346810317b5 0x27b43008c0b064e 0x4f401e88df138e))))) (q (q (q (q (w 0x1f643f486f50e32 0x1c0a03ac7db0fba 0x27b434687270e72 0x92c44940b5807a) (w 0x7a60758bb70572 0xb3c10c8c0f039d 0x85e1e98531059a 0x85c29e82811565)) (q (w 0x290c5db88bb03d2 0x2384459851101d6 0x68a0f4c03100b2 0x14cc16642178a06) (w 0x8bc268831b162a 0x2c04124888d03b2 0x140c10b889311ce 0x2db2124c03100b2))) (q (q (w 0x19a428a8bb704aa 0x1e1a13ac03111c2 0x2d4418407580ea 0x245428f80750fee) (w 0x2d6129888c80eb 0x9240d1807513b6 0x22cc0f482750a06 0xc402c88e1084a)) (q (w 0x68e4d382b880eb 0x303c16741e98bb6 0x9260ff81230a62 0x7fc19a852d0979) (w 0x92418a848703f2 0xc241fc83d303d2 0xbec18985110a06 0xae20fcc2f90772)))) (q (q (q (w 0x2fe406742498bb6 0x92444d8515049a 0x1a840fc8669176e 0xc402c88e100ea) (w 0xb34297858a80eb 0x2722067c4e509be 0x2edc15c41f9807a 0x139a13ac0cf0493)) (q (w 0x96c0e6821516ea 0x238445983b903d2 0x1d406785010a1a 0xae20f4c03100b2) (w 0x139c10a857911ba 0x102c22d837b06de 0x1d40678bb703d2 0x12da03ac03100b2))) (q (q (w 0x85c18a888d045e 0x922067c8e114c6 0xc403a80cf0cd2 0x8bc4b540cf80b2) (w 0x33a0f4c315111a 0x1d453181e904ea 0x166018805911c2 0x7fa03acb6f18c9)) (q (w 0x154427982b50cb6 0x22ca02cc03100b2 0x166c3d187ad1136 0xf43d887a70072) (w 0xb602c8031005a 0xc401689cb00b1 0xb636780590562 0xb44fd8a431649))))))) (q (q (q (q (q (q (w 0xe64c087e88063 0x16616186090d3d 0x66a067c03d032d 0xf423f4197807a) (w 0x7a601e847a8337 0x6720ccc03d0331 0xf4208419d807a 0x92601e840e842f)) (q (w 0x11da13ac03d08f9 0xf420942a7807a 0xbf601e83868587 0xe2a180c03d0711) (w 0xf434a4309807a 0xc7e01e8910862b 0x27121bdc03d138d 0xf42d64387807a))) (q (q (w 0xe2e01e868a8713 0x27b21fbc03d0b29 0xf44354401807a 0x103601e86928817) (w 0x1802207c03d13f1 0xf40244411807a 0x8601e80208093 0x28aa209c03d10b5)) (q (w 0xf45194451807a 0x117601e885e88b3 0x27d223bc03d12c1 0xf444e447b807a) (w 0x11fe01e868e88fb 0x27da244c03d0d0d 0xf42c144ab807a 0x12de01e84d48967)))) (q (q (q (w 0x97a25ec03d12f1 0xf45f2425f807a 0x134601e8bae898b 0x302a26ac03d1199) (w 0xf43be44df807a 0x146e01e8a1e89cb 0x312a290c03d1881 0xf44e9452d807a)) (q (w 0x14ce01e85c68a5f 0x2f22271c03d09c5 0xf45e3456b807a 0x160e01e8c268b03) (w 0x8e2265c03d0995 0xf45504239807a 0xd4601e83508b27 0xe922cac03d18cd))) (q (q (w 0xf44f743a5807a 0x16b601e85dc8b57 0x300a01ac03d0069 0xf45fb45bd807a) (w 0x171e603840a807b 0x166441c84f31081 0xc64c480308b97 0x9542e9c2b50bd9)) (q (w 0x128c36786808bb7 0xbdc4c186728bbb 0x17762ed85dd05f6 0xbec17984a3095d) (w 0x178e3678988895f 0x12bc282802d0946 0x178a257c5db0bba 0x147c27984a31492))))) (q (q (q (q (w 0x28144e845db895e 0x1a0424082ff0a32 0x231428085050946 0x22fc4be45198bb6) (w 0x175c34682488bb7 0x33c45c8ba28bbb 0x18065fc8c008bc7 0x65a304c2b51181)) (q (w 0x1cc0c4462d8112 0x196e21e8a1a8c77 0x19ce1ff84050c49 0x6a408e81170c3d) (w 0x82c23e4681955e 0x1444010447d8682 0x1a261ec82e48d0f 0x1a2e1cf842904e9))) (q (q (w 0x16a2347c13b0331 0x31430d469181f2 0x26c30f40c587c2 0x43c370409f813e) (w 0x2f3c35d81bf07c3 0x434084861e8d27 0x1aec04f86808213 0x1a4c08486e1037e)) (q (w 0x6ec1f04109822e 0x17b2084c1090e0a 0x1a4e12983e18566 0x6d40db86bb0dc2) (w 0x1aea084c1090e52 0x1a7e0db86958d26 0x1a8608481a50e52 0x21dc41585091065)))) (q (q (q (w 0x166c1fb85f709aa 0xabc15b8797107e 0x187c3d780ab0ef6 0x17403f815102aa) (w 0x6f434a470b8352 0x1a7c394870b0e0a 0x6a234ac1090d42 0x27e0d28151013e)) (q (w 0x6ec39486bb0e0a 0x1a5437081b5037e 0x2fc0c741098212 0x1a7e09a819c8d2b) (w 0x674350c5df07ed 0x1c561588afa8e17 0x207424189f31071 0x42608488090f9e))) (q (q (w 0x20e2397cbf11081 0x6e435d873984b2 0x42637081090e0a 0x426084825507c1) (w 0x34e24180d30265 0x1f9a084c1091071 0x1434010475f8a16 0x1dc6105840e8edb)) (q (w 0x172e2cd85cb107d 0x151a1acc36f06b1 0x190c235477595a6 0x7bc133866c8efb) (w 0x8b411482c48cdb 0x200613382a28fe3 0x11aa408c0f50265 0x226c5284823884a)))))) (q (q (q (q (q (w 0x212628087c6904b 0x288242bc43d0059 0x66242dc2fd11f2 0x13543c0485f810e) (w 0x1e82433cbc30f52 0xc72265c4cb0bc6 0x241c200431d885e 0x11ee09e847a8bc7)) (q (w 0x10321a9c3530845 0x2eec545486b9332 0x226c46b486d82aa 0x21c621581e890df) (w 0x204207ac3ed01e9 0x198420643ed85f6 0x21e607082869023 0x8ce3ba823316f1))) (q (q (w 0x8bc11b8a070ee9 0x7742ae8b1290ff 0x2276318840a9133 0x3a2435c34110d5) (w 0x3a60cc8197020a 0x1d2616787490599 0x9e40ee88c38a02 0x23361a082c2918f)) (q (w 0x186a46fc9890905 0x283406583d9009e 0x7432184df08b2 0x104420585b10332) (w 0x3441bd83270276 0xf66044885a803b 0x34222cc141042d 0x11fa26fc599086a)))) (q (q (q (w 0xedc4c4485b8a82 0x23be4eb880691cf 0x1f944bd834107b1 0x18821ecc6b91062) (w 0xd20acc15902ba 0x204426e403580de 0x23ee15986009023 0x23fe3fb814b0f59)) (q (w 0x103a481ca0107ed 0x293c23d490784ce 0x20e4257883e921f 0xdb453f49118b2e) (w 0x5b43a6835a86db 0x3fc2de474d8016 0x253614c85ec922f 0x5541688927182d))) (q (q (w 0x138e04384e292bb 0xb424b0c4530909 0xa4c60b496b82aa 0x260604c830892f3) (w 0x108a4c1c087063d 0xf5a4a0c4211282 0x2ca438e499787ce 0xf447c89809333)) (q (w 0x26864bd880691f3 0x1a3a375c6eb0edd 0x1a84439476f8d42 0x1abc56d898290e7) (w 0x166c3d149a78322 0x12d231ec9430c7a 0x7fa25aca7d09e6 0x1f2c45849438aa2))))) (q (q (q (q (w 0x1f9403789151032 0x1d8238ac2b10e2a 0x21024d7cb5f0b2e 0x23f457d49119222) (w 0x1abc2cd86bc9387 0x9541568a84938b 0x4ec27149c789e6 0x2726282871489c7)) (q (w 0x2e2a4e5c02d0b1d 0x272438a8255055a 0x27262cb87e88e2b 0x151a4e7c2ad135d) (w 0x59c0d049d383ba 0x14d62a885348343 0x164a463c507118d 0x166443845938b32))) (q (q (w 0xd3e482834e90e3 0x2522307c42f0c1d 0x1b3c4fd43038606 0x25262518a0a920b) (w 0x46a1d2c1910749 0xbec521411b85d2 0xfb619b83ec85d3 0x18a2d5c5990b55)) (q (w 0x128c236406383ba 0xc6367803088db 0xba24ebc60900dd 0x165c42d42e985ee) (w 0x8ce0ee823285ef 0x1a2b5c5670ad5 0xacc60b485b8566 0x17c01781d893c7)))) (q (q (q (w 0x197c12249eb9406 0x50437c44db89b6 0x2bec4e3891493db 0x9544d749c39386) (w 0x2bec21e806f055a 0x271e4e184831386 0x27be3fd85970ff9 0x310a4f8c2590cc9)) (q (w 0x1c544ee808b055a 0x141c01049f593e2 0x27d612a89f493ef 0x22c15687790041) (w 0x1c544f889f50d72 0x9544e78afa8ef3 0x27c64708b6c939f 0x17bc242868d1045))) (q (q (w 0x208e23e8877073a 0x2aec2808141170a 0xab461984f513e2 0x1de44e389c3139e) (w 0x273e38a825513ba 0x27743bc88230e29 0x271c4e182ad1866 0x26bc57d49f584aa)) (q (w 0x27ee02a8c5e93f3 0x69c0d2802b0162 0x52c56282af13fa 0x14045c289f5026a) (w 0x96438a837f1576 0xab461989dd0476 0xabe12a89c7139e 0xab415789f113f1))))))))) (q (q (q (q (q (q (q (q (w 0x273e46082af84aa 0x60411b8b790069 0xab415781df182e 0x22d201ac2ad139e) (w 0x272c5a440b7816e 0x840e6847d1062 0xab43d688c1049a 0x19943fb806f11de)) (q (w 0x1de4157803515f6 0xdfc4e18471138e 0x1aba01ac2b10e2a 0x9340f14181927e) (w 0x1fb418e86f8855b 0xdea157c80d0f46 0x14e2158c413099a 0x154c49644cd8c16))) (q (q (w 0x30e44f386d48ccb 0x1b4c07f87888e2b 0x1b5407f83888ef3 0x63a496c78b0e3a) (w 0x5d60bd817500ae 0x1c643ec814b0f3d 0x23360a588cc831f 0x1e2c36a89170f45)) (q (w 0x14f248bc71d0fda 0x6624e1c3d30502 0x266406846a18d42 0x1ff659987fc9333) (w 0x271e0da80ff0629 0x161200ec42d0039 0x266438e414d829a 0x266621587ea8b0b)))) (q (q (q (w 0x38a2abc5570e4d 0x5d40c540e38216 0x26664cc87d882eb 0x4624e5c2b315b5) (w 0x74c29e411986aa 0xfd420f8aa901ae 0x21841e7803306ae 0x66c1d0843090c3)) (q (w 0x2dec1fa443183d2 0xed424349cf8066 0x27761598b34876b 0x1c844f3c88f0061) (w 0x188a4fac727007e 0x3c00987170faa 0x6bc37e47d58012 0x1f5445887210d66))) (q (q (w 0xed637983b48e43 0x2b1462181af09e9 0x93c13d824d0566 0xb453449f988a6) (w 0x27f60ef88b3087a 0x114c3ea872104b6 0x124c459472193f2 0x77c50386cf14e2)) (q (w 0x120c21e844b046e 0x77c3678a5c8927 0x22c24fcc487087a 0x77c4fc802d0d9e) (w 0xbf24fcc483087a 0x2e7c3774a018682 0x1bcc459413d827a 0x22ca501c4530dfa))))) (q (q (q (q (w 0x1ae2502c7a70f3a 0x1e82505c25304aa 0xae209ecb8f027a 0x283e01a81dd0926) (w 0x22ca2eec5dd019d 0x82c2724a118992 0x20c4477847c9427 0xae223ec7f70f5a)) (q (w 0x304c3c44a17806a 0x28ae14c858c943f 0x2922517c9870059 0x9e460b4a338a3e) (w 0x135a51ac2cf05a2 0x1dba1b4c36106d2 0x276c3818727010e 0x29923b7c27d0166))) (q (q (w 0x166423f4a3f88aa 0x1eac24587a888ff 0x292658587929487 0x312527c20b10c9) (w 0xc2c30d4a518656 0xf141e18b6100a2 0x11ac18483690642 0xd04500873d0916)) (q (w 0x190c20686610c5e 0x220c27240518816 0x6fc209430b8956 0x2eec4f243218746) (w 0x21c393436982ae 0xfa409943c58d72 0x166c2cc8c148267 0x237e1dc88de8c37)))) (q (q (q (w 0x178a52ec5b70c45 0xb445564a658782 0x4d44484a67879e 0x1dac0df801494d3) (w 0xfd2535c117023a 0x13361e68553099a 0xecc1db83cd1209 0x1f8c04586b6876f)) (q (w 0x45c0b481d28aa7 0xf3c22f89c1023a 0xc1433283f094fb 0x238c05588aa8ccb) (w 0x2d843a740ab834e 0x3420e5c1c70396 0x302253fc5990856 0x2a8601a83e10566))) (q (q (w 0x239e24188e7090d 0x69c08e81670c3d 0xbc30f4ab38352 0x2acc0d28167159f) (w 0x295430f4ad9928e 0x2acc56c819f0056 0x95c30f4ab3928e 0xa1a30fc60d179e)) (q (w 0x2b661498035128e 0x1e5a572c293050d 0x20e2573c0350a5e 0x2bce37083e104aa) (w 0x1aec043810915ce 0x2b64394825d0ef6 0x2b9e12985ec95b3 0x2b6257ac60707ed)))))) (q (q (q (q (q (w 0xd4572827715ce 0x230e42988c284ef 0x165c1fb4ad984ee 0x20fc41c8ad91082) (w 0x42442f4ad98bbe 0x1dec56c86930d76 0xb2e4f182ca8d27 0x1a4c56cc135059d)) (q (w 0x15ec166469384ee 0x22440b38aa104ee 0x1a4e15b86930e52 0x61a550c2b5182d) (w 0x2b642084187852e 0xd43cb80ff04ee 0x1b8455987290212 0x230c48846938d26))) (q (q (w 0x20e434985cb1012 0x25342c6427784ee 0x230e12a84530d27 0x1f9c12c85ff1045) (w 0x230c38281410a0a 0x1ebc2e588091222 0x140441948238ff2 0x20e413b877b1046)) (q (w 0x1fc4329848e9047 0x103c13281c90b4e 0x20439481a7026a 0x7b40f3807f010e) (w 0x1d5c2688a4f0482 0xd43cb881b0f9a 0xfdc2d985f70416 0x1ca2247c40d0cc2)))) (q (q (q (w 0x194e09a814b034e 0x2d8404887f11275 0x99428787e710d6 0x1fc1458653081e) (w 0x17b40f681e71056 0x94c2688a4f0482 0xd43cb848f0d76 0x17dc3d7820b0ff2)) (q (w 0x103433083f70b66 0x21c084887284cb 0x103e35d87f90e52 0x90412188830711) (w 0x2b3a247c3f70bee 0x6940d4815102a6 0x206c3e6848f01ee 0x54620780350f2e))) (q (q (w 0x103c0a8807f0d01 0x1dec13b88230f5e 0x194e285883282a3 0x1dec13b882304ca) (w 0x123c07b8a288d03 0x103c0a886810bfe 0xd43cb881b0f9a 0x1dec13b88230f5e)) (q (w 0x79c145893082a3 0x17b4104820503da 0x1d5c12982410486 0xd43cb881b0f9a) (w 0x1740bc807f0186 0x17dc07b81a50352 0xa820f6c7af07ee 0x1e5c1fb86070616))))) (q (q (q (q (w 0x103e3e6881b006a 0x7b420782dd0e5d 0x1c140a087cf103a 0x263a0f6c7f90f5e) (w 0x7b4394840f8212 0x102c2d887f90f5e 0x103c04f872883db 0x187c394409f81ee)) (q (w 0x206c3e6848f0132 0x16c404f80350f2e 0x1fe43d781ed0816 0x99441981510ebe) (w 0x27e41182770ef6 0x20aa0a8c6530fcd 0x82c41c88650a06 0x1e5c1fb85f702a2))) (q (q (w 0x9dc3d7877b006a 0x1a220f6c82302a3 0x1314232837b0742 0x1a2c321881b085a) (w 0x1a4a132c40b0c9a 0x10ac419884106be 0x17fc0688a01084a 0x18c41bf861f1712)) (q (w 0x123a1afc1090816 0x119413283810196 0x1c142168451098a 0x206c3e6810906be) (w 0x102c32180350f2e 0x9dc20787ae84cb 0x7b420585b10ff2 0x1ca21afc8230ef6)))) (q (q (q (w 0x20240f6835f04ca 0x1dec3fc8823013e 0xf8204fc2770f5e 0x55c44841ed916a) (w 0x7b442084350e0a 0x17b20f6c425013e 0x1f3c1b482b500c6 0x210445a85d280c7)) (q (w 0x23d4031870509be 0x7b43708407107e 0x4240688413084a 0x2e22031c5cb013e) (w 0x18e1bf80630e72 0x172c01a89c70f2d 0x18c3948af30132 0x239c41c40638ef6))) (q (q (w 0x18c404881d0f9e 0x5a44694063813e 0x4260318150813f 0x172c40488b11221) (w 0x1f9c3e7881d0212 0xe84312406380c6 0x19cc1bd8413084e 0x426205864d0d16)) (q (w 0x51420880cb0585 0x274a065c40b0c86 0x19ca0a8c211006a 0x94441c41ed8d22) (w 0x15f4293406380c6 0x9de0d9862c84cb 0x12221afc9fb034d 0xb424143e185ba))))))) (q (q (q (q (q (q (w 0x120c44d8030881f 0xf9429c44c58db2 0x223c262457d87d6 0xe1644e8384898b) (w 0x13122e5c5010db9 0x284447b44c58a06 0x131436f45d397c2 0x17b656989f0898b)) (q (w 0xb22ffcaa1141e 0x196c1de461f92de 0x19a21bac375125e 0x154403a84a109f2) (w 0x128615a80350ba6 0x174e243846f0905 0x19842c584e912e5 0x236a320c46b0c82))) (q (q (w 0x1b1a329c4270852 0x196e5e7860d04ae 0x97a339c4490319 0x2ad403146818416) (w 0x1b8c27986de8d13 0xa6461b46918b36 0x1aee224858d0d27 0x1b5432d86930d85)) (q (w 0x36413c88868d27 0xd41e783f50a72 0xfd407b83888dc3 0x299458d470587a2) (w 0x18c36682670e0a 0x299419e47058d96 0x1c140b082cf04ba 0x196c37080630a82)))) (q (q (q (w 0x1b8c36a86e50b32 0x196c36186bb006a 0x30dc15a86930daa 0x1a4e36a865b0d86) (w 0xf04264859f0dc5 0x1b6c24b84230bca 0xc040f281ef060e 0x181c318866f0546)) (q (w 0xfdc205806b04ce 0x18c16885990d9a 0x19cc4c383a30dca 0x18436880f70d92) (w 0x17c0d288e300aa 0x55c363807f0152 0x1a641b488f513ca 0x1b5436c869315b6))) (q (q (w 0x1b1a0f2c0350d96 0x2e742db860d11ea 0x79636a81e51872 0x1b7a24bc2590dbd) (w 0x1a4437245e58a02 0x16cc20086830ce7 0x1b7423586450d1a 0x1b2c133842d0bca)) (q (w 0x1b3409a8573006a 0x26c0d3806302ce 0x166433945738daa 0x2ab458186de8bcb) (w 0x4d401a81f90782 0x15cc36381a702ce 0x1b54369842d0bca 0x15ce30686c70136))))) (q (q (q (q (w 0x1b7c22883410b95 0x1b340d480a50da2 0x10b42b98947022e 0x1b542f286c11872) (w 0x1b52228c1e50da6 0x2df45894573898a 0x1a8c04487868b97 0x17962f286d48c8b)) (q (w 0x77401a887f0571 0x68e01a81a28ce7 0x66a341c37b1259 0x13cc61246918b36) (w 0x279a31ec0210c7a 0x140c24189f31632 0x20543e384f311ce 0x1a4e418861b100a))) (q (q (w 0x201440a87c71049 0x2ce235dc8310c36 0x20dc2cb883504aa 0x197235dc8310d76) (w 0x8ec31e87a30b32 0x1eb231ec6bb0416 0x82c3d3879d104a 0x27e44f8465d8d76)) (q (w 0xb343ba82790d77 0x197610180350cba 0x1b0e3eb85970fa5 0x1faa364c1e1135d) (w 0x140c01846e19392 0x1c12394c4a30e0b 0x120c44d87290d92 0x1c1632e8255111e)))) (q (q (q (w 0x187c497825313ad 0x269424184a308de 0x128e03786cf090e 0x128a397c0350f29) (w 0x1d8232ec65d0e0a 0xad42cccb990b32 0x23f2382c25509e6 0x17b612a87050bda)) (q (w 0x245444c89430a8d 0x197431e85ed04fa 0x1b522f6c203006a 0x186c402463d856e) (w 0x219442584ac8c37 0x2ea449488648cbb 0xd41498b3b0a06 0x1c1612a825d0bda))) (q (q (w 0x1ce63cd85970f31 0x9f23abc0ff0989 0x2d5444344a38946 0x128a305c0350c16) (w 0xad414244a38e0a 0x1c0c0d784e2850b 0x3544608bdd1416 0x1c9c443829301ba)) (q (w 0x1c142f680350f5a 0xae44fc888c81ab 0x21e419e44e3806a 0xa542718943056e) (w 0x1c1401a80d503fe 0x1aec30540d58946 0x35625180d50526 0x151c2b1800b0af5)))))) (q (q (q (q (q (w 0x250c01a81ff1132 0x35448a8943050a 0x128c382823b006a 0xa1601a873881ab) (w 0x1ec219ec5050969 0x23f2251c7a30b36 0x9542cc44b5856a 0x3fc18f44b5896a)) (q (w 0x18a18fc5e515b6 0x14143c344e39596 0x20bc2cb882c8b33 0x179615a8ba88b37) (w 0x2cea305c50304aa 0xd430581ef056a 0x2e2c5b08c328c17 0x122c2828519056a))) (q (q (w 0x8fc2f78975095e 0x140c30586930bca 0x12be2f684b504aa 0x146641b85971069) (w 0x122c2cbc40f00c5 0x18a2f2c40916c2 0x239c4f7453d8a7a 0x25d428286e10bca)) (q (w 0x12d42cd88650bde 0x1b2414286c30bda 0x140c257851904aa 0x209428287b6850b) (w 0x14143ef44af850a 0x214c3a444af895e 0xcf6257833c896b 0x12be1a08ab50e75)))) (q (q (q (w 0x122c122865f09b1 0x12bc031451983de 0x24340f7851909b6 0xcf406a85ed0cd2) (w 0x13cc01a89010c36 0x2712257c503050a 0x128a26dc08b04b2 0x162c29f87490cda)) (q (w 0x8ec281890d0916 0xd4480861b01aa 0x2a1452380630bda 0x136c25784e904aa) (w 0x128e14284f3067a 0x128c28b88570b1d 0x12be142833d06fe 0xb343ce81410c81))) (q (q (w 0x1f1c3dc86f30446 0xa1406a823b001e 0x10942c38825067a 0x13ec1bb8961090a) (w 0x290414284a3094a 0xcf6251828506ee 0x29e42c587690ac1 0xcf4257828509e6)) (q (w 0x211c35b42858946 0xdde45082cc867b 0xd41428abf0f29 0x1c0a242c5ed0482) (w 0x282409d87f70556 0xf0424283c90e4e 0x99c1638529026a 0x1e544a180630f5a))))) (q (q (q (q (w 0x14fc01a861b122a 0x24dc452828503fe 0xddc2f682410bde 0x18a163c23b01aa) (w 0x11f43f243c99286 0x22d448e843d1162 0xa1401a88c1016e 0x78c5a040b788e2)) (q (w 0x2dc2ad84870926 0x7fc1bb82c70532 0xa1406a823b11c2 0xb1e14289d6816f) (w 0xfac4a481770c3d 0x129c2ba84870906 0x2dc13e806f0f96 0x21141ba447d850a))) (q (q (w 0xc0418384870906 0xd041bf88ef0fee 0x20c4611827d00de 0x23bc17e4301850a) (w 0xc061428c230602 0x18c242c92b0f59 0x19a4414853703de 0x11f418087e50a1e)) (q (w 0xb1c1178253059a 0x17c42fa889f0c62 0x1cbc06a85ed0482 0x1f9205bc285016e) (w 0x157c045891d1462 0x94c0e686b914f2 0x2dc01a81dd03fe 0x35448a837711c2)))) (q (q (q (w 0xb1e142806f0476 0xb1c58982991181 0x22c2163c28500de 0x2645c5830191c2) (w 0xa1444c81e3158a 0xa144eb82c7016e 0x23cc2da806283c7 0x27c455d8a7516de)) (q (w 0x4d407b89d71132 0xd40f181a70352 0x1fc14280d50bda 0x1ae20f1c2c7016e) (w 0x174c3f2808b04a6 0xb1c05b82850f96 0x1eb20f1c1e303be 0x15dc29f866d06ee))) (q (q (w 0x18c245865d097e 0x143c334882911e6 0xcc435c808b0fca 0x186c3ca827d1132) (w 0xd405b82c703c6 0xa1406a85ed0476 0x356249825a816f 0x78e0f081df1181)) (q (w 0xa164d98179034d 0xb1e17682f31209 0xc430f8335123d 0x120c243850b05d2) (w 0x1b3c05b81e30a12 0x2fc411d80d485d3 0xba447082e90d9e 0x260a06ac0b70a02)))))))) (q (q (q (q (q (q (q (w 0x1ba174c0ff0366 0xcd605b80d50a02 0x121a23ec501016d 0x77422584939682) (w 0x120c19a823b03c2 0x1f2a19ac47d0f96 0xae2251c4d31092 0x35606a8035066a)) (q (w 0x96c0e689fd0b1d 0x1bc5f888b10476 0x11f405b84a303c6 0x18a037c0d5056e) (w 0x256418f40d59116 0xc7e016858883c7 0x9f405b84f70c11 0x182219ac06f08fa))) (q (q (w 0x3cc5ee44a388fa 0x2c032845b056e 0x156c09c835906de 0x77427c822f0b1e) (w 0x142c19a831f0946 0x11f403780b704fa 0x26340f1872681e7 0xcc05881d9056e)) (q (w 0x8bc09c841506ae 0x281c2ae83310c12 0x7bc19a858b0b1e 0x3cc284850b1052) (w 0x1f2c01a87950476 0x2dc037847d04fa 0x2dc280891481e7 0x7fa037c06f01e6)))) (q (q (q (w 0x934460850d0532 0x2de037802104a2 0x27da079c5130041 0x2d2c031413980de) (w 0x9f629b806283c7 0x4e405b824d13ad 0x2c32037c06f0042 0x2de01a8787167a)) (q (w 0x103a09cc76300c5 0x18c18fc3b111be 0xc7e367831e8663 0xcd603780990d41) (w 0x2b121abc1bf0d8d 0x243c381417f82fe 0x20f436f87f70f2a 0x111c54b43598e4e))) (q (q (w 0x25940d3440f86aa 0x30cc1298c52882b 0xd444982b888fb 0x2b4435244a380fe) (w 0x2562252c79f0116 0x27c4129887f0946 0x1d02251c035094a 0x58c0b38a570462)) (q (w 0xd42a3807f146a 0x10bc57682168463 0xd0416881a1026a 0x2e2c0038761170a) (w 0x2be423e823104a6 0x310a118c06f182e 0x1f7c23ec08b189a 0x240a118c23103be))))) (q (q (q (q (w 0x1bc4838267047a 0x11f623e8b8a894b 0x256415d84a30461 0x2e32118c47d04a6) (w 0x8c223ec2e30116 0x26ec3b844a383ba 0x82c26881e70392 0x1adc25186a50393)) (q (w 0x24404b86b10d4e 0x2564112807f0116 0x1bc0ee80b704a6 0x1fc0e4879e8123) (w 0x1f8c3ee87b512b2 0x1bc35580810106 0x94c11280910462 0xa82040c1dd016e))) (q (q (w 0x11f40d480f715ea 0x2044ac807f0a12 0xd412981dd016e 0x25c41bd408180de) (w 0x20e03784070716 0x18a048c3cf00c5 0x1554031409784f2 0x7262ac8062816f)) (q (w 0x18a0f3c53900c5 0x147c2b042258a76 0x9e643d80628463 0xf5a143c51f050d) (w 0x1bc0cd43cf8a3e 0x7a603781e88337 0x15ba1ebc55100c5 0x1bc2b844a380de)))) (q (q (q (w 0x12be037856c894f 0x18a1e6c3cd00c5 0xf4c03143d587aa 0x136e298806287a7) (w 0xa9a13ac06f04e9 0xa0403142a780de 0xc5603783148503 0x125227cc98700c5)) (q (w 0x1bc2a144958a3e 0x145e28f891e89f7 0xe221bdc06f06f5 0x1bc4ec438980de) (w 0x14a603788a28a33 0x29c2298c75d00c5 0x1bc4da45378a3e 0xe2e037838a8a73))) (q (q (w 0x1aa1fbc06f07ed 0x1bc200406b80de 0x102e037840a8803 0x1cf2206c06f0819) (w 0x1efc031453b80de 0x15463e080628a87 0x122208c06f0821 0x1cc4031404980de)) (q (w 0x156628f8a3c8aab 0x286a2adc51f1101 0x147c335455d8a3e 0x15864db80628abf) (w 0x18a2b6cab900c5 0x1bc209456f956e 0x15c654780628827 0x105a278c4f100c5)))))) (q (q (q (q (q (w 0x1bc22e44178a3e 0x15d6546806288bb 0x18a23bc06f08ed 0x2b7c031457791e6) (w 0x162628f8afc8b0f 0x18a073c0e700c5 0x1bc068458b92ee 0x11a6037846881a3)) (q (w 0x20822cdc51f16e5 0x281c03145b58a3e 0x17965e280628ba7 0x18a2f6caad00c5) (w 0x1bc25545ef9702 0x1bc25980628957 0x117e22f80628967 0x12f225bc06f096d))) (q (q (w 0x2f8403144bd80de 0x97e037825e8be3 0x1352268c06f09a1 0x1bc27744d580de) (w 0x139603784e489df 0x148228dc06f0a35 0x1bc296452180de 0x14ce03785328a5b)) (q (w 0x12e22b5c51f0ad5 0x1bc2c144b98a3e 0x17d628f8b488b07 0x18a304cac900c5) (w 0x1bc1a8460b9556 0x1b628f806c86a3 0x16b22cac06f0b29 0x9fc03145ad80de)))) (q (q (q (w 0x16f603785bc84ff 0x2baa30dc86300c5 0xb4031464180de 0x4860908062805b) (w 0x17ca1c9c39300c5 0x210c03145f380de 0x30606080628cbb 0x28ea0fcc06f03f1)) (q (w 0x2474031465f80de 0x106e20d80628cd7 0xc76031806f0639 0x11b2139c06f04e5) (w 0x277c031446d8a3e 0xe628f80388cdb 0x1dd2345c06f0d15 0x147c2a346938a3e))) (q (q (w 0x1a8603788668a8f 0x18a29ac53500c5 0x147c2b146a791ee 0x1aae03789068ac7) (w 0x171a119c51f0465 0x1bc40845c780de 0x1aee46380628d63 0x1c2a00ec06f0039)) (q (w 0xabc03146c380de 0x1bc15842af80de 0x178e03785e28563 0x274a363c51f132d) (w 0x1d403146c98a3e 0x1b86430806280eb 0x18a382ca2f00c5 0x28d4031470b948a))))) (q (q (q (q (w 0x1ce603787708e63 0x10c239dc06f10e5 0x1bc2c2443180de 0x1cf603789168b0b) (w 0x18a3aec9c300c5 0x168c031475f947e 0x1d8e0378a128b47 0x27a2185c06f0615)) (q (w 0x1bc028477180de 0x1996332806280a3 0x18a084c06f0211 0x133403143b7876e) (w 0x1dd64748062899b 0x18a247c06f091d 0x1bc190477b90b2 0x1e5e53e80628643))) (q (q (w 0x18a3d3ca6700c5 0x1bc06546338c66 0x54628f81508197 0xe122bec57d00c5) (w 0x187c031438580de 0xdd628f83748c3f 0x1a02250c4a100c5 0x147c2e5468180de)) (q (w 0x1be03786828b97 0x18a25ac51f0969 0xc7c0314185830a 0xa8c44f806a80c7) (w 0x147e5ab83ce863f 0xfd4341c3c103f1 0x15d404282d08f5f 0x29c4a386208aeb)))) (q (q (q (w 0x29e2838b0f034e 0x1df6217877d0815 0x199c01a8c170a8d 0x1ed41288a888f6b) (w 0x68409a877d1152 0x1d04286864f11d6 0x58c58781670a26 0x17940ed47b5814e)) (q (w 0xab40e981850ae2 0x58c0b387b50a0e 0xab6587850d014e 0x59c15680851585) (w 0x29e58780a702c6 0x232a156c09106b5 0x12dc16247b595e2 0xb160a0842f05ba))) (q (q (w 0x7d225bc2670711 0x1ea20fac40d0916 0x2c9a3dfc7ab08ba 0x1f0639187251212) (w 0x1f3640584650e0d 0x1eac3d484ad0f01 0x1f4e30689248f9f 0x232a3ebc2670e71)) (q (w 0x1f9e12b8bcf0c1a 0x6d40df87110d46 0x202620b83f48ff3 0x2a52408c5030f29) (w 0x1e2a40ac6a304a6 0x298c45986ed0376 0x1bb240dc7850f1e 0x6ec38886a30fce))))))) (q (q (q (q (q (w 0x1a8a40ec1b5037e 0x114c37681b90772 0x1b2c40d881d0f16 0x2a5412a87949037) (w 0x2cf240dc81b103b 0x2a52410c81b1456 0x1e2a411c6cb116a 0x206c41181bf0906)) (q (w 0x1a8a40dc8210d46 0x2a5437681bd04a6 0x1bb43c581bb0d96 0x208e12c87949043) (w 0x1a8c0dc88930d95 0x2082415c6ed1046 0x34c448482d890e 0x20b405d82b3021e))) (q (q (w 0x1a8c0dc86cb1056 0x2ee41086ed1046 0x6b436581af1029 0x2ee05d87110dda) (w 0x2f4a40ac25d03cd 0x235a410c7850f1e 0xb2411c4870ab6 0x208c241843f129e)) (q (w 0x206c05d878f0f0a 0x1e2a411c81d0572 0x2ec41187f98ff2 0x1572411c81d0d96) (w 0x120c2438a6f087e 0x20ae05d87850f1e 0x1e2c416c407070d 0x1e6c15a87991056)))) (q (q (q (w 0x208c40e86cb1036 0x1b2c3fc80ba9057 0x1f9c05d47f9903a 0x20ac3c285868fcf) (w 0x124c41182990526 0xde43f3807b089a 0x2ec3c2878f052e 0x1ee3fc882303ba)) (q (w 0x6cc35188210ff1 0x2074365807b0e22 0x253c241407b8176 0xa5e2ef83f68177) (w 0xeac21f855d0059 0x1e3c3c2848314de 0x10fc0164379890e 0x1352249c4830757))) (q (q (w 0x1fc26a45878116 0x1fe604384d48fcf 0x1fb23e6c7cd0ff5 0x1140a7481d93da) (w 0xa7c011829c9043 0x1e2439d87108047 0xacc00848238f02 0x95412c8adb11c2)) (q (w 0x20ce159800c9057 0x216c3de81b70029 0x20cc12a882b04b2 0x44a415c11304aa) (w 0x44e470882b13ba 0x14fc1c48a730bc5 0xd440d826703fe 0x143c04045e38226))))) (q (q (q (q (w 0x1e45278723158a 0xfdc2fb8b2d0042 0x206c38985e3030a 0x1e63928113006a) (w 0x1b240ae84db139d 0x2cb460b82d106ee 0x1e40ff8299158a 0x1e647080350226)) (q (w 0x11241bbc50b0059 0x93c4e58b2c8bc7 0x7bc495470f8e1e 0x20e61fb86071057) (w 0x20e439183130a6d 0x20fe3898717060a 0x1a4c60b84e10ed1 0x1e42f1870f107e))) (q (q (w 0x115447080351036 0x1b0a03cc4570892 0xec0108457894a 0x11243f687a30296) (w 0x1bf201dc19108a6 0xed22f1c6d9035a 0x112c2f184c5035a 0x6b60c8827b0e2a)) (q (w 0x1da414c84e103fd 0xec33986931732 0x206c08980ff036a 0x6440d68453006a) (w 0x6b422981130dbe 0x11c1f8403b8322 0x44e3aa8388808f 0x199c4ae88ab04ce)))) (q (q (w 0x95c1e78bcf0c1a 0x1ef20d6c44908aa 0x295c0d4829994d6 0xfd458a8298876b) (w 0x95c1e78453076a 0x206c0d6844908aa 0x61c1af41ad806a 0x6b40a98aaf00aa)) (w 0x114c01d807904ae 0x6b608b895a80f3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(14,2028481148238286038349670804348957),(16,1425454),(17,93702598165046504173453352),(22,121510666289266),(23,1171591),(24,8486529218331325087944),(25,1720455),(26,183),(27,7637699726526800527495),(28,9298276019114752237646),(29,9335047880385283498015),(30,10551893420373096783894),(31,15503441950),(33,7674750842310646415500),(35,7748569343253120401548),(36,940939013525403965817992208413),(40,19109822912281631034617071769791774734),(41,129660024460957366941220875),(44,309521584070553912365539541018),(49,125359426248818),(53,420),(54,916151800548483178192161366066),(55,554652149554498553801276276768),(58,9335174022960654942322),(59,8633859946850014077069),(60,9335047883136546267169),(61,12214255649),(62,62871669594184056575180936),(64,113261307879439),(65,1139477232688037913),(66,7158178969948368552070),(72,14698569842),(75,102816485367922),(79,120410416078987),(80,936862535503716487),(83,12550791327),(85,6862977012776253407290),(87,932332543839166510),(90,139100771524753),(91,136905640812658),(93,1026944423991722141),(96,8523422703179605311602),(98,16617236399593237087901235419493253126),(101,409868250168680467),(103,1288047087694594070),(104,53332488618016),(105,8301845566324644954248),(106,1139547609016713330),(113,7748434236364347834515),(114,12550750235),(115,14697947250),(116,8296213649545309759541139105619982),(117,1859759),(120,990891434361176217),(121,1695790),(122,995394484165582994),(126,1012654900665982928595003260938),(131,14462490561363849658374),(132,1010189298781438891347935494169),(137,14093312050),(138,1080990366620311591),(140,8412701699742826209419),(141,76472970792327787375550618),(144,1040434330541809778),(148,932347937874485393),(153,959382729375531144),(155,1058466323049701515),(156,10067533938),(158,8043618172539943247899),(166,2312442310330493794906204889636891),(167,995412625906122888),(168,102816082665587),(172,1080966725443477638),(186,66498963696977144620155026),(187,8412728724089973891266),(191,54408008274272532376068129),(192,91282164170820652770910246),(193,106665178554525),(194,1139542662825025650),(195,99516339667084),(199,8043708259925788049435),(201,1058466873409265803),(203,1288047087694561294),(204,1288047087694594062),(205,1585320401054597152),(206,1288046537603203086),(208,842260551895662620),(209,1117024660661403792),(213,113810125045895),(214,1008893737839968352),(225,80273610948643),(228,139104664068210),(229,1630431714076123171),(230,131957301559440),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(235,14905419600110310195234),(236,873793445264703622),(237,873797843311214726),(241,9298276030114096889970),(242,1008926723255050264),(243,134154512908402),(244,1585320401323098144),(246,136129065463146919049809389030130734678022),(250,517973337956999210),(251,9187564039927443767453),(252,50583642456090),(253,126456052433063),(254,104576031414278396255363101),(255,139104597442794),(263,163425616307353245215308726278),(267,1558296054712582170),(270,129205166907531),(271,837765199746654367),(272,1053944579064430763),(273,1053937981860438154),(274,1099002567986659442),(280,1117027411990839411),(281,9335169496821173428339),(282,13892837511),(284,708167595791243854139286085654),(292,1558296054712647706),(299,10671595667),(303,20771215838525594552040946039781605407),(306,111830250518345513156714546),(310,1338782651207984607975840436797446),(311,11289920813158069854226),(312,11289920815357093109778),(313,539804123670973299462550839318),(314,1585320401323032608),(315,10551893411576533925905),(316,7158178972145177116786),(317,711654513233231905),(318,134155586650226),(319,139102516559986),(320,102816350888050),(321,837769598330101906),(322,8043618173089699971210),(323,819754100241612915),(324,8265123232005697019962),(331,287),(338,139103926231197),(339,1585320401323098192),(340,5801323809674264364125649811922976),(341,1139531116342124698),(342,8634062628074497851506),(343,76170591758953643703681120),(344,76169927396920719559032864),(350,1843293),(352,11585037196439035723823),(353,1558295504352788506),(354,940939013525403961419945697309),(355,15436726467),(357,1026923531324309657),(365,117570471175457090184601610),(369,8486322008206566809616),(370,34458075586179676921987090),(372,2029353538183338598417),(376,14794739153262386675778),(379,563016481593196636),(382,1504246261309063182),(384,139103322104002),(385,1139531116543754394),(388,1504245711217672206),(389,247607957346974727824092749850),(390,1468216364308684806),(391,13288857753),(394,17594266599438),(396,6369256027706776000641441565368346),(398,563012631691485213),(399,30239925518358),(400,436897547668365329),(408,1026944423118905458),(410,355810211233259546),(414,91282533105707622372556831),(415,15503376519),(419,12175256455500821782538),(420,12175328519691929477130),(423,1053963273782313099),(424,7140032177226632345236223594078240),(425,1058466323049865370),(427,45944568216195854193926161),(428,623994323392608694441075736658),(429,8634062630277010899082),(430,1053962173263995018),(431,54407528654423566593441931),(436,120407194837127),(437,1630361895557636173),(438,923349533773119624),(442,616566683415326498249984049267),(443,129207449108594),(444,123707273224246),(445,53332488683552),(450,481935193277063238),(451,68727597850712),(452,3691397142),(453,8121122904),(457,7158178969947428929650),(458,8080606234080112173199),(466,708167596529302768272017711126),(467,1026944424125579409),(468,8412670175645416308881),(469,1013431426018943090),(472,15101190289),(473,8892357587952331268290),(474,67705712620639393384841249),(475,596756620582909856119428497522),(476,15101141137),(479,1080987070167130256),(482,1080950781651574799),(483,1522266157712302098),(484,1139547611030438002),(486,14295916658),(487,981901281160478835),(489,14161174642),(490,120410684416114),(491,139104933027954),(492,4868357723079779269061817728753690),(496,4612231017210392829981),(502,63173790476715710720688274),(507,432),(509,856725236946700783730016108570),(512,416),(517,428),(518,424),(519,564566854351322172346376364171),(520,17594266632214),(521,53332220182560),(522,1360174508975448106),(523,121510196109427),(525,10671513714),(536,8276094665860160089353458796740640),(539,2515266406971510306941989988876316),(547,8412710713539151020189),(552,8264843990136363687960),(555,34758794277445106609111062),(556,12765561280205473407005),(558,517972787932479526),(559,14698070130),(562,12765583798204147130397),(563,12987052816778052313120),(564,29319845686869884500394006),(565,12765628834750780792858),(566,76171514195260714602004595),(567,616566683526024983688022450370),(571,63779392733266),(572,5534437603311664840718),(573,10551947467966604615705),(574,69520835506133846053937167),(575,563013732344275036),(578,11438062291872790274086),(580,563016481593065532),(582,194620672491619),(583,30225580726326076767387662),(584,102815008792729),(585,123708883837042),(586,15436898419),(587,10201735192),(589,17448186498066363853450889720930557986),(592,76473745596118425776111730),(593,206716307144792),(594,34758794277445106273533967),(595,206716307046488),(597,32989308665882),(598,108203104088588605979025455),(599,206716307144808),(601,53801811172330366824841242),(602,76473450475213952392740979),(603,63225878470678),(604,1117027409843110003),(605,74959267587867864047075448),(606,481918149437308975),(608,13208413748962376736809),(609,921139219441970303187357696050),(610,15100739608),(611,1139547611030405333),(613,86446239720617418101612566),(614,136903493369970),(615,120409543893151),(616,3154460710),(618,56628540203022),(621,134704335839346),(623,563003285104230429),(625,1135043460707270770),(626,32989308600346),(629,9298140900131283918875),(631,355810211233259542),(632,559615093345517799776568885302),(633,16980582641),(634,98967590502428),(636,120410080493682),(637,1693419988063027285),(638,1080994218401956012),(639,1135039063399170220),(651,1135044010866016371),(652,29319698112917294823981078),(653,355801964828868625),(654,711649014735487006),(655,594279228978066643760893263987),(656,871584748658467005220858331168),(658,113810125070475),(660,29319845736440270149648410),(662,106394622792095407274688544),(663,2029367045683685826574),(664,123709756645490),(665,517946946456313882),(666,1139547610090717298),(667,119860996128883),(668,413),(669,481935743771099215),(670,124258908258418),(673,124259646742642),(674,549957784193497929607120731413282958934050),(675,842273197957398643),(676,708174244735740890132368449568),(678,2515308503280075497729613917339700),(679,10551974489564368805902),(680,124259109585010),(681,8634004047191259602959),(682,136904366006386),(683,1080977170870165519),(684,127008224387187),(685,1135044009322422387),(686,119860794826867),(687,119860660609139),(688,113812943560818),(689,1103481976277581939),(690,1135043461982617780),(693,1135039055613812824),(694,8338914711901907861618),(695,124259512262770),(696,1121520564580032626),(697,10201333784),(698,7158178969947227603058),(699,1139547610090455154),(701,128654538793098),(702,121510330515570),(704,5801308950768048777645503533146144),(705,8043483010116975058958),(706,76170591758938245439946782),(707,463914196019830801),(708,9297807598024261525520),(709,134155586986098),(713,12987070831177165439005),(714,510087517066062468189822115862),(715,123709689544818),(716,132503365599286),(717,1135039055613829235),(718,14351864145614343323654),(719,13651153631026661179442),(720,14499438098204019736582),(721,102816485163122),(722,14315123789751604543522),(723,14942159955973048975366),(724,15089733908562725388294),(725,563003285641101341),(726,8855139800491848597592),(727,3481903),(728,3514655),(729,3547451),(730,9298276004824792080499),(731,120407194738827),(732,14094164121),(733,3350797),(734,409860003831472150),(735,11142315349115366924319),(737,111611101716619),(739,409845160357371918),(741,9335169525961721217139),(742,3514649),(743,3547417),(744,109412029908202684592807978),(745,139104932954226),(746,3383583),(749,986395533261389980),(750,27808651527870649867649046),(751,3547423),(754,138555109695602),(755,123157383094368),(756,990912328437547147),(758,8338874179505261527154),(759,120407999996018),(760,139104932823154),(761,463901001343385614),(762,1139547060938580083),(763,3547439),(764,3186995),(765,13355924648406880313355),(767,9335174022963674964120),(768,68916815340722098231558300),(769,8633913996085943459883),(771,3547447),(772,8486488675487908905074),(773,1135030814645649522),(774,10671497351),(775,37782879876059936313393181),(776,87421510336535),(779,80273610948709),(780,8043618171440365453455),(781,124255217016946),(782,1035908187906162790),(783,68917073748277462696476786),(784,131951194357894),(785,702641815480746012),(786,15052993570294320398402),(788,1228871),(790,10551893412126692392977),(791,3481935),(792,3514703),(793,120406120915058),(794,117581687070618017579352148),(797,8117274542246028517515),(798,136904230830104),(799,3039579),(800,29319845682389375690997777),(801,3514715),(802,7600878292668978028559),(803,113810125037703),(804,1116972981198831736),(806,3514721),(807,1053922586415644778),(809,117269494288334069109948482),(811,3449191),(812,3481959),(813,716158662616424472),(814,1017928976990388338),(815,70730204155700334916419614),(816,3481963),(818,616563963442863287431515881586),(820,15705358563),(821,107214867447922),(822,7158178958401281769586),(823,3449203),(825,139100771688600),(826,120409074057373),(827,563003285842886688),(829,3449209),(830,1080966725577695366),(832,20771357899574858552920570202153041951),(833,116004651491354),(835,1892398),(836,124259512238194),(837,12986944727088460570656),(838,3416411),(839,10551803340134145040398),(840,12987052816778656350240),(842,990906827523915921),(843,14094327955),(847,1288114707659669518),(848,91282533493061179851268110),(851,139104932921458),(853,517946396431958042),(856,58830449360938),(861,132503701987442),(865,17044175241230),(867,1103501769634365555),(868,842273197487636595),(871,195),(880,1058466873409552498),(884,100615985537169),(885,8264925057129149480993),(898,995408780903792754),(901,139102986346610),(902,125356406628524),(906,8264852999535111446559),(912,76473413541212098682552353),(916,9187564039927443865800),(919,1966134),(920,125356876185714),(922,56220437682920203387068467),(924,481917599077490714),(925,409860003831472142),(926,554663030920027897868583698464),(928,927821796849270862),(930,981864992377716826),(931,123157382692910),(932,1053945129088696492),(933,87421510361227),(934,1053962723153895571),(936,1013422079767593006),(938,1720343),(939,1013393482733314071),(940,282270278373146871828672757766),(941,85222285762590),(942,124257364500594),(943,139102516387954),(944,138550546104444),(945,481918149437284378),(946,111611101692043),(949,87421308977176),(950,1925166),(951,623994323613861535828511416337),(952,70730425516595134570651674),(954,14295416946),(955,1026942225236975816),(956,8043600154838469697559),(957,76472970819347735872290930),(958,4612167953620597448730),(959,113810125013137),(971,1022437525694963826),(979,68312389301879434160259186),(983,82469546844186),(986,716152614362857526),(990,1008886590141939808),(991,70730646787462470421659686),(992,7342811701979354568379362254905374),(998,856729468851422472749632340027),(999,7261682063565781206096727329161263),(1000,126455918223462),(1001,8264857503684092895328),(1002,878288799226003489),(1003,4243233054552609906714),(1011,78621994049583),(1016,1414190210337841178),(1020,463901001343295505),(1022,9298212975317508284491),(1024,11437499272096353927190),(1028,121506437972083),(1032,15503638582),(1034,134154512384051),(1037,139100435169313),(1038,8265123215508995792923),(1040,66801010747487710352638086),(1041,65893320177534707198853134),(1042,1139543212178546882),(1045,11437499296285878313007),(1046,563016481593106457),(1049,125355869544587),(1052,517970585956311087),(1059,1360112928807968785),(1062,9150621011629736509529),(1063,1117024664016846937),(1064,8486484160886587252763),(1066,14020088509751603503133),(1069,125355869544583),(1070,72538648572195291275821096),(1071,10551749296938616569873),(1074,1360143716006092842),(1076,1080983767806124125),(1078,102815008792711),(1079,1085492869622939805),(1080,12987070831177367224352),(1082,2089335797133173826439968242941962),(1083,1360145915297783822),(1086,138555110105300),(1089,247607957310063223079140941863),(1090,1693419988130209817),(1091,102266796662930),(1092,16980386011),(1094,139100771680409),(1096,10671571097),(1097,10671562894),(1098,986402128519151755),(1099,87421443276936),(1101,16175079625),(1103,3449143),(1106,3416379),(1107,1121530463741853896),(1108,1134987379708313724),(1109,837749804301860922),(1110,6862904954082770862138),(1111,68917073748282960456048834),(1113,9335079445721964413122),(1114,16980345005),(1115,1139531116141191322),(1116,10551947470165694996502),(1117,9335151502766045298844),(1118,67705712620638843091812430),(1119,878304192523108507),(1120,16107602092),(1122,14765744323),(1124,2547999),(1125,819735405792378934),(1126,104576031409769848825667615),(1127,9335079443522806939842),(1128,3416445),(1130,113812004135051),(1132,56523997397979358288265270),(1133,14315123807345938333762),(1134,102815881175164),(1135,1026944424797028497),(1136,2072805),(1138,87421510426771),(1139,1085492869623144642),(1141,842260551895662682),(1142,1597590),(1144,15906685155),(1146,14698143891),(1148,23879015370789649801011222),(1149,68916815340717699245506713),(1151,1080983769818849307),(1154,126457931743432),(1156,8633787858466026315806),(1157,8265123215508995563547),(1161,8486340030308973068315),(1164,1135030266030686301),(1165,138554573168849),(1168,238047421874214),(1169,8486484158686758821927),(1171,12550840474),(1173,1396179110363324454),(1177,12765709902292852490266),(1178,9298275992726473170974),(1180,11142315338119445266446),(1182,15503835214),(1183,1360130521329614865),(1184,76170591763467142023053466),(1186,8486511180284925698087),(1187,12550660243),(1189,1396172513025056790),(1192,711647911263723535),(1193,13208332681418425950255),(1194,113810125013127),(1195,1396198905330753591),(1196,927828394320977935),(1198,125356876226717),(1199,7600842272124739649670),(1201,13651730146204790177842),(1203,107214598815896),(1204,94018915745931),(1205,102815747006621),(1206,1053962723153666195),(1210,3416427),(1212,15302287531),(1213,1080977169931051089),(1214,14698438810),(1215,102815008792726),(1216,12322780866295170981919),(1218,13893181590),(1220,8412728729038447247554),(1221,7822122132917426733192),(1222,120407194755214),(1223,86441553765684210439553055),(1224,127007485812883),(1225,10671538323),(1226,102815746965555),(1228,9298140911124588765262),(1229,1035935120370294823),(1230,1302663),(1231,1080950782457741345),(1232,1080987069696835665),(1233,15101214927),(1234,1843405),(1235,554643082094090383697098563606),(1236,62871522002217068389302406),(1237,62871522033746114272919691),(1238,779209057533853835),(1240,1360143716006092814),(1244,7600896314770914394139),(1246,6715398548333900587023),(1247,86321931640968),(1248,120410617782426),(1254,563003285842837578),(1256,8634067138824709456076),(1258,7505387856700126030729720984199195),(1261,1008893188419747873),(1264,856730678146176996341057290266),(1265,15302221977),(1266,120407194837134),(1267,8892366596801725964488),(1269,8633950020492768460943),(1272,139100771745964),(1274,1013431425616298014),(1275,1974318),(1279,10671562835),(1281,1139534415615557660),(1282,9335065932722649645114),(1284,94904624852840169098043423),(1286,12765561280205473407007),(1290,986403780672577675),(1291,16644472984),(1292,15503868111),(1294,10671538315),(1295,8043618185727237677083),(1296,10551893412126692425745),(1297,9150593952648576835612),(1298,1396179110363324438),(1299,981886983818403975),(1301,16980345013),(1302,12765561280206010277919),(1305,1135044011469906035),(1307,14094557385),(1308,1080966175754780699),(1313,8634112156672665083962),(1316,8634112154473641828406),(1317,120960977551387),(1318,1228883),(1319,11142315362309506523183),(1320,136128400686889749762659555718424179056646),(1321,12550619187),(1322,102814673133707),(1323,10671472775),(1324,1080987619453108368),(1325,1765467133854670854),(1326,66194555391158202903085084),(1327,680007),(1328,901329760961706433388141428779),(1332,10671562779),(1333,5866744738157469376545),(1334,123615100291544634567647238),(1335,8412728729037172129949),(1337,679959),(1339,15503450247),(1341,127007687123079),(1343,563003285842821152),(1344,120409073991837),(1345,120407194837142),(1347,120960977551507),(1349,102815008792718),(1352,12550750355),(1353,1080987619452698768),(1354,11543978038),(1356,13892829214),(1357,711654512695975969),(1358,13892763783),(1359,238047421874190),(1360,16711975083),(1361,13651113095330338922551),(1362,106665178554522),(1363,91282164359977885575274510),(1364,873796744135131270),(1367,87421711663243),(1368,125356406595719),(1373,102266662387770),(1374,981872140075745370),(1376,986391134678106271),(1379,67707889381477186628796509),(1382,120409812025491),(1384,102266662166586),(1386,1135026963334570077),(1387,8264857502583775559738),(1388,12550815771),(1389,1008893188151312417),(1390,98967791796248),(1392,9150287705671201398812),(1393,9150566928848098377817),(1396,1302675),(1399,102266325909520),(1403,873796744672108682),(1409,1974499),(1411,1135030815786959004),(1412,102816485294234),(1415,11745353863),(1417,1139544862251368620),(1418,14094033031),(1419,1135028616763613340),(1420,1135030815786868892),(1421,945855987910377618),(1424,1896078671618916402),(1427,13355929156955920621615),(1428,9298140884736309698590),(1432,1080981022584717456),(1434,132503232036894),(1435,136900741677086),(1438,100067638911030),(1439,15101288605),(1441,7600878300365559554063),(1442,87421443252359),(1447,7600761199081552486428),(1448,927837190414786698),(1449,1035941177415876742),(1452,96217938968721),(1453,827020116169976890161529176111),(1455,136351522848888),(1456,13355924648408021327914),(1457,132503365402640),(1460,139104395952301),(1463,15235186860),(1474,128654941454442),(1475,125356406571179),(1477,113261778665550),(1478,8486430115490425069607),(1481,1950117466483318798),(1484,123157383315552),(1485,47153494062834282639663137),(1486,702645114417979425),(1492,126455918198886),(1493,1630433370859986986),(1497,13651108582381641228307),(1502,10671571079),(1504,8634112112688173015079),(1509,122408351372412926619615298),(1510,222109000056931),(1511,87421711687819),(1513,1026944423119003793),(1515,122406174417886809864421391),(1523,1396146124410445865),(1524,6288294709540321106910483858055195),(1528,1139536065151385745),(1529,8043708210992957235217),(1530,15503843478),(1534,9298140877039728304144),(1535,1080983767805583387),(1542,990887036314665105),(1543,981871590655615111),(1547,15302295723),(1551,7600896314764337471503),(1552,1139544862251368629),(1554,1080992565912002603),(1559,6862891436128740794384),(1561,119858848432218),(1564,711654513232846881),(1567,9150422813660022513722),(1569,98967590404112),(1570,6641602571443454615585),(1571,9298275989428407902297),(1574,1474705),(1579,76170370100764090078830625),(1581,1080949682677227553),(1583,6641535016349532831884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b414cc0f70711 0x17dc432861c88ab 0xfdc3a885090406 0x28140538749059a) (w 0x113c22a825d04ce 0x3c179800904a6 0x206c4708bf10026 0x1574243444f806a)) (q (w 0x1acc35488b308ab 0x1152270c43d0372 0x113c2708a03087a 0xee413d444f898a) (w 0x1e401d844f13ea 0x115661c871c889f 0x131601a83891035 0x16dc30688f50c45))) (q (q (w 0x49c12c85ac89c3 0x1fc05186eb091e 0x251c08b86ef0352 0x178e0dd86f10df6) (w 0x3dc37782670989 0x26c0d381a902ce 0x206c30685e30c46 0x115421281bb006a)) (q (w 0x131601d8079089e 0x18342db88f50f79 0x6b44c987bc8bc7 0x123a349c60d0ccf) (w 0xd440d86eb094a 0x93c36cc7bb0ffe 0x6a409a8ad701ee 0x1834349809b034e)))) (q (q (q (w 0x1e42278455098a 0x1e422784510076 0x1b540dc86f88077 0x113c01d8b9d0d5e) (w 0x2c5456b403b80f2 0x1e608781a51126 0x1d1c2fa87d71009 0x1e415b82b31732)) (q (w 0x43c0d28135082e 0x1e601a881b0076 0x113e62181bd09e9 0x131637781bd0d49) (w 0x1ce438081bd0d6d 0x224409a84c504ce 0x9342fa82330042 0x1e415b82b3089e))) (q (q (w 0xec4ed80351036 0x9542fa81fe80f3 0x5044ff81f8837b 0x109461984f51576) (w 0x112c1598231037a 0xec03c843d056e 0xacc11881bd11ba 0x112c01d8579056e)) (q (w 0x226c390414180f2 0x1aca0dec0790282 0x280c45989f5035e 0x1e40a087d5037a) (w 0x5064708bf080f3 0x1fb203cc0790d9e 0x117a0dec6f70362 0x7fe2b6868901b2))))) (q (q (q (q (w 0x7fc0b780e709e1 0x232c2f787a68467 0x7fc344828101ce 0x14fc40a42338466) (w 0x8cc58187948503 0x112e21285208467 0x113e0b281691155 0xd43c785870d65)) (q (w 0x7840ef85031752 0x96440c85070ee6 0x141440c41df9032 0x23120efc1df0fbe) (w 0x1d6a0f0c8bf087e 0x131603f80f70d3e 0xac03f85f30f69 0x2ea2278c0af0152))) (q (q (w 0x193c10584f10a1e 0x76c1698abb0a16 0x2bc55481cf03b2 0x36c176802b0152) (w 0x2741d4839a815f 0x15b6043831489e3 0x17d602d80650311 0x1042278c1df09e1)) (q (w 0x77414346939496 0x88e16882cf0446 0x1cc20c5c18b13b5 0x25144d3469f83be) (w 0x14ac16887348d67 0x73c465861d0916 0xbb401584c50c9e 0x52262c0db0782)))) (q (q (q (w 0x1474465861d0ff2 0x1bae21280d08a3b 0x1c9c01086b30d26 0x8428e811115b6) (w 0xe6c289839d0752 0x1ac2d8866f098a 0x36c07b850f0816 0x14142858091006a)) (q (w 0x77c17683ef0796 0x1a4e303894a898b 0x6dc2b646b387ee 0xc522b6c6b51006) (w 0x1acc03d86f1937a 0x8428787270ada 0x141426284f10a26 0xfbc01a82ed01ee))) (q (q (w 0x2b6c37844c58796 0x14742b681110d66 0x147606d80f70042 0x12c14780cd04d9) (w 0x104423b852b13aa 0x1e4c5248017062a 0x1ccc3c188cb00f6 0x10044ba806b0cde)) (q (w 0x9b6289851c802f 0xd426283550a1e 0x122c4ea87d68a3b 0x1bc6327861d1156) (w 0xce425f8a250f9d 0x88c01086f1004e 0x195c33789750a26 0x1ac20080170c0e)))))) (q (q (q (q (q (w 0x3dc28e83a907ee 0xcec1f780db0782 0xf2c1a583050832 0x13141aa850f05da) (w 0x77c04880350a16 0x80c1688712802f 0x25d429584dd04ce 0x1ac20089090cde)) (q (w 0x5c38887250e46 0x131419d84190a1e 0x142c01a83c10122 0x144c4a58020802f) (w 0x1c8c1fb860701ee 0xce628780350e22 0xd2e11c863b0995 0x1541cd8505077d))) (q (q (w 0xefe0c4863b0bea 0x67412484a50511 0x1ec1df813d037a 0x12943d642898696) (w 0x33c0ce850500f6 0x16c43218289026a 0x3dc28980210816 0xf941f483390782)) (q (w 0xd400b83ef0a6e 0x1ac1338b20833b 0x193c30e88ab0916 0x1c5405f81888513) (w 0x62c14481110142 0xfa419c83c100f6 0xd7401a850f07ca 0x142c1f7853705fe)))) (q (q (q (w 0x5c06d819d02f6 0x104c53f8ae2817f 0x1cf42c688a709d6 0xe6c282839d0822) (w 0x5ee07b802b0222 0x5ec0c4c2891195 0xf040ce835d017e 0x36c363855f0672)) (q (w 0xfbc29b83e505fe 0xd4285850f002e 0x3960728410817f 0x144c20881350445) (w 0xd419c80db01ee 0x1c520bdc50b017e 0x4441cd8adb0d2a 0xadc2da418b8056))) (q (q (w 0x187424584770b1a 0x48c32781d903b6 0xbb41ae817b0316 0x36c36383390782) (w 0x14dc1f283e905fe 0x142c287801707de 0x5741df417b806a 0x7e42828bfe8317)) (q (w 0x16340c581bd1232 0x19e03380e48317 0xe7413a858d1231 0x192c48580670736) (w 0xc5403f84110a72 0x62c2088135077e 0xfa41f280bf02f6 0xf0407b85370d8e))))) (q (q (q (q (w 0xce400b83ef01b6 0x21c17182a080cf 0x181c2898021137a 0xc1205fc3f7062a) (w 0x13c41a6805b0086 0x3961d4805b813a 0x2fa0bdc1df05da 0xce407b817b0a1e)) (q (w 0x48c1f78067079a 0x2fe06d80350006 0x13c403980430eed 0x77c17683a9013a) (w 0x276c09781748087 0x19c1e680170752 0x36c001812305da 0x1ce0ef8035017e))) (q (q (w 0x144c010894b0ad9 0x143c02d83f70c0e 0xf3419c80f700e6 0x48c17683ef00ce) (w 0x2fc03d80db0006 0x116a02dc1df006a 0xbb42788043069a 0x1a9451686ac8087)) (q (w 0x21c553880480e7 0x190c2fb8073036e 0x144c010840b07ee 0xf0402d84250086) (w 0xf3419c850b002e 0xc09183ef00ce 0x10e05f80db006a 0x77c4ed815d0e61)))) (q (q (q (w 0x1ce0ef80e480b7 0x2fc039805b0085 0x36c17680030246 0x19c1e683ef006a) (w 0xce401a826c8087 0xd7202dc0430a1e 0x9c01580a106da 0xea4021850b002e)) (q (w 0x19c1e682ed00b6 0x19b4455407383be 0x1d1420885bd026a 0x5c06d80f700e6) (w 0x19c17680430672 0x9c098812280e7 0x36c1cd835d06da 0x10c00b83ef006a))) (q (q (w 0xbb402d83a90a16 0x5e0ef8067079a 0x82c09a82d11155 0x193c30e85f30d86) (w 0x5c03f802b13d6 0x36c17680f70042 0x10c28783390a16 0x144c01a807300f6)) (q (w 0x121c1f28176802f 0x9e0ef82ed0906 0xf9c4534017802e 0x16e08f80168087) (w 0x2bdc46582cf0511 0x2441aa84190a1e 0x16c06d83c105da 0x22a2033c017023a))))))) (q (q (q (q (q (q (w 0xdbc1b889cd0b1e 0xf040d6835d157a 0x47419d802701b6 0x1ec2033c01700ce) (w 0x2a43b240738f9a 0x19e285801700ce 0x20144018a4f0f45 0xfdc06885f70f16)) (q (w 0x3444a284d0810f 0xe6c168839d0406 0x1084212802707de 0x19c28785130042) (w 0xe74043409d80b6 0x19c01383ef0736 0x8404e805b084a 0x108428585130a1e))) (q (q (w 0x27600b80af00ce 0x113c32787d70d11 0x36c1768aa91196 0x5a42898021026a) (w 0x143c285866902d6 0x47402d8017013a 0x1acc30e409d802e 0x16c06d80f71196)) (q (w 0x28628785130042 0x2a40688aaf1231 0x251415040af900e 0x1ac44f80210f16) (w 0x17c4087884e817f 0x2fc0688413084a 0x14141cd839d015e 0xfbc289850f0152)))) (q (q (q (w 0x9c02d809d00ce 0x28205fc0f7002e 0x28600b80bf023a 0x6b455e8a7f1151) (w 0x5c08e8027015e 0xf9436385050b1a 0x36c04e80a1079e 0x2a41118188813b)) (q (w 0x2741ce839b033e 0x16c1e0850f0a16 0x47403383ef0a26 0x19e00b80db0142) (w 0x29aa04ec09f002d 0x43c08e81ad1352 0x1941ae82f906e6 0x9c00b8397034e))) (q (q (w 0x19a032c50b00ce 0xac45e80a514d6 0x9c1bf801701b6 0xfbc1cd802b8152) (w 0x5a032c01700ca 0xfbc1cd402b8056 0x10640d3402b8056 0x5c032802b072e)) (q (w 0x15441d48b9a8057 0xbb455487bd0512 0x19a403d80270782 0x5ac4f2809d0a1e) (w 0xac1c881a70a16 0x36c02d801700ce 0x10c1d4406583be 0x10e0ef82ed075a))))) (q (q (q (q (w 0x19600b811d00c9 0x20144018a4f15ad 0x163204ec3f70bee 0x1cc203856b07ca) (w 0x5e427883e7079a 0x102c32183c105da 0x10c22881bb0342 0x43c08e809d173a)) (q (w 0x16c03d802701b6 0x84282850b0a1e 0x69c1c7838d0a26 0x5c033802b0722) (w 0x10c50b405b80ca 0x54c0d68a6b03b6 0x69c087811d00b6 0x143c282802b0722))) (q (q (w 0x36c00b802700ce 0x57434f401785da 0xcc367853d04f2 0x286428586690cba) (w 0x7bc22e402b802e 0x10e465861d0c9e 0x1efc11f88010c05 0x77c129883280b7)) (q (w 0x10c5e78b1b00cb 0x841f883070056 0x286428580330a26 0x7bc02d4067802e) (w 0x1ada02dc7230e22 0x1ec0f787f908ba 0x16c402d856d0472 0x17dc035889f0816)))) (q (q (q (w 0x574165405b87ee 0x2c6c159828700b6 0xac0218067155e 0xcc01083070732) (w 0x3dc289850b07e2 0xae0ef80171432 0x16e0ef89e305a1 0x77c0078a37081d)) (q (w 0x19c01a802a80cf 0x77c00780bb002e 0x19e1e7802c8057 0xc09189ad1065) (w 0x48c09781df006a 0xc52039c0350006 0x1c4a04ec71100f6 0xb4361838904ce))) (q (q (w 0x4d407b812f02ea 0xac039815f02ba 0x27401a80030246 0x20ca039c03501ee) (w 0x1ca04ec1df049a 0xac04e802112b2 0xae01a80030246 0xaa039c1df17a5)) (q (w 0xd4001812300ca 0xfdc23e8a9e8057 0x77c182406589a2 0x27e0ef88b2813b) (w 0x5da050c1df119d 0x77c1d940af83be 0x460ef8010817f 0x1a006c1df0019)))))) (q (q (q (q (q (w 0x77c223400783be 0x3960ef870c81b7 0x22ba08fc1df1561 0x77c5c3412f83be) (w 0x5760ef83a68263 0x30208dc1df0235 0x77c4c440c183be 0x5de0ef8a6e82eb)) (q (w 0xc20bdc1df0c01 0x77c412403183be 0x62e0ef895c8313 0x23ea0cec1df10dd) (w 0x77c60b419f83be 0x88e0ef83a8837b 0x216a11cc1df13c5 0x77c03a423f83be))) (q (q (w 0x9b60ef89e680eb 0x199208cc1df0231 0x77c165428983be 0xbfe0ef83b68597) (w 0x1dea182c1df11cd 0x77c4bc433983be 0xd360ef8aa08697 0x237a1aec1df0941)) (q (w 0x77c2ff436d83be 0xcc60ef833086df 0x11ba031c1df00c5 0x77c30f437383be) (w 0x2ee0ef80ba871b 0x138a0efc1df1065 0x25121c8cb030526 0x8410584d10a06)))) (q (q (q (w 0x1e8c01a880504a2 0xe9e2838806872f 0xd9c0958a510259 0xeb633486888753) (w 0x2fd21d9c24d166d 0x10321dbca19002e 0x1d9c0f784b10cb2 0xb8428187c30a0e)) (q (w 0x3dc22f42e185ce 0xb8617087c885cf 0x1e0a1dfc02d0901 0x2742170c2e1006a) (w 0x5240cc43cd88c6 0x3e407e408f811e 0xb42f840f985c2 0x1084543817081fb))) (q (q (w 0x95c30684ba82e3 0xdea1f4c6bd07cf 0x109c2a643ef880e 0xa82207c2e10852) (w 0x1e220f9c10503e6 0x19a40ff44198466 0x23c16d8652888f 0x104c1bd85b10742)) (q (w 0xe1222dc2e10816 0xb8423986530646 0x16841d08a5a8647 0x18c408282fd0612) (w 0xc26170840b062a 0xe1614f88c9019d 0x8440381b50a91 0x1b7c3e5851100e6))))) (q (q (q (q (w 0x11ec35c87030e4e 0x1b7c090879504ee 0x143c14b87e50e4e 0x1fdc07b8111023a) (w 0xf1426a4121867e 0x58409080211052 0xb442a3824d02b2 0x124415982391182)) (q (w 0x188211cc0350f2a 0x1ae214bc16d02de 0x6c40d788070282 0x24aa19fc7030e4e) (w 0x1342ce85a503d6 0xcfc208868f020a 0xb6416e82d5107a 0x12ac35585b1113e))) (q (q (w 0x4c133840b00d6 0x4d440b87530186 0x5b43d681650e4e 0x1e54414815b0e06) (w 0x4e20f5c2e1006a 0x1ae209cc1eb01ae 0x6c40d7880706da 0x1a1a0f5c7030e4e)) (q (w 0x16c434789910aae 0x5b43d687270816 0x5940ad81eb0e06 0x1db209cc1390026) (w 0x201a0adc72711f2 0x1c9c0f581b5087e 0x1f941ad830702b6 0xfac04e856107e2)))) (q (q (q (w 0x42c06c86df03ce 0x4c22f80f7022e 0x108c19d89c10016 0x2761ea8139083e) (w 0x1a5a0adc2ab1079 0x1a040ad416581c2 0x205c3a987271472 0x10520adc2e10f5a)) (q (w 0x8409c840d0b5e 0x1e5413387d702b6 0x2740108c25006a 0x4e41e883531062) (w 0xb3a0adc5130f5a 0x4e40ad82d582ca 0xb5609c82d482b7 0x230216cc48b1061))) (q (q (w 0x3fc1c4433f8566 0x1e5413387270dbe 0xd6e127802086a7 0x288419a83a18d72) (w 0x38c07781eb1472 0x102c2d8803506a6 0x56c3f281390026 0x1c9c04e82d50f5a)) (q (w 0x38e47a83d102ca 0x2c2077c0b1034d 0x4c00283010282 0x37c2dc41398016) (w 0x4c039415b91ca 0x11419b848682cb 0x5960028165137e 0x4c05d851b0fc9)))))))) (q (q (q (q (q (q (q (w 0x6cc01a87950eae 0x1c9c0b286df0d72 0x596009807315d2 0x1c9c0b28bff0821) (w 0x1b0a0f5c0e315d2 0x20c216ac7270aae 0x1f943be82d50eda 0x1ae40a0883d0762)) (q (w 0x1fdc00981eb035e 0x1c9c0b28bff0e06 0x121a0f5c0e315d2 0xb560f580f702ba) (w 0x1ae40d780890b8d 0x1c0c3fb87e505aa 0x2ba439380e302ca 0x20f421787ae85ab))) (q (q (w 0x1c0c18080f70fee 0xb54071816517fe 0x2ba439381eb0026 0xd045308b6082cb) (w 0xa3c194840e83d7 0x128c25381e910e2 0x17642ea867b0c96 0xb560678519070a)) (q (w 0x20ec16a83d30ea9 0x38c3fb8165100e 0x1e545748727102e 0x42c1fa4353806a) (w 0x1b7c1e8c3d3078b 0x201c5748727036a 0x213a1a9c35302ca 0xf4c0b28353078a)))) (q (q (q (w 0x1a341b0821686a7 0x177423485d705ca 0xffc202842b019e 0x35436f883d036a) (w 0xfd407b80d90216 0x1c9c3fb88170186 0xf4c0b2880715d2 0x20f2061c35301c6)) (q (w 0x7a443884250be2 0x3fc06785d50c96 0xf1436f40d5836a 0xf4c1a980c301aa) (w 0x38c3fb80350f2a 0x5944038ae90e4e 0x617080008187 0x16a206ac2e10b4d))) (q (q (w 0xb8421b40d985c2 0x59617082f08217 0x1892178c2e111b5 0xb842ce435385c2) (w 0xf4e17085a0878b 0x83a1eac2e114d9 0xb8443a420f85c2 0xfc61708bca87d7)) (q (w 0x2f5a12fc2e104bd 0xb8416d440585c2 0x1056170888285b7 0x31221bc2e10eb1) (w 0xb8407440c585c2 0x76170801c81d3 0xc2a218c2e10861 0xb84028430b85c2))))) (q (q (q (q (w 0x426170810880a3 0x194a231c2e1091d 0xb840f6446985c2 0x11be170868083db) (w 0xba2170c2e10751 0x5540908727022a 0xd62174c79502b2 0x19f21accb1b0782)) (q (w 0x841748359133a 0x93433982d11522 0xadc46081bd0dbe 0xad462686b9006a) (w 0x181c15042e98812 0x1e54010811507ee 0x316c174852c86b3 0x60c241880710d2))) (q (q (w 0x1ae21d4c7f70f96 0x3fc1ac8277049e 0x1f9401683a90e4e 0x19342d88795024a) (w 0x29c1ac42778816 0x38c22f8b1b01ee 0x38e09282770122 0x26045ff83930041)) (q (w 0xd0434686310586 0x1fdc1e084010816 0xc1c3e5845f07ea 0xc5c41887e50636) (w 0x19f41a582d0824b 0x35c16742778006 0x35e3e5862104f2 0xa5e14b85ef05a5)))) (q (q (q (w 0x1ae4161c2b31899 0xa5c5ff8411035e 0xac381812301ee 0xd439380d70016) (w 0x35e12e83888057 0xd43ca81910056 0x25a4169402b81ee 0x2ba4310867d04ee)) (q (w 0x9de03081a68247 0xae091802b0e4d 0x121c241838f0719 0x21a40fc412387f2) (w 0xa5e52687f717fe 0x97401081150545 0x1b7c07f82cf0aea 0x181c3ca87cb00b6))) (q (q (w 0x201a169c03507ee 0xb4c0ac8123052e 0x566015845f0f96 0x188413c8ad90185) (w 0x84c46040c38f96 0x30e06185a305a2 0x564284812507f1 0xac061867d0e4e)) (q (w 0xc0b980e70057 0x160c8802b000a 0x6d441d884f05a9 0x1e5440b847105d2) (w 0x38a061c6df006a 0x1b7c06188070176 0xac3e580f70222 0x1f2c09140e3806a)))))) (q (q (q (q (q (w 0x20f421587ae8247 0x201c3fb8239016a 0x1b7c07f80c2824b 0x38c0918807024a) (w 0x140b087f70242 0x4d401580350f2a 0x144ce8726800b 0xbc44940058056)) (q (w 0x16002869e8057 0x30e1c582810711 0x4f2071c1910e29 0x38c22a41218322) (w 0x48e01a888681c7 0x120a092c3af06e5 0x6c400e413d83ee 0x5661d782fe803b))) (q (q (w 0x9ca0b9c1910b29 0x2c1af41b18576 0x8e64c2817483ef 0x9ce20b8a370141) (w 0x46435c876f0f59 0xe741cd83110236 0xf942898021010e 0x143c2858017112a)) (q (w 0x141421084250846 0x2422043c03506aa 0x84414848b067a 0x46c529852a8237) (w 0x19bc04382d10406 0x144c1fb806b0bee 0x143c1e085050a16 0xd542118017112a)))) (q (q (q (w 0x21e1aa84230122 0x200a08dc1b70e4d 0x1ae408d871d0ff2 0x144c010808700f6) (w 0x225401a850f0a0a 0x8e41aa8423002e 0xd542118421002e 0x6de2db8087801e)) (q (w 0x88211cc3550845 0x25041be8069045e 0xd542f480db0142 0x1a6007850b0a26) (w 0xd5400781750841 0x2924432884c81b7 0xb3c12e852b00de 0xb44109820303be))) (q (q (w 0x19bc1fb85f7084a 0x77c071406f80d6 0x84c050846d00de 0xb4421081190a1e) (w 0x8e41e080db00d2 0x8401a8355036e 0x144c007850b0a0a 0xbec18884f080d3)) (q (w 0x21c1aa800f00d2 0x121a034c35509f2 0xe641fc406f825e 0xd54211801700d2) (w 0xb8c22e86b480d3 0x1f5c35240878d6e 0x66442f89bd0d6e 0x36e010840b0b62))))) (q (q (q (q (w 0x1a40b7850b088d 0x9cc2c74119806a 0x1e04593879b09d2 0x3c52487930632) (w 0xfdc2d9815f026a 0x1a40b7840112ea 0x144c010850b006a 0x57e3eb87ac825f)) (q (w 0x57c413882b0f55 0x4641fb8607025e 0x14142898021026a 0x143c034816f0a16) (w 0x466048841e80d3 0x9a4097c3c505e1 0x7fa0afc29f09f6 0x8a410741b78eba))) (q (q (w 0x77e1a08b6109ae 0x17ea107c06f0905 0x10a40624221868a 0x7a40cd832b0032) (w 0x1734326812d0256 0xa7c1c2804b0c0a 0x12e07f81b50a5e 0x66c00c814905c1)) (q (w 0x4b4067854f03d2 0x6d42e685b10c9a 0x148c294401981fe 0x59413881490852) (w 0x17042e285f9078a 0x6c06383e301da 0x6d4096812b065a 0x57c21b401b851e)))) (q (q (q (w 0x52400f84290652 0x33c2a781e90336 0x17242e785d50ca2 0x129c150828f0036) (w 0x6433f8605110a 0x101c0da80ff0096 0xf2427b80748033 0x6e15a84f30ba6)) (q (w 0x5fa00fc3570029 0x11c456d82550566 0x1d608d86b88097 0x1e12062c0f711d9) (w 0x140c31040c7806a 0x1424288857a8237 0x5fe283862082bf 0x80c0cdc1ef09a1))) (q (q (w 0x31c010815f0c3a 0x25f2063c17f039e 0x11242ed415f83c2 0x100c097417f918a) (w 0x9d41b0804f0786 0x664506846503d2 0x10b42d886430c9a 0x2540a280d8809f)) (q (w 0x42407c83150822 0x16c404787330f1a 0xd8c06840f98816 0x102c318839f05fa) (w 0x41e1e98106825f 0xdea0f0c42b05ed 0xbc2114c2f107fa 0x23c16d845b07fa))))))) (q (q (q (q (q (q (w 0x151a117c40b0b62 0x1c2c50b4239837a 0x2b6c12c872684d3 0x78a138c1b508e2) (w 0xe4450b42739606 0x2b8448c85ac8503 0x1834310428f88e2 0x95c153897b179e)) (q (w 0x22a42158744852f 0x95c5fe8bcf0c1a 0xa5c20383e8853f 0x6fc140828f053e) (w 0x14e432582710376 0x7fc03081d28503 0x27941b481830846 0x23d4048803502ae))) (q (q (w 0x2e743068a5c851f 0xa0447a85e5051e 0x3112140c2710376 0x94c270802d0e16) (w 0x9c414081bb173a 0x79c1478066854f 0x19ac3af81c91456 0x95c0c58a170246)) (q (w 0x9c401a8281054e 0xec5158a1680cf 0x1624203838a8503 0x20b445442a78d7a) (w 0xa9c3068bcf07ce 0x9c40df82570502 0xec2c642a780ce 0xe1c1c587090a7e)))) (q (q (q (w 0x19c1538ae10e0e 0x1a4c37f403b8376 0x144c010850f07ee 0x38c5ce877f01ee) (w 0xd403d81bb08e2 0x12dc06140678076 0x22ac07b8017080e 0x4a4306877f07ce)) (q (w 0x2552061c52504ae 0x30c071c01514d6 0x1ec0df82570a4a 0x6d454c4129806a) (w 0xee01d80670252 0x19e56d8253166d 0x12dc62680b703cd 0x3dc00b81170246))) (q (q (w 0x38a05bc2bb0efe 0x38e5ce82570a4a 0x69c0d088ad0ddd 0x38c052860d016e) (w 0x6fc01a807b04e2 0x3112071c03b0376 0x2aea094c253056a 0xad4129813112d6)) (q (w 0x317a094c03b0252 0xad40d380b98172 0x96414b413184ae 0xf0429e84b7024e) (w 0x192c01a807b03f2 0x13cc46041278a72 0x55c3a28127053e 0x3945b78131026a))))) (q (q (q (q (w 0xad412b8253179e 0x4a430680e3037e 0x94c27a40e38076 0x38c0dd803b056a) (w 0x6a45578a6a81c7 0x4a612a8c42824f 0xbc00f805d03ed 0x49c12b81bb856a)) (q (w 0x19c01d80e3173a 0xee23881b50076 0xec238849715b5 0x11c42288b9c80cf) (w 0x90c26a849a81c7 0xe1c25780210806 0x1b7c50b82510516 0x150424481e1045a))) (q (q (w 0x1b8c14086e518ae 0x19e436986c50dae 0x1ec1fb85f70a72 0x11c40f281bb006a) (w 0x196c093807f04ae 0x6ee033803b01c6 0x2b629280ad003d 0x7c02a805d0319)) (q (w 0x6ec056802d005e 0x38c12b865b024e 0x11c401d81e500ce 0xee12b87d2803f) (w 0x6b402a818703ed 0x9a202ac1a5034e 0xe5c4034067805a 0x1ef401783b4815b)))) (q (q (q (w 0x7c01d825702a6 0x1ef202ac01f00aa 0xaec4a38ad70e96 0x14cc25940e38c1a) (w 0x1fb437c82dd085e 0x22ea093c7a3103a 0x203436c827f0392 0x207401a807b024e)) (q (w 0x93c091801f0f46 0x15cc37c81b90d5e 0x38c2f185e7003e 0x26c0d480f70016) (w 0x15437c81b90d5e 0x1834333801f0ae6 0x15437c81b90d5e 0x121a02ac01f0ae6))) (q (q (w 0x187205ec285017a 0x1f5c32785091072 0x23d422781d303fe 0xf12071c13500f6) (w 0x12dc104810101f6 0x17841d884930d56 0x95c45681c10386 0x4d407180bd02fa)) (q (w 0x7c2b9803500f6 0x183405980550322 0x12dc0528596817b 0x45c30688ab01ee) (w 0x29425b81fe814b 0x3dc08b81d31156 0x1ec05e81a5034e 0x2963068055006a)))))) (q (q (q (q (q (w 0x69405ec97d15ed 0xa1a071c16b1582 0x31c16641178526 0x392093c60d128e) (w 0x29412981270526 0x39625b87ac814b 0x26ac1dd8483005a 0x59c02b8b1901ee)) (q (w 0x1d2c0a083b10352 0x3c04d8bcf0b6e 0x15401a807b014a 0x1a940dc86ee814b) (w 0x7bc1058920824f 0x15f40578486830f 0x49c25b8483005a 0x1740b481a901ee))) (q (q (w 0x15cc01a807b02a6 0x48c00780a5003e 0x120a005c0550016 0x18405480550e0a) (w 0x49a030c00b034e 0x2a601a807b096e 0x49e21f855d02ed 0x1840548483090e)) (q (w 0x3c052801f0ae6 0x2c02a81a501ee 0x1ae40dc87028017 0xa143f386b480c3) (w 0x1bfa054c20f076e 0x83c1db82850fce 0xd403d80a90372 0x29402a801f0ae6)))) (q (q (q (w 0x289c5de40a98016 0x18418282850162 0x15400f85730152 0x2e00580a50476) (w 0x2c35481b90de5 0x2e052801f0ae6 0xeac05f83750345 0x2ec2418487089a)) (q (w 0x8ec02a800b0d9e 0x159c0d1400b814a 0x38a054c0a50476 0x29540b58bbd018e) (w 0x2fe4a3816b034e 0x3dc02f89950711 0x23540b3895f034e 0xd403d823b0006))) (q (q (w 0x38e5de80ee8007 0x682077c23b16a1 0x6a408e80150372 0x251c11d80e301de) (w 0x15cc05480030a0a 0xe00580a5003e 0x5638381b90d79 0x49458b87290779)) (q (w 0x120c4d2848706de 0x29400f8573002a 0xc02a800b017e 0x17c58481f68007) (w 0x55443680bb0162 0x8ec02a80031516 0xe367800b014a 0xeaa005c1db0571))))) (q (q (q (q (w 0x120c00ac487024e 0x1ca41ba405f8176 0x94403040a58ab6 0xc01086cf00be) (w 0x93c02a801f0ae6 0x120a001c0030042 0x6cc3544055813e 0x251418f40618e2e)) (q (w 0xd44b380728153 0xc00f8259100e 0x120c1dc8030817f 0x120c1dc89f481c7) (w 0x2fc12c899e81df 0x2ec00a40bf8006 0x9ec00f857300c2 0x5600180bf15b6))) (q (q (w 0x120a00fc3d30c4d 0xc05f8adb002a 0x5dc2ae83aa8007 0x186367805e802b) (w 0x27d438181af0d71 0x1842418079162e 0x4961598238817f 0x1af435f83e10d4a)) (q (w 0x1c4a093c035035e 0x1cac39683e1024a 0x1bc0528703024e 0x1f542128487017e) (w 0xc030848300f2 0x140c018406f806a 0x120c03785051136 0xe3401389a280df)))) (q (q (q (w 0x1bc013c4870906 0x67a037c0610faa 0x1b0a03cc36d04a6 0x4843438457183e) (w 0xdb403180ef00f2 0x57407b83b10062 0x18e1dc84870906 0x1ec001806f0d9e)) (q (w 0x1b3c0394079806a 0xa037c06f00f2 0xf0429e40798586 0x3be3aa8a24817f) (w 0xa092c0f70541 0x12c5cc41278566 0x1bc03c812704aa 0x5761f881d68097))) (q (q (w 0x201c03c804b00e9 0xfda025c06f0096 0x1be40287a31726 0x1d605886330059) (w 0x12c4498399061d 0x3ac0ff40798006 0x1e4016807502d6 0x2244449805d006a)) (q (w 0x187203ac04b0006 0x19a430d807989aa 0x8fc058850b0a1e 0x1d445a824b0042) (w 0x17403f803500f6 0xc02588911126 0x84287807880eb 0x224c02e807f0c8e))))))))) (q (q (q (q (q (q (q (q (w 0x8fc05840eb9122 0x224c02e801101d6 0x7342c840eb9122 0x3ac12a82b70972) (w 0x1ec40480eb821e 0xacc0878891006a 0x92c03a80030096 0x1d6001804b1126)) (q (w 0x1ce4327850900f1 0x11d4251407984ce 0x2e6429c81f90cf2 0x30cc1e0853f16be) (w 0x14f413e85770282 0xa0c03c866b0d12 0x8400881d31156 0x2d6430680b504a6))) (q (q (w 0xd403d82b300ea 0x224c02e807f021e 0xc0258891026a 0x74c05f81f880eb) (w 0x74c0e881e280f3 0x21f43418224817f 0x1a24619842b056e 0x74c45481d10f7a)) (q (w 0x4d4449805d0022 0x23b401387751122 0x12c03a802b021e 0x106c0ec41698006) (w 0x224c02e802b02d2 0x12c08788ed1122 0x12a0b4c1270006 0x5e20bbc00302b6)))) (q (q (q (w 0x1ef20bcc0c70a8e 0x16421284350906 0x5ac227826705ba 0x16609a862302f2) (w 0x16e405d819d0a3d 0x43c54188ed00e6 0x92431f859e82f3 0x5e43de842b149a)) (q (w 0x12443a288ab04ce 0x22a409a80591506 0x5a409382b70c92 0x5dc01a807b00ea) (w 0x43c448889300ba 0x224c01780030096 0x120a001c0030096 0xf3a00ac0bb002a))) (q (q (w 0x54243404b81be 0x16605e8ac0802b 0x69c0638b090171 0x12440aa811d179e) (w 0x1e203ac97f128e 0x55c3a281350246 0x1e63068bcf04ae 0x232c3b580b70185)) (q (w 0x76c05f407b8dd2 0xb43358269016f 0x22ac46584b703fe 0xa7c03c40b983a6) (w 0x4c40ab84b70036 0x43c07b80b30172 0x22ac03d86e91196 0x6e5e7860d04ae))))) (q (q (q (q (w 0x14c272822b00e1 0x16ec06c82090686 0x4bc084810101f6 0xb0c32d40538816) (w 0x5f4001846300a6 0x185c37488cb0166 0x183412b8bcf0386 0x28c3a087450042)) (q (w 0x1dfc09a815700fe 0x22ac00d81a50352 0x6e3068257179e 0x572029c0750076) (w 0x29cc0fc40718a96 0x95441840758822 0x1ee1598079970a 0x192c2de868b045d))) (q (q (w 0x141c41840a38a72 0x2f617d80c08173 0x54c0fb40c38512 0x3ee15a807881bf) (w 0x3b41c480cd09c9 0x1c42bf85c5040a 0xf7c100810b02ca 0x2214253832b06ce)) (q (w 0x4ac096869103d2 0x101c2e4864b0cf2 0x204c3a784090a72 0x20d405c80210006) (w 0x1e4c03d86dd01f6 0x1c603c828b006a 0x129c19684b7081d 0x4b443881e9110a)))) (q (q (q (w 0x14e42e4864b0cf2 0xc40980710fea 0x20d420380350f26 0xa2c03d86dd01f6) (w 0x62c392407180f2 0x204c3a787f50032 0x3ec41a80350f26 0x1eac380807b0dba)) (q (w 0x6406b86748033 0xd43c980710f56 0xc843f140198e02 0x1adc0a9864f046a) (w 0x1c9412b8053034a 0x1c0400c80f701fe 0x101c01a879308e2 0x1ec36e80fb106a))) (q (q (w 0x16ac04188368033 0x3ec41a84070006 0x6603d86dd0032 0x82029c1450821) (w 0x132405040718422 0x1be203cc5f10d4e 0x714122407b8892 0x36432a4083838e)) (q (w 0x1bb400e87888173 0x3363c687330f02 0x35e0688381042d 0x8ba066c0cd0f15) (w 0x1e943d8878108ce 0x366205864d0d16 0x20d422d82db0645 0x16c4047881f0f32)))))) (q (q (q (q (q (w 0x7ac40940ed8816 0x1e8a080c6630932 0x32c1e240d981b2 0x1e343c982f10682) (w 0x32e20585b1011e 0x32c05182db0201 0x35c076842708ce 0x23c0e5864d0d16)) (q (w 0x16c40cc80950822 0x10142fe40a38816 0xa3406480cb84de 0x3b6039895881af) (w 0x4061cf843304e9 0x119c1a983fd0861 0x4140cb41098202 0x65c07681728217))) (q (q (w 0x3b620585b10322 0x49e21c843b0181 0x28a095c7710fd9 0x28e20586430296) (w 0x4b610384ed09b1 0x1d203dc43d00f5 0xf643fb40758856 0x1e8453f87b28263)) (q (w 0x25604a810a82a7 0x2f2085c0750fd5 0xf2c48240bd85f2 0x1564367805482af) (w 0x541f2846080ab 0x3dc1fa8483134a 0x54265415d8d9e 0x102c2d886cf02ba)))) (q (q (q (w 0xee404f401580aa 0x15632284830f36 0x5d200ac0150b2d 0x3dc1fc84830626) (w 0x227c51281658d9e 0x1a1a0b4c01500d6 0x540b2879d01da 0xdb432240ed82d2)) (q (w 0x1bb42d881658d1e 0xde43c287810816 0x3b600a803501da 0x5407681270905) (w 0x3b659f8172802b 0x49e3f182c50de9 0x30e04885310185 0x5a645c824f0d59))) (q (q (w 0x820b9c5030f59 0x6c41d280b302d2 0x1de2059c40b0b62 0xfd41e088cd056e) (w 0x3dc2058643006a 0x1fac2158a2c82d3 0x5a41e087d90fb6 0x3dc28480fb07ea)) (q (w 0x5cc20586430166 0x3ee00a802d0be2 0x1f640b4c4ef0d0d 0x5a43cf41758b7a) (w 0xe9c010417582ea 0x820bcc2a902ef 0x5e400c85110b7e 0x102c2d885090322))))) (q (q (q (q (w 0x2f320bcc3f70bee 0x13a40108b27080a 0x1d43f5858f0a22 0x1cfc0c787e30e76) (w 0x6440bc87d90fb6 0x142401680150952 0x5d420089750206 0x1e8406c879e82f3)) (q (w 0xd40ba81790e6e 0x1a1a07dc0fb002a 0x3ec3c38a1f066a 0x52c03a40fb806a) (w 0xadc3bc86d50dca 0x263c3434175806a 0x1fdc0bcc40b0b62 0x5d607f817509e6))) (q (q (w 0x3fc0ba82b70da1 0x820bac0150166 0x16c4277862d15de 0xadc366418b8816) (w 0x1e7c0c580ff032f 0x1f5c011417582ea 0x1d416f81d50a8a 0x1fa43ee87db003a)) (q (w 0x35430985eb02f2 0x89c02682db07a6 0x1cec3558533038e 0x19bc44f84a90296) (w 0x414081826700d6 0xd4c1fe84fa803b 0x26419a812f07aa 0x1f6423385110042)))) (q (q (q (w 0x1fec3a187ef0fda 0x5425b8105003a 0x3ec29c86790c96 0x11a4114401d82ea) (w 0x23c06c8053078a 0x1e7c233868b012a 0x1cdc3d887a30f42 0x16c40ba801d0f4a)) (q (w 0xd429c840b0c96 0xd6c322401d802a 0x1e1c3c4873b066a 0x7401a8781143e) (w 0x99c526859e803b 0xaac1e089628047 0x1a3c09a86f900f6 0x14440108099066a))) (q (q (w 0x99c07b8023101a 0x16c433784b70f46 0x202c3d1840b00d6 0xd22011c01d002a) (w 0x51c315830910ee 0x20c19a812f07aa 0xfdc2fb86870132 0x40c026c4090952)) (q (w 0x740118173020a 0x82405c402382d2 0x11bc12f8527091a 0x1cfc3ee87eb0072) (w 0xe6035866f04ce 0x1f5c10284050a89 0x102c2d886ab0332 0x1ac44f8be70cde))))))) (q (q (q (q (q (q (w 0x3c4118405384ce 0x26e418184490b1a 0x8401c8053026a 0x41407f86d10a22) (w 0x7425481910206 0x1e7c3db87dd0fd2 0x99c1c480230e7e 0xb9c011c0230f3e)) (q (w 0x14e0b48039803a 0x4644e084430181 0x104409a89b90122 0x8c01c80530322) (w 0x2540264023803a 0x18f40cb840b0b62 0x7400a810301fe 0x5649e81690046))) (q (q (w 0x5400ec0351021 0x229409340158a1e 0x52011c8d10d1a 0x6440240158006) (w 0x203c237882e8033 0x1f5c5f481c503de 0x227c105879504ce 0xe61fb85f700d6)) (q (w 0xe6a026c4490b1d 0x1fc111807d0666 0x1a3c22080a1088a 0x1a8c02686ed02e2) (w 0x137442384e90676 0x82c3c88a4903ea 0xfdc2fb840b0b62 0xe40bf840112ea)))) (q (q (q (w 0x1a40c88035002a 0x1ad460684fc80a7 0x1bfc4238449009a 0x4d409d81ef116e) (w 0x14c13387d717d2 0x17dc035889f0416 0xd400a803907ee 0x13437640538032)) (q (w 0x2d0c0fa868f09d2 0x82c0c880350f22 0x1f5c08a8be880f7 0x82c029807b04ce) (w 0x1ac44f840b0b62 0x6401c83f70bee 0x1852029c035002a 0x32413182df01aa))) (q (q (w 0x1d8c3f88093011a 0x7d40be85bd1412 0x3343c48a1f1046 0x82c0c887910e66) (w 0xd400183f70b66 0x248c5f4407b802a 0x1ec13387d71412 0xe42bc800300a6)) (q (w 0xfdc44f85f70b66 0x82c00a803500d6 0x2eac21040398032 0x7fa029c449009a) (w 0x1f6334807b806a 0x23e0108039002a 0x16f439c80d70ec5 0x1e2439981911046))))) (q (q (q (q (w 0xe400c8035143e 0x134201cc08f0042 0x1d43fb40938416 0x293c42840a1907a) (w 0x134205cc3f70bee 0x30620887390536 0x82c00a80390172 0xc04780210032)) (q (w 0x149c1ed83c68073 0x7cc000408f8a56 0x149c1ed83c70c6e 0x20a43a9848b0a56) (w 0x1ac337889f04ce 0x50c0a3814b002a 0x64334803503fe 0x2e647f80150e5e))) (q (q (w 0x18dc047848b1051 0x1aac0e3820d0002 0xd420481ff04ce 0x20ba066c06b0cde) (w 0x28206ac7f300ea 0x10440818105019a 0xe9c00c86690172 0x28600a872f0072)) (q (w 0x10841b8824d09f9 0x64451c8449009a 0x1f42026c8ff026a 0x122c05cc6db0566) (w 0x8340008637011e 0x7fc13386ab038e 0x1ac33780350812 0xb7c027808e819b)))) (q (q (q (w 0x184c33886370986 0xb6c000849f0522 0x89c0e3820d0a4e 0x14cc13386ab0916) (w 0x40c205806b0cde 0x1f92000c411020a 0xb42f887f70146 0x33405c80010a26)) (q (w 0x1044081810501fe 0x25d40508579009a 0x19a401a872f0802 0xe41d38019002a) (w 0xadc15a8adc8003 0x600180008073 0x8cc50f404d8a1a 0x13bc5c682a2809f))) (q (q (w 0x23c26a848c8143 0x20c1ea86550c72 0x19bc2698143032a 0x41420483f70bee) (w 0x99c000850b0142 0x134010806b113e 0x24aa041c035002a 0x142c0418335171a)) (q (w 0x227c0108001006a 0x20e00a804d00d6 0xd40a589231255 0x54035889f0042) (w 0x1aac11e892a811f 0x84041808f0332 0x1ac44f840b0b62 0xafc4324083809a)))))) (q (q (q (q (q (w 0x142c05087e10147 0x1ac44f82e709de 0x1042050c3f70bee 0x1352050c0a105ce) (w 0x5442880b9832a 0x33405182a2819b 0xd40a588511246 0xfdc2fb806b113e)) (q (w 0xcd43f240a3802a 0x20c05080a30a16 0x1340108001006a 0x6001872f002a) (w 0xd4027404d8a0e 0x11bc029882e809f 0x248c0f7880f1226 0x4d40a58be9038a))) (q (q (w 0x64401a87d704ce 0x17dc035889f0416 0x54200897507ee 0xb9c2f987f28107) (w 0x7fc0c740a1832a 0x16c401e8191006a 0x20c0a580a10816 0x30428280150416)) (q (w 0x8410580150cd2 0x98c16b84bc807b 0x24e42828b428107 0x2860108191006a) (w 0x13bc21881ed020d 0x18ac02983470f36 0x50c50f83d50dda 0x4d409d814b028e)))) (q (q (q (w 0x14e432587330f1a 0x82c3c881f506ca 0x5401a840112ea 0x14c19a859880a7) (w 0x1ac42fb80a103e2 0x841058a4907ee 0xd400a803d0f22 0x14c01e804e80a7)) (q (w 0xa340658198809f 0x1d8c20885b10192 0x14c027840b0e72 0x134010803d0e66) (w 0xf600080350032 0xf601e85010001 0x1361fb81870041 0xd43c58019074e))) (q (q (w 0x140400a803d1006 0x1eb4000c0030002 0x40c00f830c807b 0x307c26a401f820a) (w 0xf43d481910a0a 0xd40008781002a 0xcd2000c03d13ee 0x1ea428680210172)) (q (w 0xf601a8781002a 0x1e7c01e84ef0ed9 0x83c000403d8a16 0x44768026809f) (w 0x2b344c5405381ee 0x2cc41de8337065e 0xdb40308487134a 0x28607b80010eae))))) (q (q (q (q (w 0xde4051c1650dd9 0x64401a815f0142 0xfb2060c03d0002 0xacc229809f0022) (w 0x160403980628193 0x1434010808f066a 0x40c8875711da 0x16c406080f7007a)) (q (w 0x152047c50b0816 0x1e2437685830092 0x304047878506f2 0x1a142d886430b66) (w 0xd429c840b07ee 0x156285803d0002 0xb9c047c5970001 0x1db202ac50b00aa))) (q (q (w 0x154059800101da 0xf6280803d0a16 0xf202ac159077d 0x2ec000403d8006) (w 0x30659f80008167 0x26e4044824f185d 0x14540c88411062a 0x30400a803d009e)) (q (w 0x2840518780802b 0x102c2d880c1002a 0xc02780350002 0x200ac001060a) (w 0x144c06d404f8762 0xd401e841100a6 0x2cc00a804f0242 0x184000404f8006)))) (q (q (q (w 0x1044031875680a7 0x14c09080010322 0xaf42354061802a 0x1e243c3840b0c86) (w 0x401a80610f26 0x14c090804f007a 0x9340644061802a 0x121c4d28b3108c2)) (q (w 0x23c3ab80db0906 0x401a841101ee 0x14c090804f007a 0xd43ca8061002a) (w 0x1f6401187ea807b 0xf6001803c8047 0x53c410802907e5 0x226c0c48b0707ca))) (q (q (w 0x104407b87570906 0x5401e80530242 0x1cea014c0610002 0xa43c087890c8a) (w 0xf4282803500c2 0x107200ac003002a 0x4ec3dc86f3087e 0xbac17681350296)) (q (w 0xa406284108053 0x400a80030f3a 0x143c52787228003 0x1f042458264802b) (w 0x255c0d240298e46 0x1c8a01ec7d7026a 0x3ca027c20b0336 0x1c4c2858019002a)))))))) (q (q (q (q (q (q (w 0x561fb85f70002 0x6401e85050f59 0x181c28980210a16 0x17b2029c01507ee) (w 0x69c0d4861b002e 0x5c03f86a0802f 0xd428980210cd2 0x142c00a83f70bee)) (q (w 0x384091401580a6 0x52029c5770a6a 0x1fc00b40158a1e 0x8433480350486) (w 0x54282872e802f 0x187441588aa802b 0x64c4d086ea80c3 0x439340898b6e))) (q (q (w 0x26745748060811f 0x87a030c3f70c0e 0x392050c1bd03ba 0x840308a1d01ee) (w 0x1d12051c08f0a1a 0x95c1d188a914fe 0x2ce4cc8ad5053e 0x12da030c0610041)) (q (w 0xe8c53f40c181ee 0x28e28080a2818b 0x99c2cf83c101dd 0x1ac33783f70c0e) (w 0x28e28480a28193 0x1c9c5878ae90c41 0x30450e40cb8002 0x1eb401e80210196)))) (q (q (q (w 0x6439383f70c0e 0x27da060c0a30002 0x640008713009e 0x2ac587844e809f) (w 0x18d417840ab91ea 0x3441ee856906d6 0x25d4035866f0826 0x96435240cb8802)) (q (w 0x843e780cb0746 0x195c01a84090156 0x119c52187a500d6 0x3aa055c40b0c9a) (w 0x30fc21282590566 0xe5c20980d102a6 0x32c1c186a08197 0x2ac283802112a6))) (q (q (w 0xfdc2fb8019006a 0x13c1cb806b0cae 0x1ec452187a90f3e 0x2ac01e89f68157) (w 0xfdc3038019009e 0x8401482c0809f 0x1c4c39682670a0e 0x145a014c4f30002)) (q (w 0xe0c02840ab82ae 0x2ac3d081530856 0x1f3c4a984bf1466 0x1e7c3d48a430f66) (w 0x195c01a87a50e6e 0x1ac283802109e6 0xe5c2838021007a 0x19bc4ba804f0052))))) (q (q (q (q (w 0x1ac20086070b66 0x54281801907ee 0x23a014c0c10146 0x18cc52b404f8a02) (w 0x146044809d0c42 0xb445a833f04d1 0x27600a80510113 0xc744d0801b0e05)) (q (w 0x1eb43fb883d14fe 0x54028809d0147 0x276403804f0052 0xfd40e4810f142d) (w 0x24447a812303ce 0x14c47885d28157 0x23d44ce81d280a7 0x14402740c183fe))) (q (q (w 0x5405180150052 0xa404e8053009e 0xec2f182ae80a3 0x1443ed89450302) (w 0x14342fb802100a6 0x5401a809d07ee 0x1404284804f0052 0x2744212852c8077)) (q (w 0x24422f8797021e 0xd4205864d03fe 0xec00a808f0792 0xf2400a80890052) (w 0x1ba027c0290076 0x179c01086af0116 0x61402783a70fb6 0x13e01d80150052)))) (q (q (q (w 0xd3c2db810f0895 0x193404880c108be 0x401a87270816 0x146014803b002a) (w 0x7fc04887970799 0x23c01a84cd051e 0x13c014801500a2 0x6c4d040518076)) (q (w 0x1fac3ec802314fe 0x24ca029c4010f3e 0x19dc1a0884f14d2 0x190c029883d0fee) (w 0x64000840b0e4e 0x37c4ce80b280a7 0x6c4d080d1056e 0xb14381406f856a))) (q (q (w 0x190c3d687f7107a 0x1a141fb85b30816 0x23c00c806f0a72 0xec00a805100a6) (w 0x13e01d80ad009e 0x141c55d804d1751 0x1f2028c2550566 0x13cc03340538a06)) (q (w 0x64029850300a2 0x197c0a683fa80a3 0x1c6c5948a7f0cee 0x190c326810100a6) (w 0x1c4c38c872d0816 0xeb2029c0010e3e 0x14c4b685030246 0xec027839700a2)))))) (w 0x2c2033c0150052 0xacc0158507001a 0x95400d83511126 0x8e011879e801b))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523743),(1,33),(2,16107659378),(3,12081004679),(5,74960558972546313001975942),(6,479159448337182916105035800930358928351264),(8,12081004691),(10,15034081466),(11,6125867125762062443653614852259878),(12,15705309290),(13,837756952402600033),(14,1892406),(15,193140409412957761349448032266),(16,1425454),(17,1032518163724700995380894203982),(19,15101083762),(20,1008908578830344224),(22,121510666289266),(23,1171591),(24,1035951624186085576),(25,1720455),(26,183),(27,7637699726526800527495),(28,16711540760),(29,1058469070217076768),(30,93697617602721985656709167),(31,15503441950),(33,4746653354684074017435684610555951),(35,7748569343253120401548),(36,940939013525403965817992208413),(37,981901281160552563),(38,783685165947248695),(39,8855446068362226360352),(40,626470506293119346581514895415),(41,5111763977948917843897783518240800),(42,72846267147485090921594994),(44,66195588471883872850862218),(45,12550619289),(47,15101083805),(48,69520097600350353097646135),(49,68009235401678003683598391),(50,8486430115494854254634),(51,8265127740005383856160),(52,14698537099),(53,420),(54,916151800548483178192161366066),(56,102815948431406),(57,123708078530705),(58,4612122917621169643546),(59,8633859946850014077069),(60,9335174024612539809906),(61,124259512303730),(62,1053968771340255346),(64,113261307879439),(65,4612203991212367454255),(66,7158178969948368552070),(67,579425458335449234233570484240),(71,16107651230),(72,14698569842),(73,58827831894054),(74,10551893424771143294983),(75,102816485367922),(79,1139534415615557826),(80,102266259726495),(82,623997043734132912815021883507),(83,12550791327),(84,569520124632220564321810636822),(85,9335169514413627793522),(87,1013426478418354370),(90,139100771524753),(91,76171477094560799264915570),(92,3800277003004276858903),(93,123708951249053),(94,127008291496050),(95,623996740358795194363834056818),(97,9187519003931035844722),(98,4612122917624323768337),(99,94018043199622),(100,563016481592795191),(103,1288047087694594070),(104,53332488618016),(105,8301845566324644954248),(106,623991301077699336354522193946),(113,126458938376337),(115,14697947250),(116,1012721392360838498943123038222),(121,1695790),(122,995394484165582994),(124,450639494108667310295430193177),(126,1139547609553813618),(128,12987070831176561827872),(132,1010265462141227400649450840096),(133,623984043058620032700500926490),(137,14093312050),(138,1080990366620311591),(139,100067571810419),(141,127003392032902),(143,12081029255),(146,170434436194342),(148,132503231922192),(149,70730425570698803507068954),(150,13356005718149585920045),(152,4868357726708844335843326258569242),(153,959382729375531144),(155,1058466323049701515),(156,1139534412461006991),(158,1121528813467484317),(160,139103321997457),(168,102816082665587),(173,10671562899),(174,138553566380055),(187,15033172014),(189,8043622688235273306268),(192,91282164170820652770910246),(193,106665178554525),(194,1139542662825025650),(196,139104395993282),(204,1288047087694594062),(208,842260551895662620),(209,1117024660661403792),(213,113810125045895),(219,1017933924523991154),(225,80273610948643),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(237,873797843311214726),(239,60149737269758787654810196241998233606),(252,50583642456090),(253,126456052433063),(254,104576031414278396255363101),(255,1017933924792713330),(263,123709756661954),(270,129205166907531),(272,13355924648407215857675),(281,120408737988662),(282,13892837511),(287,11543978119),(292,1558296054712647706),(308,1139547059931775090),(310,1085493969134788808),(313,9298276038360434098290),(315,111611101790347),(316,7158178972145177116786),(324,75264155612640805295505522),(332,10133889074),(338,139103926231197),(342,8634062628074497851506),(344,76169927396920719559032864),(354,940939013525403961419945697309),(355,15436726467),(357,102816283836569),(364,1080992561147732067),(370,34458075586179676921987090),(382,1504246261309063182),(384,139103322104002),(386,132506252435650),(389,30225359365397192252907546),(394,17594266599438),(400,436897547668365329),(408,123708078432370),(410,355810211233259546),(412,9335065926126049706098),(421,1466539),(422,2039979),(423,1053963273782313099),(424,7140032177226632345236223594078240),(429,1187886),(430,9335174021312327139442),(438,123709756555409),(442,616566683415326498249984049267),(443,129207449108594),(444,123707273224246),(445,53332488683552),(454,8302030243599738224754),(458,8080606234080112173199),(459,1085496168090648672),(464,16106504208),(472,15101190289),(473,136900943003678),(476,15101141137),(484,1139547611030438002),(488,10268860530),(491,139104933027954),(496,4612231017210392829981),(501,255045873156951779398740230154),(503,544988887400054809),(507,432),(512,416),(517,428),(518,424),(520,17594266632214),(522,30225322453892447301099559),(523,121510196109427),(524,100063209275446),(525,10671513714),(549,871584749212112526213223555104),(556,12765561280205473407005),(558,517972787932479526),(559,14698070130),(563,12987052816778052313120),(566,76171514195260714602004595),(572,5534437603311664840718),(575,563013732344275036),(578,11438062291872790274086),(586,15436898419),(598,108203104088588605979025455),(602,76473450475213952392740979),(608,13208413748962376736809),(611,1139547611030405333),(615,120409543893151),(616,3154460710),(618,56628540203022),(621,134704335839346),(623,563003285104230429),(631,355810211233259542),(633,16980582641),(636,120410080493682),(639,1135039063399170220),(656,871584748658467005220858331168),(668,413),(669,481935743771099215),(670,124258908258418),(673,124259646742642),(675,842273197957398643),(681,8634004047191259602959),(682,136904366006386),(683,1080977170870165519),(685,1135044009322422387),(686,119860794826867),(689,1103481976277581939),(690,1135043461982617780),(695,124259512262770),(696,1121520564580032626),(706,76170591758938245439946782),(707,463914196019830801),(709,134155586986098),(713,12987070831177165439005),(715,123709689544818),(717,1135039055613829235),(721,102816485163122),(727,3481903),(728,3514655),(729,3547451),(732,14094164121),(737,111611101716619),(741,9335169525961721217139),(744,109412029908202684592807978),(751,3547423),(758,8338874179505261527154),(759,120407999996018),(760,139104932823154),(763,3547439),(771,3547447),(772,8486488675487908905074),(773,1135030814645649522),(774,10671497351),(775,37782879876059936313393181),(776,87421510336535),(780,8043618171440365453455),(782,1035908187906162790),(788,1228871),(791,3481935),(792,3514703),(800,29319845682389375690997777),(801,3514715),(803,113810125037703),(806,3514721),(807,1053922586415644778),(812,3481959),(816,3481963),(820,15705358563),(823,3449203),(826,120409074057373),(835,1892398),(836,124259512238194),(838,3416411),(841,1950115267191627798),(847,12550619250),(848,91282533493061179851268110),(856,58830449360938),(861,132503701987442),(868,842273197487636595),(871,195),(880,1058466873409552498),(919,1966134),(924,481917599077490714),(928,927821796849270862),(932,1053945129088696492),(933,87421510361227),(934,1053962723153895571),(939,1013393482733314071),(942,124257364500594),(944,138550546104444),(950,1925166),(956,8043600154838469697559),(958,4612167953620597448730),(1020,463901001343295505),(1022,9298212975317508284491),(1066,14020088509751603503133),(1070,72538648572195291275821096),(1071,10551749296938616569873),(1083,1360145915297783822),(1092,16980386011),(1094,139100771680409),(1096,10671571097),(1097,10671562894),(1099,87421443276936),(1103,3449143),(1108,1134987379708313724),(1114,16980345005),(1117,9335151502766045298844),(1130,113812004135051),(1132,56523997397979358288265270),(1134,102815881175164),(1141,842260551895662682),(1156,8633787858466026315806),(1164,1135030266030686301),(1165,138554573168849),(1169,8486484158686758821927),(1171,12550840474),(1173,1396179110363324454),(1178,9298275992726473170974),(1183,1360130521329614865),(1186,8486511180284925698087),(1192,711647911263723535),(1196,927828394320977935),(1210,3416427),(1221,7822122132917426733192),(1222,120407194755214),(1229,1035935120370294823),(1230,1302663),(1232,1080987069696835665),(1240,1360143716006092814),(1248,120410617782426),(1264,856730678146176996341057290266),(1272,139100771745964),(1275,1974318),(1281,1139534415615557660),(1290,986403780672577675),(1291,16644472984),(1294,10671538315),(1296,10551893412126692425745),(1297,9150593952648576835612),(1316,8634112154473641828406),(1324,1080987619453108368),(1327,680007),(1339,15503450247),(1341,127007687123079),(1343,563003285842821152),(1344,120409073991837),(1352,12550750355),(1353,1080987619452698768),(1354,11543978038),(1356,13892829214),(1357,711654512695975969),(1358,13892763783),(1361,13651113095330338922551),(1362,106665178554522),(1364,873796744135131270),(1379,67707889381477186628796509),(1384,102266662166586),(1386,1135026963334570077),(1396,1302675),(1417,1139544862251368620),(1419,1135028616763613340),(1420,1135030815786868892),(1421,945855987910377618),(1434,132503232036894),(1438,100067638911030),(1439,15101288605),(1442,87421443252359),(1447,7600761199081552486428),(1449,1035941177415876742),(1453,827020116169976890161529176111),(1457,132503365402640),(1460,139104395952301),(1463,15235186860),(1477,113261778665550),(1478,8486430115490425069607),(1497,13651108582381641228307),(1504,8634112112688173015079),(1529,8043708210992957235217),(1543,981871590655615111),(1552,1139544862251368629),(1561,119858848432218),(1569,98967590404112),(1571,9298275989428407902297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xae44886191125 0x106c015825906a1 0x14c205864d001a 0x30ca006c39700a2) (w 0x4a45c58761018a 0x6e12a801b056a 0xad412a82591885 0x100406880230746)) (q (w 0x19c006801b15aa 0x13c1cb805100a6 0x3601480150076 0x140400dc0350f2a) (w 0xd41d18b628047 0x1a8c20383208053 0x1e6454a82590d96 0x1e2c39784f304aa))) (q (q (w 0xd400a800d0f0e 0x9ac5d987388077 0x884049808307d6 0x1e445248021025a) (w 0xd43c685030a0e 0x10044ba806b0cde 0x1e0401d879b0036 0x3401180190f0e)) (q (w 0x9a200dc035002a 0x193454a82590896 0x1e2c27982550816 0x8ca011c72f006a) (w 0xee01a800d0036 0xec3c4802914fd 0x1e6c39787870f16 0x3400a801b0046)))) (q (q (q (w 0xf2006c6cf006a 0x24a00ac3f70c0e 0x144c010850f1336 0x1bfc04589b08037) (w 0x1bd2011c6f50d36 0x1b0434d8a230642 0x311c21a85208053 0x27da014c2b10052)) (q (w 0x1934014403b8416 0x4401540298816 0x120c2ae80308023 0xc6444850b090e) (w 0x23c05583770905 0x24aa018c00d0062 0xfdc303803d1782 0x13c3ce8300809f))) (q (q (w 0x14604785130042 0x6e3ce801b0f8d 0x14400d8339090d 0x4412681388037) (w 0x4615988930056 0x121c444855d013d 0x13c3d6402b8906 0x109422c8a02809f)) (q (w 0x1edc3e384830682 0xac179879d0f72 0x6c20586431112 0x6140088a168037) (w 0x23c00d807d054a 0x24c2a982428023 0x4200dc3f70bee 0xd72008c00d0062))))) (q (q (q (q (w 0x121c0a0848306ea 0xc6285802b858e 0x4436783010055 0x10fc3054011801a) (w 0x2a4a015c6e10c12 0x246c2734051821e 0x170c20b8057008e 0x43c241874b0136)) (q (w 0x287408781a3143a 0x23c28680610142 0x440068027092a 0x139c11b84fe808f) (w 0x4c17582f5018e 0x261778009001e 0x2a8a007c011008e 0x1c4c3918909126a))) (q (q (w 0x144c0278020808f 0x1ac3378001008e 0x14e01a866903fe 0x1c6c16280bb0dcd) (w 0x4389872d0e4a 0xfdc2d9840b0c86 0x14e02985390d0a 0x144c010804f004d)) (q (w 0x99c036405380a6 0x19bc33481ff0f5a 0x16e202bc03500d6 0x22442418331082e) (w 0x2c6452c405180a2 0x13c010824f00be 0x15c00080530e4e 0x1f2c02980570b2e)))) (q (q (q (w 0x3e008800d001e 0x24ac3cf85870d49 0x181c286802103de 0xac1b6850b07ee) (w 0x120a027c8290a16 0x38c029c48706ea 0x13c28585970a16 0x14c03e40098012)) (q (w 0x13e004836d041e 0x181c2fb8485002d 0x1bfa00bc51307ee 0x1ea4413882f058a) (w 0x8400b81ef1246 0x190c01a80bb0a26 0x1a141fb85b30816 0x13c04780090a72))) (q (q (w 0x2402980e30013 0x26004804f0b2e 0x34008800f0f96 0x460068189001f) (w 0x1404283804d0f8d 0x4400bc79d0f8a 0x14040074011801e 0x141403d8596809b)) (q (w 0x4035866f008e 0x4940d440478cd2 0x194350807f047a 0x17dc283802104b2) (w 0x11c28283f70c0e 0x3c006804d006a 0x2c5c13640118022 0x13cc09e8483060a)))))) (q (q (q (q (q (w 0x3c0088017008f 0x8ec0fd400f801a 0x5e10d80208023 0x82026c23b0161) (w 0x8ec28a404f8432 0x17e123802080af 0x82030c23b04b5 0x8ec03b4065823e)) (q (w 0x1be11d874880cf 0x8203bc23b0345 0x8ec25a407b82a2 0x20e042802080fb) (w 0x82042c0a70041 0xe401040898766 0x21dc04080608043 0x36001800c8073))) (q (q (w 0x186001850f001d 0x1424007c003001d 0x14c15a8ad08103 0x3a049c061001a) (w 0xf4418409b8d0e 0x23c1fb86070136 0x14204ec7ad0102 0x285c006808f00c2)) (q (w 0x276040809d030a 0x27604e81890019 0x1f1c2f6803d0135 0xbb4009879d0e2e) (w 0xfdc303809d05de 0x601a80810002 0xf441a80c9106d 0x41fb86070d0e)))) (q (q (q (w 0x1eb4040800f011e 0x69420a82988027 0xc2c04581350482 0xfdc2fb801b0d6e) (w 0xb7440980610fc6 0x2043808001106e 0x23c59f87ad06da 0x6006800f0d0e)) (q (w 0xfdc2fb836d0071 0x1a1c3d6800100c2 0x165a000c00d001e 0x4009800d00c2) (w 0x1f2a000c00f0a06 0x600780010a06 0x1840a080530791 0x3e000800d0102))) (q (q (w 0x18400680530001 0x4004836d0186 0x2009c00f001a 0x18400985970126) (w 0x204418401b801a 0x1a1c00a85968073 0x4007800900c2 0x4c00d800d011e)) (q (w 0x140c02340098072 0x1b3c000800d0012 0x263c2802a8003 0x3e01a80010f29) (w 0x7f43c340138a02 0x1e6c44483010f12 0x1e14241842507c2 0xd43c983790dda))))) (q (q (q (q (w 0x343c28188802b 0x106200dc001006a 0x3c00d879b058a 0x1a1432185b3002a) (w 0x1e4c29c840b07ee 0x1bb43c087990026 0xd4000800d06f2 0x4c018800c8027)) (q (w 0x142c1b680a4802b 0x190c2d980490f12 0x121c20583f70d0a 0x1e143c085390906) (w 0x4c00683790dda 0xd400080150f36 0x165c01a80088037 0x400a801b0a16))) (q (q (w 0x1e22004c501001a 0x1e1c3cd803b0c1e 0x3c28284f3060a 0x1e0400980090f26) (w 0x41bc86ed0f0a 0x3a000c00d006a 0x11b2000c0010a06 0x2624384830ab6)) (q (w 0x2172006c2d91051 0xaec000400f89da 0x1600280008027 0x5600080710b95) (w 0x2a4400dc5631625 0x400a86c9059a 0x97403640158eda 0x4035866f0cea)))) (q (q (q (w 0x1ac41c080e88057 0x20f4006810909be 0x1d4c40b87e50e4e 0x177c29c864b0f2a) (w 0xd6c54d403187ee 0x1c0c41d80310073 0x80c00c81770056 0x2a04000402b81e6)) (q (w 0x21541fe800e8063 0x119c2c984c104c2 0x34036859b0202 0x1e543f28829107a) (w 0x196429c86850c96 0x20ec035866f081a 0x3cc01887030072 0x54015801902ee))) (q (q (w 0x6d4010400f8eda 0x415a89f08043 0xc61a6800e8057 0xe8201cc2d10001) (w 0xe409a87e51442 0x5dc01080f30062 0x3c1fb85df0112 0x8604b8000801f)) (q (w 0x2018c2150001 0x9e40004017802e 0xf60b780008077 0x2023c16d0001) (w 0x5ac000404982c2 0x2060b3800080c3 0x2045c2c90001 0x58c000408f82aa))))))) (q (q (q (q (q (q (w 0x25e16680008127 0x204dc2cf0001 0x13c000407180e2 0x2761098000809f) (w 0x204fc8d90001 0x23ac00040a1911a 0x29610e80008147 0x2053ca910001)) (q (w 0x15c400040ab942a 0x2c65528000815b 0x2059c9270001 0x68400040c1826e) (w 0x3160c180008187 0x2064c17b0001 0x133c00040cb8a8e 0x35e46e8000819b))) (q (q (w 0x2037c06f0001 0x1aec00040d98e9a 0x37e34f800081b7 0x2070c75d0001) (w 0xb2c00040e38b46 0x1ee03d800081cb 0x203ec07d0001 0x16c00040838106)) (q (w 0x2d605a800080b7 0x2042c0850001 0x4c0ef40e991aa 0x602c80008027) (w 0x3cc344808b0559 0x3c3b68669009e 0x15bc01980be809f 0xd3a02cc091036e)))) (q (q (q (w 0x24402c85650a86 0xea02cc56f0b16 0x1a2401c803d01ce 0x13c007876d0cd2) (w 0x1b2007c9f7006a 0xd42027c06b0cde 0x13c12e80e506b6 0xc3b685390c96)) (q (w 0x3c00a80f3100e 0x20c0718064802b 0x5c334801501c2 0xd6c09840158072) (w 0x3cc3b681350e4e 0x25a00ac00f002a 0x5200dc0a70036 0xaa00ac1770006))) (q (q (w 0xae00a803900e2 0x3dc1fa84c70095 0xfdc2ef8135019e 0x3cc01580fd0112) (w 0x4a00ac015001e 0x343f28831012a 0x1db403a81450292 0x103433083f70bbe)) (q (w 0x1c9c3ca883d0fee 0x3c00a80f3000a 0x364fb81770006 0x3e24f849d08fd) (w 0x1d02006c0350019 0x4d406180a30efa 0x32009c0930102 0x17c01c400d810a))))) (q (q (q (q (w 0x1c642e8871a802b 0xca015c7230e4a 0x1ae4020898b0266 0x104451080f70eae) (w 0x1f94393840b0b62 0x20c4fb804b8f2a 0x4d40068049008e 0x2d4a027c0f3002a)) (q (w 0x1ae403983b9181e 0x102c2d887e51442 0xac09a841101ee 0x13c4fb840d0cc2) (w 0x34101801701e6 0x12c0ed4017802a 0xf409a800d0196 0x12400b80f3008e))) (q (q (w 0x6a015c9f7002a 0x5e3b6801700f6 0x4d4006815d0821 0x1c9c00b802b002a) (w 0x27dc002400d93ee 0xd40428003001a 0x11c01e861c801b 0x36343800c802b)) (q (w 0x34431882fd0fb5 0xd2c04d40178816 0x1fe435f401b8196 0xae3cd872d105e) (w 0x16c418a80b90331 0x2cc00d40498816 0x1bc14a8c208037 0xc9400f404b83ba)))) (q (q (q (w 0x10342d78240809f 0x664285855680bf 0x4d4280840b0b62 0x1404393800d0036) (w 0x104008803680cb 0x200c05d80628023 0x1b6c008801501aa 0x217c19a87e10d6a)) (q (w 0x1fc20880ff01ee 0x3420585b10332 0x70c00f4011826a 0x193c02184ad064a) (w 0xf454e840d0cb2 0x104407b8335008e 0x102c2d88199011a 0x18a422e4015826a))) (q (q (w 0x7bc07b815d0032 0x4409a8411002a 0x56006801b00ca 0x1cfc256804f08b9) (w 0x440f780150fc6 0x104419a840d0cb2 0x102c2d88199011a 0x3400d813500ca)) (q (w 0x254200aca990023 0x1c9c00684d504b2 0x4439180150e32 0x1ad405a86da8023) (w 0x1f406e8116802b 0x32c10184d0803f 0xde0f7801f0096 0x104442f80ff002a)))))) (q (q (q (q (q (w 0x341fb85df026a 0x5401b8722802b 0x194006801b0022 0x5628287948023) (w 0x4438883350f0e 0x46006801b026a 0x4d401c820300bd 0x3420585b10332)) (q (w 0x44281800d0aae 0x143c00885030e4e 0x4600180350022 0x263200dc1cf0071) (w 0x2aa404d4037872a 0x6043ed404180d2 0x17dc48c80d1022a 0x42023c9a107ee))) (q (q (w 0x73c04b404f8162 0x13c049808103a2 0x10b4068405f8022 0x251449f40638fee) (w 0x8c03187db0d5e 0x23c28089a10f2a 0x18400683f70bee 0x183401a804f14ee)) (q (w 0x15a011c01100be 0x2fca00fc035003e 0xc1c1e0808703f2 0x4ac06883f907ea) (w 0x1834011801f1232 0xd40068a77023a 0x13c030808f026a 0x142c00fc05f0022)))) (q (q (q (w 0x26c01b81d08047 0xde0d580690082 0x2b1c0218a5f03f1 0x23c04081350146) (w 0x8d428780610126 0x44006804f0046 0x7e001801f006a 0x22a2004c5010011)) (q (w 0x24c040864f0026 0x62402980768027 0x8e00f800d0282 0x8c2848009003d) (w 0x10612a80068013 0x14c15a8253000d 0x13c01180090026 0x4c0208011003e))) (q (q (w 0x4402782b50012 0x20400540098046 0x4401a804f0126 0x26008899d0012) (w 0x4400f818900a1 0x73c065400b8012 0x4402780930102 0x8e00482b3006a)) (q (w 0x8c11f80310195 0x8e00482b3006a 0x4340d4802501a5 0xacc00580230026) (w 0x44027801f0012 0xad401a80ca8013 0x1414004400b869a 0x3400583b100ee))))) (q (q (q (q (w 0x225a005c009003e 0x120c58c804501ea 0xc0432381db0762 0x23c04980090016) (w 0x7c027808100c2 0x13bc00640098022 0x2403c400b81fe 0x47406380008023)) (q (w 0x244574845f0182 0x9dc156400180c2 0x44a00fc06109f2 0x1634037825d09b6) (w 0x8e004800d04aa 0x12012c00900a9 0xb2018c0090a02 0x4600485f10022))) (q (q (w 0x44006804b142d 0x285a008c0310a06 0x15c00480db09e6 0x46018800d0022) (w 0xfdc27786930fc1 0x3fc2848041801a 0x122021c5010e4e 0x1b4436d80458132)) (q (w 0x3428487270086 0x140401a87950a02 0x10607f80408087 0x1f92025c0911635) (w 0x140c36f85030016 0xd4281803f0f2a 0x38401a804a8017 0x10ac1a08478807f)))) (q (q (q (w 0x3fc3bc86e50daa 0xd401f84ef01ee 0x2c33480090022 0x10c00c800d0132) (w 0x15c01f80248023 0x96334800d0012 0x4600580430022 0x2c00880410da1)) (q (w 0x106401a80f88023 0x943c5403f806a 0x443c386cb007e 0x10c004800b006a) (w 0x2c02b80db166a 0x2e00680430012 0x4600485030009 0x3fc208813501bd))) (q (q (w 0x2c28286df0012 0x5400585050e4e 0x12005c00b006a 0x9600480158a0a) (w 0x2f404889c10511 0x165a01fc0610012 0x6004850b0002 0x1063f587fd16b5)) (q (w 0x15541eb858b1175 0x18401b801e8087 0x4fc17240378012 0x1a6429d877d07fe) (w 0xc9c1d1839f0d5a 0x6c01786108097 0x2e2c01c809d0542 0x2d3c007804b171a)))))))) (q (q (q (q (q (w 0x227c31782590082 0x1ac20680d106f6 0x3840568019006a 0x19a402180371232) (w 0x2402b800b018a 0x6e018800d0022 0x3c02582490fb1 0xcc4f08b4f0782)) (q (w 0xdec009868d0c1a 0x6c09a840101a2 0x10c01b89190032 0x31401880110cd2) (w 0x2a2007c0090016 0xfd429e80f704ba 0x1f6c3f6853b0782 0x3400c8035001e))) (q (q (w 0x19a402180371232 0x2c06280310022 0x3e00480150012 0x7a009c0090009) (w 0x251414e401b8012 0x7c12c8028803f 0xb4011827304ba 0xd400980db0036)) (q (w 0x34035889f018a 0xc4007800b0022 0x3e00480150012 0x24287803f0b2d) (w 0x120c057838c8023 0x19a400484870aaa 0x165a008c0010022 0x2da009c0090036)))) (q (q (q (w 0x4c0748301046a 0x440048ae90002 0x1e52000c00b001e 0x3e01a80010a02) (w 0x1902008c0351679 0x1428287870682 0x3405680110d46 0x1e2c1198789085a)) (q (w 0xd400480c50dda 0x141f78798800b 0x7400780190cd2 0x1b2c1198789085a) (w 0x2400580c50dda 0x1600080350f16 0x2400082330b2d 0x27a002c035000a))) (q (q (w 0x2ba4002837f046a 0x60058001006a 0x2002c02100dd 0x1143f940018006) (w 0x42c3ec400b8fb2 0xf42f78038801f 0x29ec08d40118012 0x406c80910022)) (q (w 0x282009c0090a12 0x4c0168001116a 0x44401d40138012 0x244008868907ea) (w 0x35a008c0090002 0x15c008802d16d2 0x3400980310cd2 0x5400480010af2))))) (q (q (q (q (w 0xadc00040118012 0x94c0028b6e8027 0x4c02c8009001a 0x14240048011006a) (w 0x109419d8016800b 0x29ec0e9834f0156 0x4001809100b2 0x142406c8011006a)) (q (w 0x144d0800d12b2 0x1600980090a06 0x16200ac23f0001 0x2400286690026) (w 0x1601a80110062 0x412982b30191 0x94c00a4017800a 0xf4400b80a5016e))) (q (q (w 0x4400980010012 0x4401a80468027 0x29fc4014015801a 0x2564015800b0092) (w 0x4c3ca87271342 0x44002800d0a12 0x2e2808003006a 0x3401c80670319)) (q (w 0x4d419a800e8027 0x24006802d0026 0x44002800b0e4e 0x9640018807002e) (w 0x66409a805a8017 0x102c2d8800b12b2 0x1612007c001001a 0x1c7434e87190746)))) (q (q (w 0x2c0088005001e 0x2e06680058006 0x224402e82b7016d 0x2d140ad80091126) (w 0x3e00280110002 0x246428480d10255 0x268406280110016 0x40078891026a)) (q (w 0x140628015000a 0xe001800f0016 0x20406d80070099 0x2400688911126) (w 0xc007800104aa 0x240138025000a 0xd9e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h55 h56 h59 h61 h80 h94 h95 h96 h107 h108 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s2574694 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4134,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z986 18),Z2239,Z3575⟩,⟨Z303,Z1280,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3866⟩,⟨Z520,(R u98 Z1740 98),(R u127 (R u119 Z2834 119) 127),Z3956⟩,⟨Z694,Z1962,(R Z3198 u61 61),Z4034⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4150,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1071,(R (R Z2326 u111 111) u125 125),Z3637⟩,⟨Z333,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3900⟩,⟨(R u107 Z558 107),(R u34 Z1800 34),Z2920,Z3974⟩,⟨(R (R Z771 u80 80) u95 95),Z2016,Z3319,Z4055⟩⟩,⟨⟨⟨Z172,Z4166,Z172,Z172⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),Z2361,Z3738⟩,⟨(R Z401 u80 80),(R (R Z1469 u31 31) u61 61),Z2656,Z3918⟩,⟨Z628,Z1866,Z2966,Z3994⟩,⟨(R Z801 u32 32),Z2064,Z3412,Z4090⟩⟩,⟨⟨(R u65 Z233 65),Z1239,Z2380,Z3806⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1663 1) 34),(R u119 Z2730 119),Z3937⟩,⟨Z654,(R u34 Z1906 34),Z3015,Z4016⟩,⟨(R u82 Z914 82),(R u34 Z2135 34),Z3469,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4138,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,Z2276,Z3589⟩,⟨Z309,Z1286,Z2488,Z3875⟩,⟨Z539,Z1752,(R u127 (R u119 Z2843 119) 127),Z3960⟩,⟨(R Z719 u80 80),(R Z1983 u55 55),(R (R Z3224 u125 125) u128 128),Z4040⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4154 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1083 18),Z2331,Z3665⟩,⟨Z341,(R u92 Z1375 92),Z2594,Z3905⟩,⟨Z574,(R u34 Z1811 34),(R (R Z2935 u59 59) u61 61),Z3978⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2041,Z3327,Z4059⟩⟩,⟨⟨Z194,(R u88 Z1161 88),Z2365,Z3756⟩,⟨(R u1 Z420 1),Z1490,Z2681,Z3922⟩,⟨Z633,Z1877,Z2977,Z4003⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2088 u43 43),Z3432,(R Z4095 u56 56)⟩⟩,⟨⟨Z244,Z1251,(R u63 Z2392 63),Z3830⟩,⟨Z471,(R u98 (R u65 Z1689 65) 98),Z2753,Z3942⟩,⟨Z659,(R u34 Z1917 34),Z3085,Z4021⟩,⟨Z924,(R u98 Z2152 98),Z3496,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1051,(R Z2300 u61 61),Z3596⟩,⟨Z316,(R u18 Z1306 18),Z2513,Z3883⟩,⟨(R u107 Z547 107),(R u107 Z1777 107),(R u127 (R u119 Z2850 119) 127),Z3964⟩,⟨Z724,(R u119 Z1994 119),(R (R Z3229 u94 94) u128 128),Z4044⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4158 u56 56),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1108 82),Z2341,Z3686⟩,⟨Z349,(R u96 (R u92 Z1427 92) 96),(R (R Z2620 u55 55) u59 59),Z3910⟩,⟨(R u92 Z599 92),(R u98 Z1828 98),Z2948,Z3982⟩,⟨Z781,Z2046,Z3337,Z4063⟩⟩,⟨⟨(R u1 Z211 1),(R u96 (R u88 Z1217 88) 96),Z2370,Z3764⟩,⟨(R u1 Z426 1),(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2699 u84 84),Z3928⟩,⟨Z645,Z1888,Z2992,Z4008⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z2103 107),Z3445,Z4099⟩⟩,⟨⟨(R Z273 u2 2),Z1260,Z2435,Z3842⟩,⟨Z497,(R u34 (R Z1729 u2 2) 34),(R Z2779 u56 56),Z3947⟩,⟨Z665,(R u98 Z1937 98),(R (R Z3096 u28 28) u59 59),Z4026⟩,⟨Z936,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3539,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4146 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1063,Z2320,Z3620⟩,⟨Z320,(R u92 (R u82 Z1329 82) 92),(R u34 (R u18 Z2551 18) 34),Z3895⟩,⟨(R u107 Z554 107),(R u107 Z1790 107),(R u119 Z2891 119),Z3969⟩,⟨(R Z748 u31 31),(R u119 Z2003 119),(R u63 Z3267 63),Z4048⟩⟩,⟨⟨⟨Z141,(R Z4162 u56 56),Z141,Z141⟩,(R u82 Z1121 82),Z2356,Z3706⟩,⟨(R u88 Z382 88),(R u92 (R Z1444 u84 84) 92),(R u119 Z2633 119),(R Z3914 u56 56)⟩,⟨Z620,(R Z1850 u108 108),(R (R Z2961 u123 123) u125 125),Z3986⟩,⟨Z788,Z2055,Z3368,Z4084⟩⟩,⟨⟨(R u65 Z226 65),(R u96 (R u88 Z1228 88) 96),Z2376,Z3789⟩,⟨(R u65 Z446 65),Z1508,(R (R Z2722 u55 55) u61 61),Z3933⟩,⟨Z650,Z1900,Z2998,Z4012⟩,⟨(R u82 Z902 82),(R u34 Z2119 34),Z3463,Z4104⟩⟩,⟨⟨Z293,Z1268,Z2457,Z3858⟩,⟨Z513,(R u98 Z1735 98),Z2793,Z3952⟩,⟨Z669,(R u98 Z1944 98),Z3177,(R Z4030 u56 56)⟩,⟨(R Z964 u84 84),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3553,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4135,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,Z2240,Z3577⟩,⟨Z306,Z1282,(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3868⟩,⟨Z524,(R u98 Z1742 98),(R u127 (R u119 Z2837 119) 127),(R Z3957 u56 56)⟩,⟨Z695,Z1965,(R Z3200 u61 61),Z4036⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4151,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1072,(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨Z334,(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3901⟩,⟨Z559,(R u34 Z1801 34),Z2922,Z3975⟩,⟨(R (R Z772 u80 80) u111 111),Z2020,Z3321,Z4056⟩⟩,⟨⟨⟨Z185,Z4167,Z185,Z185⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),Z2362,Z3739⟩,⟨Z406,(R (R Z1470 u31 31) u61 61),(R Z2670 u56 56),Z3919⟩,⟨Z630,Z1867,Z2968,Z3997⟩,⟨Z830,Z2070,Z3415,Z4091⟩⟩,⟨⟨(R u65 Z237 65),Z1242,Z2381,Z3810⟩,⟨Z455,(R u34 (R u1 Z1666 1) 34),(R u119 Z2738 119),Z3938⟩,⟨Z656,(R u34 Z1910 34),Z3016,Z4017⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u34 Z2137 34),Z3488,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4139,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1038,Z2283,Z3591⟩,⟨Z310,Z1288,Z2499,Z3880⟩,⟨(R u107 Z542 107),Z1765,(R u127 (R u119 Z2846 119) 127),Z3961⟩,⟨(R (R Z720 u80 80) u94 94),(R Z1984 u55 55),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4041⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4155,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1093 18),Z2332,Z3670⟩,⟨Z343,(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3906⟩,⟨(R Z588 u28 28),(R u34 Z1812 34),(R (R Z2938 u59 59) u61 61),Z3979⟩,⟨(R (R Z776 u95 95) u111 111),Z2042,Z3328,Z4060⟩⟩,⟨⟨(R u1 Z205 1),(R u119 (R u88 Z1165 88) 119),Z2367,Z3758⟩,⟨(R u1 Z421 1),(R (R Z1494 u94 94) u95 95),Z2690,Z3923⟩,⟨Z634,Z1880,Z2978,Z4004⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z2091 107),Z3434,(R Z4096 u56 56)⟩⟩,⟨⟨Z249,Z1254,(R u63 Z2396 63),Z3833⟩,⟨Z472,(R u98 (R u65 Z1692 65) 98),Z2761,Z3943⟩,⟨Z660,(R u34 Z1922 34),Z3088,Z4022⟩,⟨Z926,(R u98 Z2160 98),Z3500,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4143,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,(R Z2302 u61 61),Z3598⟩,⟨Z317,(R u92 (R u82 Z1316 82) 92),Z2537,Z3884⟩,⟨(R u107 Z548 107),(R u107 Z1780 107),(R u127 (R u119 Z2852 119) 127),Z3965⟩,⟨Z726,(R u119 Z1996 119),(R u63 Z3235 63),Z4045⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4159,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1109 82),Z2343,Z3691⟩,⟨Z353,(R u96 (R u92 Z1432 92) 96),(R u119 Z2621 119),Z3911⟩,⟨(R (R Z613 u80 80) u108 108),(R u98 Z1829 98),Z2958,Z3983⟩,⟨Z782,Z2051,Z3339,Z4064⟩⟩,⟨⟨Z218,(R u96 (R u88 Z1222 88) 96),Z2371,Z3773⟩,⟨(R u65 Z437 65),(R (R Z1499 u95 95) u125 125),Z2700,Z3930⟩,⟨Z646,Z1892,Z2994,(R Z4009 u56 56)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u107 Z2106 107),Z3452,Z4100⟩⟩,⟨⟨Z275,Z1262,Z2446,Z3847⟩,⟨(R Z509 u66 66),(R u98 Z1730 98),Z2781,Z3948⟩,⟨Z666,(R u98 Z1938 98),(R Z3097 u28 28),Z4027⟩,⟨Z937,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3540,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4147,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1064,(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨Z328,Z1355,(R u34 (R u18 Z2557 18) 34),Z3896⟩,⟨Z555,(R u107 Z1792 107),(R u119 (R u88 Z2895 88) 119),Z3971⟩,⟨(R Z749 u31 31),(R Z2006 u111 111),(R u63 Z3270 63),Z4049⟩⟩,⟨⟨⟨Z146,(R Z4163 u56 56),Z146,Z146⟩,Z1129,Z2357,Z3733⟩,⟨Z386,Z1447,(R u119 Z2639 119),Z3915⟩,⟨Z621,Z1852,(R Z2963 u125 125),Z3990⟩,⟨Z790,Z2057,Z3380,Z4085⟩⟩,⟨⟨(R u65 Z227 65),(R u88 (R Z1231 u84 84) 88),Z2377,Z3794⟩,⟨(R u65 Z447 65),Z1509,(R (R Z2724 u55 55) u61 61),Z3934⟩,⟨Z651,Z1901,Z3003,Z4013⟩,⟨(R u82 Z903 82),(R u34 Z2125 34),Z3464,Z4105⟩⟩,⟨⟨(R Z296 u66 66),Z1273,Z2458,Z3860⟩,⟨Z515,(R u98 Z1736 98),Z2794,Z3953⟩,⟨Z670,(R u98 Z1948 98),Z3194,Z4031⟩,⟨(R Z965 u84 84),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3559,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,Z2241,Z3578⟩,⟨Z307,Z1283,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3873⟩,⟨Z529,(R u98 (R Z1745 u66 66) 98),(R u127 (R u119 Z2840 119) 127),Z3958⟩,⟨Z704,(R Z1979 u55 55),(R Z3201 u61 61),Z4037⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4152,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,Z2329,Z3641⟩,⟨Z335,(R u92 Z1369 92),(R u98 (R u82 Z2586 82) 98),Z3902⟩,⟨Z565,(R u34 Z1802 34),(R (R Z2933 u59 59) u61 61),Z3976⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z2034 u56 56),Z3323,Z4057⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1155 u31 31) u55 55),Z2363,Z3741⟩,⟨(R u1 Z411 1),(R (R Z1471 u31 31) u61 61),(R Z2673 u56 56),Z3920⟩,⟨Z631,Z1868,Z2969,Z3998⟩,⟨(R u18 (R u1 Z833 1) 18),Z2083,Z3417,Z4092⟩⟩,⟨⟨(R u65 Z238 65),Z1247,(R u63 Z2385 63),Z3813⟩,⟨Z459,(R u34 (R u1 Z1668 1) 34),(R u119 Z2739 119),Z3939⟩,⟨Z657,(R u34 Z1911 34),Z3017,Z4018⟩,⟨Z917,(R u98 Z2148 98),Z3489,(R Z4110 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4140,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1043,(R Z2297 u61 61),Z3594⟩,⟨Z314,(R u18 Z1293 18),Z2511,Z3881⟩,⟨Z543,(R Z1768 u43 43),(R u127 (R u119 Z2847 119) 127),Z3962⟩,⟨(R (R Z721 u80 80) u94 94),(R u119 Z1987 119),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4042⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1094 18),Z2333,Z3680⟩,⟨Z344,(R u96 (R u92 Z1421 92) 96),(R (R Z2616 u55 55) u59 59),Z3908⟩,⟨(R Z590 u28 28),(R u34 Z1815 34),Z2946,Z3980⟩,⟨Z778,Z2044,Z3333,(R Z4061 u56 56)⟩⟩,⟨⟨(R u1 Z206 1),(R u96 (R u88 Z1210 88) 96),Z2368,Z3762⟩,⟨(R u1 Z423 1),(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2695 u84 84),Z3924⟩,⟨Z637,Z1882,Z2990,Z4006⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z2093 107),Z3437,Z4097⟩⟩,⟨⟨Z261,Z1256,(R u63 Z2398 63),Z3835⟩,⟨(R Z484 u2 2),(R u98 (R u65 Z1694 65) 98),Z2762,Z3944⟩,⟨Z663,(R u98 Z1932 98),(R (R Z3093 u28 28) u59 59),Z4024⟩,⟨Z934,(R u98 Z2161 98),Z3524,Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4144,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1058,Z2307,Z3603⟩,⟨Z318,(R u82 Z1323 82),Z2538,Z3885⟩,⟨Z550,(R u107 Z1781 107),(R u119 Z2855 119),Z3967⟩,⟨Z735,Z1997,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4046 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u88 (R u82 Z1114 82) 88),Z2345,Z3697⟩,⟨(R Z377 u24 24),(R u96 (R u92 Z1433 92) 96),Z2623,Z3912⟩,⟨Z618,(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),Z3984⟩,⟨Z784,Z2052,Z3341,Z4079⟩⟩,⟨⟨(R u65 Z221 65),(R u96 (R u88 Z1223 88) 96),Z2374,Z3774⟩,⟨(R u65 Z440 65),Z1506,Z2710,Z3931⟩,⟨Z647,Z1893,Z2995,(R Z4010 u56 56)⟩,⟨(R u18 Z891 18),Z2109,Z3460,Z4101⟩⟩,⟨⟨Z281,Z1265,Z2448,Z3848⟩,⟨(R Z510 u66 66),(R u98 Z1731 98),Z2787,Z3949⟩,⟨Z667,(R u98 Z1942 98),(R u92 Z3112 92),Z4028⟩,⟨Z940,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3542,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4148,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1069,(R Z2324 u111 111),Z3633⟩,⟨Z330,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3897⟩,⟨(R u107 Z556 107),Z1795,(R u88 Z2901 88),Z3972⟩,⟨(R Z750 u31 31),Z2011,Z3317,Z4052⟩⟩,⟨⟨⟨Z159,(R Z4164 u56 56),Z159,Z159⟩,Z1141,Z2358,Z3735⟩,⟨(R u88 Z389 88),Z1453,(R Z2644 u123 123),Z3916⟩,⟨Z622,Z1854,(R (R Z2964 u123 123) u125 125),Z3992⟩,⟨Z792,Z2060,Z3395,Z4086⟩⟩,⟨⟨(R u65 Z231 65),Z1235,Z2378,Z3795⟩,⟨(R u65 Z449 65),Z1510,(R (R Z2726 u55 55) u61 61),Z3935⟩,⟨Z652,Z1903,Z3004,Z4014⟩,⟨(R u82 Z910 82),(R u34 Z2128 34),Z3465,Z4106⟩⟩,⟨⟨(R Z298 u66 66),Z1274,Z2459,Z3861⟩,⟨Z517,(R u98 Z1737 98),Z2802,Z3954⟩,⟨Z671,(R u98 Z1949 98),Z3195,Z4032⟩,⟨(R Z966 u84 84),Z2235,Z3560,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4137 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,Z2242,Z3579⟩,⟨Z308,Z1285,(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3874⟩,⟨(R Z536 u43 43),Z1746,(R u127 (R u119 Z2841 119) 127),Z3959⟩,⟨(R (R Z718 u80 80) u94 94),(R Z1982 u55 55),Z3220,Z4038⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4153,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1081 18),Z2330,Z3644⟩,⟨Z340,(R u92 Z1370 92),(R u98 (R u82 Z2587 82) 98),Z3904⟩,⟨Z572,(R u34 Z1810 34),(R (R Z2934 u59 59) u61 61),(R Z3977 u56 56)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2039,Z3325,Z4058⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u119 (R u88 Z1159 88) 119),Z2364,Z3745⟩,⟨(R u1 Z414 1),(R (R Z1473 u31 31) u61 61),Z2678,Z3921⟩,⟨Z632,Z1874,Z2971,Z4000⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2086 u43 43),Z3424,Z4094⟩⟩,⟨⟨(R u65 Z239 65),Z1248,(R u63 Z2390 63),Z3823⟩,⟨Z460,(R u34 (R u1 Z1669 1) 34),(R Z2751 u125 125),Z3940⟩,⟨Z658,(R u34 Z1916 34),Z3071,Z4020⟩,⟨Z922,(R u98 Z2151 98),Z3495,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4141,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1044,(R Z2299 u61 61),Z3595⟩,⟨Z315,(R u18 Z1297 18),Z2512,Z3882⟩,⟨(R u107 Z545 107),(R Z1770 u43 43),(R u127 (R u119 Z2849 119) 127),Z3963⟩,⟨(R (R Z723 u80 80) u94 94),(R u119 Z1990 119),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4043⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4157,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u88 (R u82 Z1103 82) 88),Z2339,Z3684⟩,⟨Z346,(R u96 (R u92 Z1426 92) 96),(R (R Z2619 u55 55) u59 59),Z3909⟩,⟨(R u92 Z594 92),(R u98 Z1826 98),Z2947,Z3981⟩,⟨Z779,Z2045,Z3335,Z4062⟩⟩,⟨⟨(R u1 Z207 1),(R u96 (R u88 Z1216 88) 96),Z2369,Z3763⟩,⟨(R u1 Z424 1),(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2696 u84 84),Z3927⟩,⟨Z639,Z1887,Z2991,Z4007⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2102 107),Z3439,Z4098⟩⟩,⟨⟨(R Z272 u2 2),Z1259,(R u63 Z2402 63),Z3837⟩,⟨Z486,(R u98 (R u65 Z1695 65) 98),Z2763,Z3945⟩,⟨Z664,(R u98 Z1936 98),(R (R Z3094 u28 28) u59 59),Z4025⟩,⟨Z935,(R u107 Z2211 107),Z3538,Z4125⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4145 u56 56),Z88,Z88⟩,Z1059,Z2309,Z3613⟩,⟨Z319,(R u92 (R u82 Z1328 82) 92),Z2539,Z3886⟩,⟨(R u107 Z551 107),(R u107 Z1789 107),(R u119 (R u88 Z2889 88) 119),Z3968⟩,⟨(R Z747 u31 31),(R u119 Z2000 119),(R u63 Z3265 63),Z4047⟩⟩,⟨⟨⟨Z139,Z4161,Z139,Z139⟩,(R u88 (R u82 Z1115 82) 88),Z2354,Z3703⟩,⟨(R Z378 u24 24),(R u96 (R u92 Z1439 92) 96),(R u119 Z2632 119),Z3913⟩,⟨Z619,(R u98 Z1838 98),(R (R Z2960 u123 123) u125 125),Z3985⟩,⟨Z786,Z2054,Z3353,Z4080⟩⟩,⟨⟨(R u65 Z225 65),(R u88 Z1224 88),Z2375,Z3787⟩,⟨(R u65 Z443 65),Z1507,(R (R Z2721 u55 55) u61 61),Z3932⟩,⟨Z648,Z1898,Z2997,Z4011⟩,⟨(R u18 (R Z900 u2 2) 18),Z2115,Z3462,Z4102⟩⟩,⟨⟨Z287,Z1267,Z2456,Z3854⟩,⟨Z512,(R u98 Z1732 98),Z2788,Z3951⟩,⟨Z668,(R u98 Z1943 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4029⟩,⟨Z963,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3543,(R Z4129 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4149,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1070,(R (R Z2325 u111 111) u125 125),Z3635⟩,⟨Z331,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3899⟩,⟨(R u107 Z557 107),Z1799,Z2912,Z3973⟩,⟨Z761,Z2013,Z3318,Z4053⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4165,(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),Z2359,Z3737⟩,⟨(R u88 Z395 88),Z1464,Z2647,Z3917⟩,⟨Z625,Z1855,Z2965,Z3993⟩,⟨Z795,Z2063,Z3399,Z4089⟩⟩,⟨⟨(R u65 Z232 65),Z1236,Z2379,Z3803⟩,⟨(R u65 Z450 65),(R Z1526 u32 32),(R u119 Z2727 119),(R Z3936 u56 56)⟩,⟨Z653,Z1905,Z3013,Z4015⟩,⟨(R u82 Z912 82),(R u34 Z2134 34),Z3467,Z4107⟩⟩,⟨⟨Z300,Z1277,Z2460,Z3863⟩,⟨Z518,(R u98 Z1739 98),Z2805,Z3955⟩,⟨Z678,Z1958,Z3196,Z4033⟩,⟨(R u18 Z974 18),Z2236,Z3574,Z4133⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
