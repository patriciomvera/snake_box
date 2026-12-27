import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2574694 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 113260301500446) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482915) (lf 1679437) (lf 1666395641519816754)) (node (node (lf 918828892453707914) (lf 128655075131446) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686315) (lf 133605361361107) (lf 3187075)) (node (node (lf 46731190542357) (lf 15705350250) (lf 46731190542357) (lf 46731190542357)) (lf 1515701) (lf 121510733455517) (lf 3244363)) (node (lf 120407194837147) (lf 614467) (lf 128108608413863) (lf 3539327))) (node (node (node (lf 4764852231) (lf 12483584058) (lf 4764852231) (lf 4764852231)) (lf 88859811084653856798556166) (lf 1695823) (lf 68727329415221)) (node (node (lf 113809185431691) (lf 138550948364346) (lf 113809185431691) (lf 113809185431691)) (lf 792729753094504590) (lf 16443482325) (lf 3211543)) (node (node (lf 10256632912558071889926) (lf 136355146301546) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 101167352135830) (lf 9298167940976408625308) (lf 3244381)) (node (lf 8043618171440365453450) (lf 1876181) (lf 132506789159081) (lf 16107307024))) (node (node (node (lf 84122371432583) (lf 1966115) (lf 84122371432583) (lf 84122371432583)) (lf 12416524455) (lf 936862535504150670) (lf 9298276040562678857908)) (node (node (lf 97316511015049) (lf 16644595832) (lf 97316511015049) (lf 97316511015049)) (lf 8855234388183685070992) (lf 1794139) (lf 3211559)) (node (lf 6715326495144419672198) (lf 12416524441) (lf 15101296848) (lf 3309929)) (node (lf 86441664234464075638292494) (lf 5973286983) (lf 1941613) (lf 10201374744))) (node (node (node (lf 9597722763) (lf 15369355310) (lf 9597722763) (lf 9597722763)) (lf 58827831861259) (lf 132505178546321) (lf 68727329366109)) (node (node (lf 3422773267) (lf 128657491050586) (lf 3422773267) (lf 3422773267)) (lf 102816619585683) (lf 53332555817037) (lf 3359035)) (node (lf 32437673631771) (lf 1532077) (lf 893029) (lf 3252619)) (node (lf 18143888220177) (lf 58829174317131) (lf 1925351) (lf 123155772080156)))) (node (node (node (node (lf 1597575) (lf 15369224222) (lf 1597575) (lf 1597575)) (lf 1482925) (lf 6241787981) (lf 134706483585203)) (node (node (lf 43431850270727) (lf 138550679928886) (lf 43431850270727) (lf 43431850270727)) (lf 1941677) (lf 133605361344659) (lf 3260675)) (node (node (lf 117108525703317) (lf 16242221170) (lf 117108525703317) (lf 117108525703317)) (lf 2007221) (lf 139103322218709) (lf 3457359)) (node (lf 120409073885339) (lf 1663171) (lf 1044962122311188646) (lf 10939924496))) (node (node (node (lf 10134560903) (lf 13825064995) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 43435743043599) (lf 112434676557187076642734132)) (node (node (lf 113810124972175) (lf 15033983072) (lf 113810124972175) (lf 113810124972175)) (lf 1369121227708629008) (lf 14094483606) (lf 3244315)) (node (node (lf 100615985504407) (lf 16913399932) (lf 100615985504407) (lf 100615985504407)) (lf 31339772813337) (lf 6376087631) (lf 3490145)) (node (lf 10478164982626875818004) (lf 56630151012359) (lf 9150634525732254580904) (lf 85772107743256))) (node (node (node (lf 92919001391241) (lf 16643981347) (lf 92919001391241) (lf 92919001391241)) (lf 11879653513) (lf 53331750412305) (lf 70926621024313)) (node (node (lf 114910844559497) (lf 13825253454) (lf 114910844559497) (lf 114910844559497)) (lf 63225878454323) (lf 12765570287955624935450) (lf 3440943)) (node (lf 48932092846103) (lf 9150418326558640242840) (lf 15101296848) (lf 3457387)) (node (lf 10551960965571011592206) (lf 5436416009) (lf 13429720636300764741676) (lf 16107372568))) (node (node (node (lf 11476787339) (lf 133052584837166) (lf 11476787339) (lf 11476787339)) (lf 129205167038635) (lf 8855446076609906966672) (lf 1711438235534458972)) (node (node (lf 10403094675) (lf 138553095848026) (lf 10403094675) (lf 10403094675)) (lf 6863008549520194945170) (lf 68725987057749) (lf 3506491)) (node (lf 50031738724379) (lf 16980074669) (lf 1941733) (lf 3187075)) (node (lf 1335331) (lf 99739700883462732043010058) (lf 1892527) (lf 128653330300956)))) (node (node (node (node (lf 1335443) (lf 133051511095326) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 14027432139) (lf 134156727763122)) (node (node (lf 25840603750411) (lf 123157785346106) (lf 25840603750411) (lf 25840603750411)) (lf 25841409253391) (lf 7852433491) (lf 3416479)) (node (node (lf 1237015) (lf 16913309820) (lf 1237015) (lf 1237015)) (lf 1396146674501828646) (lf 139103322218653) (lf 3277139)) (node (lf 120407194820747) (lf 1646787) (lf 13282128667113555558440) (lf 9664225296))) (node (node (node (lf 13355835527) (lf 15033172003) (lf 13355835527) (lf 13355835527)) (lf 8486322021408760414342) (lf 12322848423038629232654) (lf 139104664576213)) (node (node (lf 113810124955783) (lf 15435874371) (lf 113810124955783) (lf 113810124955783)) (lf 16174686383) (lf 14094483606) (lf 3408159)) (node (lf 12282175639) (lf 12416639157) (lf 53332555800657) (lf 3309923)) (node (lf 14832345243) (lf 15503794375) (lf 1630362445917470794) (lf 95667712540696))) (node (node (node (lf 900812294115631238) (lf 100067235512366) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637749897) (lf 114912858284177) (lf 13872528070709319761976)) (node (node (lf 936845489248256140) (lf 16107814990) (lf 936845489248256140) (lf 936845489248256140)) (lf 63225610002451) (lf 120410684874907) (lf 3178801)) (node (lf 101715094462613) (lf 172627285393434) (lf 106994141352965631956762658) (lf 3342701)) (node (lf 10671538318) (lf 15638012103) (lf 139104396091565) (lf 86871887822876))) (node (node (node (lf 13624500363) (lf 12214362166) (lf 13624500363) (lf 13624500363)) (lf 129205167022219) (lf 63228026200147) (lf 16980484317)) (node (node (lf 12013723795) (lf 128657893703776) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 68725987057693) (lf 3178821)) (node (lf 50029859659787) (lf 1417373) (lf 1612345848116297798) (lf 3416479)) (node (lf 811043) (lf 113813212455051) (lf 16175145137) (lf 138548935098396)))) (node (node (node (node (lf 2617319431) (lf 11678277678) (lf 2617319431) (lf 2617319431)) (lf 30239724199943) (lf 14832771277) (lf 68727597867123)) (node (node (lf 43432789794823) (lf 128655343566906) (lf 43432789794823) (lf 43432789794823)) (lf 1360112928808026126) (lf 7852433429) (lf 3547567)) (node (node (lf 30238650343447) (lf 136354877866086) (lf 30238650343447) (lf 30238650343447)) (lf 101717107957911) (lf 8265136760400524181660) (lf 3391835)) (node (lf 6862900449933387776138) (lf 1745097) (lf 136904835915945) (lf 123154966773776))) (node (node (node (lf 7305658333200028598407) (lf 15435874339) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825606697) (lf 13893198023) (lf 136905641074869)) (node (node (lf 7600842271574581174410) (lf 1966275) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11879653521) (lf 66526963769417) (lf 3522847)) (node (lf 100615985488007) (lf 16711622839) (lf 106389051217826615441096736) (lf 3457383)) (node (lf 1302559) (lf 15503777927) (lf 130307900137643) (lf 13087473688))) (node (node (node (lf 1812062219) (lf 113261375242286) (lf 1812062219) (lf 1812062219)) (lf 58827831877675) (lf 123709085556881) (lf 16712106168)) (node (node (lf 1543675923) (lf 123159932829786) (lf 1543675923) (lf 1543675923)) (lf 102816619602099) (lf 120960977551514) (lf 3424567)) (node (lf 101165338640532) (lf 12550824091) (lf 8929278099347788546210) (lf 3391859)) (node (lf 53328528793629) (lf 15638012041) (lf 1974507) (lf 102265050841116))) (node (node (node (lf 9887797121270329483274) (lf 123157516910646) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1417261) (lf 12470512450370236071954) (lf 8658067577)) (node (node (lf 14161436819) (lf 138553498501216) (lf 14161436819) (lf 14161436819)) (lf 12416622771) (lf 123709890977997) (lf 3293509)) (node (lf 85232590957988797898440714) (lf 1515697) (lf 15638257891) (lf 3408255)) (node (lf 1859747) (lf 129207314768011) (lf 1990771) (lf 100066161770526))))) (node (node (node (node (node (lf 1138823) (lf 119857371365406) (lf 1138823) (lf 1138823)) (lf 1417385) (lf 5436448843) (lf 1666395641519685682)) (node (node (lf 1171471) (lf 16107618358) (lf 1171471) (lf 1171471)) (lf 1417387) (lf 16309248211) (lf 3195139)) (node (node (lf 10182981059645553156114) (lf 1966181) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12416622741) (lf 139103053766861) (lf 3342667)) (node (lf 120407060603027) (lf 680003) (lf 15504007367) (lf 83572547584016))) (node (node (node (lf 4764917767) (lf 1597475) (lf 4764917767) (lf 4764917767)) (lf 100617059377319) (lf 44535523139655) (lf 68727597867093)) (node (node (lf 87420906365063) (lf 13826023502) (lf 87420906365063) (lf 87420906365063)) (lf 1450033) (lf 14832803989) (lf 3375385)) (node (node (lf 87421443301523) (lf 138554169589866) (lf 87421443301523) (lf 87421443301523)) (lf 101167352037526) (lf 6510338139) (lf 3318163)) (node (lf 8043618172539877081226) (lf 1026937276964864194) (lf 136904835670185) (lf 133050571571216))) (node (node (node (lf 92918464454791) (lf 1966243) (lf 92918464454791) (lf 92918464454791)) (lf 11342766217) (lf 1712209) (lf 2039929)) (node (node (lf 114908697059465) (lf 16913031292) (lf 114908697059465) (lf 114908697059465)) (lf 1466419) (lf 51133398278171) (lf 3309863)) (node (lf 1253401) (lf 16711622825) (lf 1843420) (lf 3342697)) (node (lf 10551960966121102983190) (lf 7047028807) (lf 68726792478797) (lf 15369175064))) (node (node (node (lf 10403029131) (lf 126455514972206) (lf 10403029131) (lf 10403029131)) (lf 90067113590792198824411146) (lf 132506252353681) (lf 14020102025498824900700)) (node (node (lf 5570256915) (lf 16107913306) (lf 5570256915) (lf 5570256915)) (lf 133603213631667) (lf 68725987057755) (lf 3391803)) (node (lf 50029859676187) (lf 1532061) (lf 958565) (lf 3375481)) (node (lf 53328528777241) (lf 58829979639883) (lf 1925327) (lf 10469810204)))) (node (node (node (node (lf 1204363) (lf 126454441230366) (lf 1204363) (lf 1204363)) (lf 1876141) (lf 7315529805) (lf 133605898215603)) (node (node (lf 25840603766799) (lf 13087752250) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 8929206032956583854226) (lf 3293443)) (node (node (lf 954862087250813074) (lf 16643981413) (lf 954862087250813074) (lf 954862087250813074)) (lf 1499191) (lf 123709890928797) (lf 3490127)) (node (lf 102815008776339) (lf 1728707) (lf 1908841) (lf 95667175669776))) (node (node (node (lf 13355786375) (lf 13825761358) (lf 13355786375) (lf 13355786375)) (lf 6715398561535624495238) (lf 12322848423588720623686) (lf 139104933028083)) (node (node (lf 96217938911371) (lf 1876035) (lf 96217938911371) (lf 96217938911371)) (lf 11879702701) (lf 1720470) (lf 3391773)) (node (node (lf 10671562903) (lf 136355683172466) (lf 10671562903) (lf 10671562903)) (lf 66524279136309) (lf 6376087583) (lf 3514795)) (node (lf 10478164982626875817996) (lf 12027628456416746422278) (lf 9150666052578913616040) (lf 86871619387416))) (node (node (node (lf 110511187435657) (lf 16644333688) (lf 110511187435657) (lf 110511187435657)) (lf 15637815465) (lf 123709085573325) (lf 13872528070710125199448)) (node (node (lf 792713258540826760) (lf 15369617486) (lf 792713258540826760) (lf 792713258540826760)) (lf 63225475784723) (lf 12765570287405265141786) (lf 3457327)) (node (lf 84628054252200188107210772) (lf 1531963) (lf 1859683) (lf 3178861)) (node (lf 87421577519247) (lf 7047159881) (lf 13429788191944442740780) (lf 133051108442136))) (node (node (node (lf 13624270987) (lf 136351119769646) (lf 13624270987) (lf 13624270987)) (lf 129204227498123) (lf 8855446076609906933904) (lf 139104664527069)) (node (node (lf 12013707411) (lf 15033213024) (lf 12013707411) (lf 12013707411)) (lf 8929061901273753084066) (lf 53332555767837) (lf 3522875)) (node (lf 32437673615379) (lf 16980074653) (lf 2007269) (lf 3219847)) (node (lf 319523) (lf 99740291179273090748661770) (lf 1695919) (lf 16107405340)))) (node (node (node (node (lf 1597587) (lf 136350046027806) (lf 1597587) (lf 1597587)) (lf 30239724216359) (lf 14832738507) (lf 1099011914909499570)) (node (node (lf 43432789794827) (lf 12483076154) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417126) (lf 6241853525) (lf 3449251)) (node (node (lf 17044108140563) (lf 128658296356966) (lf 17044108140563) (lf 17044108140563)) (lf 1396146674501828630) (lf 139103053717661) (lf 3342675)) (node (lf 120409073901723) (lf 1679555) (lf 13282196222757233557544) (lf 13087408144))) (node (node (node (lf 11208417415) (lf 15033720928) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 14027448523) (lf 139104664576181)) (node (node (lf 113811198828687) (lf 15436636262) (lf 113811198828687) (lf 113811198828687)) (lf 11879686289) (lf 66526963769429) (lf 3440927)) (node (lf 100615985488019) (lf 101717107974297) (lf 53332555800609) (lf 3342691)) (node (lf 10537312397) (lf 13490512007) (lf 1630362445917470762) (lf 100065759117336))) (node (node (node (lf 900812294652502150) (lf 102266258800686) (lf 900812294652502150) (lf 900812294652502150)) (lf 1400875) (lf 132506252353743) (lf 136905641238713)) (node (node (lf 936845489248256136) (lf 133054732320846) (lf 936845489248256136) (lf 936845489248256136)) (lf 63225878437907) (lf 120960977617098) (lf 3277107)) (node (lf 101715094462601) (lf 172627285327898) (lf 106994141370980030466244642) (lf 3285391)) (node (lf 87421510402190) (lf 13490512009) (lf 8855504637150434525356) (lf 10940022812))) (node (node (node (lf 7453250302387237781643) (lf 13087719478) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8633913991695816810658) (lf 63227623530515) (lf 139104597410012)) (node (node (lf 14161207443) (lf 16107962464) (lf 14161207443) (lf 14161207443)) (lf 3825639475) (lf 68725718491165) (lf 3195205)) (node (lf 50031738740763) (lf 2072749) (lf 1612345848116297766) (lf 3539325)) (node (lf 1368227) (lf 120410282221707) (lf 16174948529) (lf 10603487262)))) (node (node (node (node (lf 4764803079) (lf 12214255651) (lf 4764803079) (lf 4764803079)) (lf 56628540203047) (lf 14027432077) (lf 66528306159701)) (node (node (lf 43433863536647) (lf 16107651130) (lf 43433863536647) (lf 43433863536647)) (lf 11879702699) (lf 14832804051) (lf 3383707)) (node (node (lf 30238247673863) (lf 138553901154406) (lf 30238247673863) (lf 30238247673863)) (lf 101717107859607) (lf 9298167940976811344028) (lf 3473755)) (node (lf 8043492070650799079562) (lf 1876169) (lf 128108608430249) (lf 15369109520))) (node (node (node (lf 1122313) (lf 15436374118) (lf 1122313) (lf 1122313)) (lf 7046832169) (lf 113813078204559) (lf 9298276040563618513076)) (node (node (lf 7600842271574581174406) (lf 16241279043) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 16174686377) (lf 53332287234073) (lf 3178789)) (node (lf 10671546503) (lf 12416622745) (lf 106390194929471084095537184) (lf 3178857)) (node (lf 18144022454295) (lf 8486430125394151096454) (lf 15772442827) (lf 113259898847256))) (node (node (node (lf 5033287691) (lf 119858445107246) (lf 5033287691) (lf 5033287691)) (lf 32438747488267) (lf 132505178579089) (lf 16712007864)) (node (node (lf 1812111379) (lf 14630559834) (lf 1812111379) (lf 1812111379)) (lf 133602945179827) (lf 120410617757850) (lf 3473719)) (node (lf 101165338640520) (lf 12550758555) (lf 1876069) (lf 3424627)) (node (lf 18144022437905) (lf 1044949476249747592) (lf 1974503) (lf 13087506460))) (node (node (node (lf 86321394720907) (lf 12214640694) (lf 86321394720907) (lf 86321394720907)) (lf 3288703019) (lf 14698586323) (lf 8658067553)) (node (node (lf 7748434236364146507923) (lf 15435874405) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482931) (lf 139103322218715) (lf 3342661)) (node (lf 87421711769747) (lf 1507504) (lf 128108608643271) (lf 3441023)) (node (lf 10773348927599370633250) (lf 8043708269824413548682) (lf 64329148555347) (lf 102265185058846))))) (node (node (node (node (node (lf 1204359) (lf 123155906297886) (lf 1204359) (lf 1204359)) (lf 1482921) (lf 6241755211) (lf 1666395090623021106)) (node (node (lf 25839664226315) (lf 133053121708086) (lf 25839664226315) (lf 25839664226315)) (lf 1450157) (lf 14698569875) (lf 3219847)) (node (node (lf 86321931657363) (lf 1966309) (lf 86321931657363) (lf 86321931657363)) (lf 16443187381) (lf 121510733389981) (lf 3359055)) (node (lf 102814874558603) (lf 811075) (lf 15504007335) (lf 85771570872336))) (node (node (node (lf 4765048839) (lf 1335363) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 44535523139599) (lf 68727597867061)) (node (node (lf 113809185431687) (lf 14631329882) (lf 113809185431687) (lf 113809185431687)) (lf 26941189365777) (lf 14161600663) (lf 3424537)) (node (node (lf 10268893331) (lf 16242311282) (lf 10268893331) (lf 10268893331)) (lf 100617260679318) (lf 6510338127) (lf 3375457)) (node (lf 1286173) (lf 1630279) (lf 9150666052579048063144) (lf 136349106503696))) (node (node (node (lf 110510650499207) (lf 16241279011) (lf 110510650499207) (lf 110510650499207)) (lf 15637749927) (lf 53331750412365) (lf 66528306077785)) (node (node (lf 114910844559503) (lf 119860592590926) (lf 114910844559503) (lf 114910844559503)) (lf 32439284441139) (lf 12765570287955625001034) (lf 3309867)) (node (lf 31338296188951) (lf 16711622809) (lf 15101296848) (lf 3359083)) (node (lf 10551960966121102983182) (lf 5973352521) (lf 68726792478765) (lf 126454038577176))) (node (node (node (lf 13624254603) (lf 128654538260526) (lf 13624254603) (lf 13624254603)) (lf 90068884532266470469812234) (lf 8265082710607389065360) (lf 1711438235534524524)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 133602945163411) (lf 53332555816989) (lf 3440955)) (node (lf 50029725442067) (lf 2072763) (lf 1876195) (lf 3424633)) (node (lf 53328528777233) (lf 50033081278475) (lf 1925295) (lf 15369207836)))) (node (node (node (node (lf 1335435) (lf 128653464518686) (lf 1335435) (lf 1335435)) (lf 1876149) (lf 5436448781) (lf 134156727894226)) (node (node (lf 43432789811215) (lf 113262180548666) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349415) (lf 5973385299) (lf 3326211)) (node (node (lf 954862087519248530) (lf 16644874360) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772698647) (lf 139103322218701) (lf 3539279)) (node (lf 120407194820755) (lf 1859779) (lf 66527500755017) (lf 100065222246416))) (node (node (node (lf 10134610055) (lf 14630469667) (lf 10134610055) (lf 10134610055)) (lf 8486322024707362447522) (lf 12322848423588720623630) (lf 136905641320661)) (node (node (lf 113810124955787) (lf 1597541) (lf 113810124955787) (lf 113810124955787)) (lf 11879702697) (lf 14094483606) (lf 3490077)) (node (node (lf 100615582834823) (lf 138554706460786) (lf 100615582834823) (lf 100615582834823)) (lf 66524279136297) (lf 6375989279) (lf 3539297)) (node (lf 10537361557) (lf 12027736542807803314182) (lf 1925227) (lf 10200834072))) (node (node (node (lf 110512261177481) (lf 16912449571) (lf 110512261177481) (lf 110512261177481)) (lf 12416524425) (lf 114912858316945) (lf 13872528070710125199416)) (node (node (lf 936828446616682632) (lf 126457662455886) (lf 936828446616682632) (lf 936828446616682632)) (lf 32439284424723) (lf 121510733439179) (lf 3506479)) (node (lf 84628054252200188107210760) (lf 32439015923739) (lf 63229100089443) (lf 3244397)) (node (lf 10671571094) (lf 7047028745) (lf 139104396091627) (lf 136349643374616))) (node (node (node (lf 11476885643) (lf 138550143057966) (lf 11476885643) (lf 11476885643)) (lf 102816082649227) (lf 8855446076609772716176) (lf 16980549869)) (node (node (lf 14161191059) (lf 15369764960) (lf 14161191059) (lf 14161191059)) (lf 8929043885775664726162) (lf 68725987057741) (lf 3350935)) (node (lf 50029859659795) (lf 1482909) (lf 1892455) (lf 3375485)) (node (lf 352291) (lf 99740291233316286277107722) (lf 1080992568866095278) (lf 133051376877596)))) (node (node (node (node (lf 873787397950750854) (lf 138549069316126) (lf 873787397950750854) (lf 873787397950750854)) (lf 56628003282983) (lf 15906480331) (lf 133605831098546)) (node (node (lf 43433863536651) (lf 15369453626) (lf 43433863536651) (lf 43433863536651)) (lf 1360113478899417102) (lf 7852466261) (lf 3482023)) (node (node (lf 30238247673875) (lf 16108011622) (lf 30238247673875) (lf 30238247673875)) (lf 1396146674501730326) (lf 139103053652125) (lf 3211609)) (node (lf 120409073868947) (lf 1745091) (lf 136905372803303) (lf 113259361976336))) (node (node (node (lf 13355901063) (lf 1335397) (lf 13355901063) (lf 13355901063)) (lf 3825541159) (lf 14027448519) (lf 139104933028053)) (node (node (lf 7600770206283894702214) (lf 15705071722) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 16174686381) (lf 53332287332377) (lf 3473695)) (node (lf 10671546515) (lf 12416639145) (lf 53332555735073) (lf 3408231)) (node (lf 14832345237) (lf 15503843527) (lf 1630362445917274154) (lf 102264782405656))) (node (node (node (lf 1138699) (lf 11677491246) (lf 1138699) (lf 1138699)) (lf 32438747504683) (lf 123709085573265) (lf 16712106216)) (node (node (lf 936845489248239752) (lf 136353267253326) (lf 936845489248239752) (lf 936845489248239752)) (lf 92484965266054652776169490) (lf 990912328639266970) (lf 3309875)) (node (lf 828746454143238280) (lf 1414162721943142426) (lf 8634112179769926238370) (lf 3482023)) (node (lf 18144022470681) (lf 15638077641) (lf 9298226494919463764140) (lf 95667980976156))) (node (node (node (lf 15944059559947) (lf 113261912113206) (lf 15944059559947) (lf 15944059559947)) (lf 8633859947400709554314) (lf 63228026183699) (lf 1056863)) (node (node (lf 12013756563) (lf 133055940280416) (lf 12013756563) (lf 12013756563)) (lf 7852171315) (lf 105181121517887267174711324) (lf 3227973)) (node (lf 50031738707987) (lf 2072733) (lf 1612345848116068390) (lf 3359103)) (node (lf 1400995) (lf 129207314800843) (lf 132507057856721) (lf 10940039198)))) (node (node (node (node (lf 1543626759) (lf 12215148598) (lf 1543626759) (lf 1543626759)) (lf 56628003266567) (lf 15906611405) (lf 66528306159669)) (node (node (lf 43433863667727) (lf 133053390143546) (lf 43433863667727) (lf 43433863667727)) (lf 11879702695) (lf 16443416787) (lf 3178765)) (node (node (lf 30238650327059) (lf 16108044394) (lf 30238650327059) (lf 30238650327059)) (lf 100617327796375) (lf 9298167940976811278492) (lf 3490139)) (node (lf 8043618172539944263826) (lf 1745101) (lf 136905372803273) (lf 126453501706256))) (node (node (node (lf 13745036271623) (lf 15704342563) (lf 13745036271623) (lf 13745036271623)) (lf 7046897705) (lf 13893197967) (lf 9150688575524852891828)) (node (node (lf 7600842271574514024582) (lf 16241942642) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 132503030800529) (lf 66526963769369) (lf 3309861)) (node (lf 12282224791) (lf 16711622837) (lf 106390194929471084095471648) (lf 3211625)) (node (lf 18144022454287) (lf 1646665) (lf 15772442795) (lf 119856968712216))) (node (node (node (lf 2885902347) (lf 123156980039726) (lf 2885902347) (lf 2885902347)) (lf 58827831894059) (lf 132506252353737) (lf 2072701)) (node (node (lf 3422740499) (lf 15369715802) (lf 3422740499) (lf 3422740499)) (lf 102816485367955) (lf 1810525) (lf 3506487)) (node (lf 101165338624136) (lf 102816283967642) (lf 827491) (lf 3277173)) (node (lf 53328528793625) (lf 1663051) (lf 1974479) (lf 113260167282716))) (node (node (node (lf 95117487743115) (lf 15369420854) (lf 95117487743115) (lf 95117487743115)) (lf 7315234859) (lf 16309199059) (lf 8658034785)) (node (node (lf 15944596496403) (lf 15436914790) (lf 15944596496403) (lf 15944596496403)) (lf 12148170901) (lf 123709890977949) (lf 3211591)) (node (lf 87421711769739) (lf 1597507) (lf 15638257863) (lf 3473791)) (node (lf 1384611) (lf 8634004080183119200394) (lf 64329148424243) (lf 10603749406))))) (node (node (node (node (node (lf 1335431) (lf 10604027934) (lf 1335431) (lf 1335431)) (lf 1876137) (lf 7315497035) (lf 134706483716307)) (node (node (lf 25839664226311) (lf 136351656640566) (lf 25839664226311) (lf 25839664226311)) (lf 1417357) (lf 16309182611) (lf 3227907)) (node (node (lf 99516339658901) (lf 16241279077) (lf 99516339658901) (lf 99516339658901)) (lf 1482901) (lf 139103053766813) (lf 3408207)) (node (lf 120407060603019) (lf 1630403) (lf 15503777959) (lf 86871082516496))) (node (node (node (lf 9597689991) (lf 1597603) (lf 9597689991) (lf 9597689991)) (lf 127005875314855) (lf 44535523106831) (lf 112434676543674628493180980)) (node (node (lf 96217938927759) (lf 15033172035) (lf 96217938927759) (lf 96217938927759)) (lf 26941189333009) (lf 1720518) (lf 3490073)) (node (node (lf 87421443301511) (lf 16644964472) (lf 87421443301511) (lf 87421443301511)) (lf 1515577) (lf 6510338079) (lf 3440993)) (node (lf 51129237069845) (lf 56630151028807) (lf 8855486620552901755048) (lf 138548129792016))) (node (node (node (lf 92919001325703) (lf 16241680498) (lf 92919001325703) (lf 92919001325703)) (lf 12416589993) (lf 53331750412361) (lf 70926621024345)) (node (node (lf 114910844559501) (lf 123159127523406) (lf 114910844559501) (lf 114910844559501)) (lf 63225610018867) (lf 12765570287955625000986) (lf 3408175)) (node (lf 48930482233367) (lf 136901614182553) (lf 1843408) (lf 3391851)) (node (lf 10551960966121102950414) (lf 7047094345) (lf 59930564993069) (lf 128653061865496))) (node (node (node (lf 10403045515) (lf 16107552814) (lf 10403045515) (lf 10403045515)) (lf 102816082665643) (lf 8855378520966094717072) (lf 1711438235534524508)) (node (node (lf 10134659219) (lf 136354072559706) (lf 10134659219) (lf 10134659219)) (lf 133603213598867) (lf 68725718605853) (lf 3473723)) (node (lf 32437539397643) (lf 12550774941) (lf 1908965) (lf 3449251)) (node (lf 53328528744465) (lf 58829174300683) (lf 1892559) (lf 126454307012636)))) (node (node (node (node (lf 1597579) (lf 16107421726) (lf 1597579) (lf 1597579)) (lf 1026919682631073954) (lf 7315628109) (lf 134156727894194)) (node (node (lf 43433863553039) (lf 119859250413626) (lf 43433863553039) (lf 43433863553039)) (lf 26941189349391) (lf 6241820755) (lf 3350935)) (node (node (lf 954862087519273109) (lf 16912449637) (lf 954862087519273109) (lf 954862087519273109)) (lf 30239992635415) (lf 123709890863261) (lf 3162451)) (node (lf 102815008776331) (lf 11953940565911115726914) (lf 66527500754985) (lf 102264245534736))) (node (node (node (lf 11208351879) (lf 14631067738) (lf 11208351879) (lf 11208351879)) (lf 8486285992611741450374) (lf 12322848423588720590862) (lf 136905641320629)) (node (node (lf 96217938911367) (lf 1876163) (lf 96217938911367) (lf 96217938911367)) (lf 11879702673) (lf 1622166) (lf 3359007)) (node (node (lf 10268893319) (lf 138555109113976) (lf 10268893319) (lf 10268893319)) (lf 66524279136281) (lf 1843297) (lf 3162467)) (node (lf 121506572230805) (lf 13893181639) (lf 59930564976683) (lf 10939990040))) (node (node (node (lf 110512261243017) (lf 16912769148) (lf 110512261243017) (lf 110512261243017)) (lf 15637881001) (lf 123709085573321) (lf 13872528070710125068344)) (node (node (lf 7674638247921714299016) (lf 128656685744206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225878470707) (lf 121510733439131) (lf 3522863)) (node (lf 84122774184073) (lf 172627285393450) (lf 106993846205060452603936802) (lf 3309933)) (node (lf 10671571086) (lf 14027399367) (lf 139104396091597) (lf 138548666662936))) (node (node (node (lf 13624369291) (lf 102266795671606) (lf 13624369291) (lf 13624369291)) (lf 129205167055019) (lf 1728595) (lf 16980549853)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 8929061900174174208146) (lf 53332555702301) (lf 3547567)) (node (lf 32437673615371) (lf 2072757) (lf 57731273482311) (lf 3391869)) (node (lf 417827) (lf 120410416455883) (lf 16175145169) (lf 136349911810076)))) (node (node (node (node (lf 1105927) (lf 11677319203) (lf 1105927) (lf 1105927)) (lf 56628540153895) (lf 13758980237) (lf 2007157)) (node (node (lf 25840603750407) (lf 126456320278586) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899384334) (lf 6241820693) (lf 3514795)) (node (node (lf 17044108140551) (lf 133056342933606) (lf 17044108140551) (lf 17044108140551)) (lf 1396146124410372118) (lf 9298167940976811344076) (lf 3359067)) (node (lf 120409073868939) (lf 1679561) (lf 136904835915977) (lf 119856431841296))) (node (node (node (lf 13356032135) (lf 1876131) (lf 13356032135) (lf 13356032135)) (lf 7046766631) (lf 14027448463) (lf 139104933028021)) (node (node (lf 7600842263877932630150) (lf 1966147) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132503030833297) (lf 66526426865689) (lf 3490079)) (node (lf 12282159251) (lf 12416639129) (lf 106390194929471084095537232) (lf 3424615)) (node (lf 990878240020267148) (lf 13893165191) (lf 1630361895557480490) (lf 10201096216))) (node (node (node (lf 1006739467) (lf 13087653934) (lf 1006739467) (lf 1006739467)) (lf 58827026571307) (lf 132506252353741) (lf 136905574121656)) (node (node (lf 1204243) (lf 138552290541646) (lf 1204243) (lf 1204243)) (lf 92487031319405306755432466) (lf 120960977617050) (lf 3408183)) (node (lf 84122707067016) (lf 12550824107) (lf 8929260084949279064226) (lf 3359091)) (node (lf 18144022470673) (lf 14027399305) (lf 9298240007367613317292) (lf 100066027552796))) (node (node (node (lf 24740957921293) (lf 119858981978166) (lf 24740957921293) (lf 24740957921293)) (lf 8633913990596238000266) (lf 12470404363979179180050) (lf 25636634718)) (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (lf 7852204085) (lf 123709890978005) (lf 3260741)) (node (lf 50031738707979) (lf 1135009372759752860) (lf 1612345298024710182) (lf 3383707)) (node (lf 1466531) (lf 120410416439435) (lf 1085497268139327664) (lf 95668115193886)))) (node (node (node (node (lf 2617368583) (lf 12482723875) (lf 2617368583) (lf 2617368583)) (lf 56628540137479) (lf 14832738445) (lf 68727329415253)) (node (node (lf 87420906365067) (lf 136351925076026) (lf 87420906365067) (lf 87420906365067)) (lf 11745452175) (lf 14295916693) (lf 3178773)) (node (node (lf 30238650327047) (lf 133056611369066) (lf 30238650327047) (lf 30238650327047)) (lf 101167352135846) (lf 9298154428528259072156) (lf 3539291)) (node (lf 8043618172539944263818) (lf 1876173) (lf 136905372803241) (lf 128652524994576))) (node (node (node (lf 40133852274697) (lf 15704809578) (lf 40133852274697) (lf 40133852274697)) (lf 11879653543) (lf 13893165199) (lf 9298262528114529304756)) (node (node (lf 1187857) (lf 16643981379) (lf 1187857) (lf 1187857)) (lf 16174686353) (lf 12691900403601361141784) (lf 3326245)) (node (lf 12282159239) (lf 136901614280857) (lf 106390194929471083827036192) (lf 3228009)) (node (lf 17044242358287) (lf 5436416071) (lf 1062978719843958954) (lf 123155503644696))) (node (node (node (lf 5033385995) (lf 11677769774) (lf 5033385995) (lf 5033385995)) (lf 58827026554891) (lf 123709085524113) (lf 70926889558125)) (node (node (lf 5570224147) (lf 126458467762266) (lf 5570224147) (lf 5570224147)) (lf 133603213615283) (lf 53332555817045) (lf 3522871)) (node (lf 1269787) (lf 1532085) (lf 860261) (lf 3309941)) (node (lf 53328528793617) (lf 50033081294923) (lf 1974447) (lf 119857237147676))) (node (node (node (lf 918828891648401546) (lf 126456051843126) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315267629) (lf 14295916691) (lf 3162371)) (node (node (lf 29139004497941) (lf 15704342629) (lf 29139004497941) (lf 29139004497941)) (lf 16443154611) (lf 139103053766869) (lf 3162443)) (node (lf 102815008792731) (lf 581699) (lf 15638257831) (lf 3506559)) (node (lf 1417379) (lf 8634058123378647646346) (lf 1666395641519816786) (lf 13087522846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1aba498c483094d 0x1d9c36446af8eee 0x1f1249ac7371267 0x12f43e44937897a) (w 0x23ba49cc92711e6 0x1d9249bc919126e 0x5cc44847658ece 0x237c0b988969277)) (q (w 0x24fe3578724927b 0x1dd433b4941838e 0x1ddc3ba49438d36 0x251633b87250eeb) (w 0x1ddc37049478a7e 0x1be439186bc8dc3 0x1ce24a4c38f03f6 0x252e2bb87398d2a))) (q (q (w 0x1d8a4a6c2410641 0x120c26947758eea 0x113422883a2929f 0x254e07a861492a3) (w 0xa4a35cc6990d71 0x13943f549558436 0x1dfc33b495791c6 0x256e35b869712b3)) (q (w 0x257636587550d69 0x7124afc12f095d 0x149c401496182e6 0x14ac40249638a46) (w 0xa524b1c96311b2 0xb9c00a496584ba 0x4f40e9496783ee 0x25ae182864092d3)))) (q (q (q (w 0x12ba4b6c3cf095d 0x25740e2496f8b0e 0x77408c81c692e3 0x25d617c82e892e7) (w 0x83a4bbc62b0c21 0x114c2a349798676 0x1a1438a84be92f7 0x1a1609581cc897f)) (q (w 0x1fda38ac12b03a1 0xd040ae497d8d0a 0x1a6e34d876c92ff 0x1ca24c0c3751029) (w 0x1d5438447298e56 0xdea4c1c77d0e13 0x11742a349858576 0x1c2e395870a930f))) (q (q (w 0x1a4c36c49898d9a 0x263649f853c9317 0x1c9438bc7770e2d 0x264634b86e8931f) (w 0x1ac44c9c7710dc5 0x26464c8871c932b 0x20be452882f0029 0x265e42788c30029)) (q (w 0x266641988a90029 0x266e44588210029 0xdda4cec17b02fa 0xe8a4cfc37b050a) (w 0x143428489a1889e 0x26824d1c5430a8e 0x1dec33b49a189f2 0xe8a349c6930ef7))))) (q (q (q (q (w 0x25e24d2c50d0a12 0xfbc26c49798682 0x2b446249a78a06 0x1a5436549a9905e) (w 0x266405688c68d2b 0x67c005819c9357 0x67e22583a2833b 0x26b600780130331)) (q (w 0x26be1d188370029 0x26c61c4838b09a5 0x1b724d9c2c306a1 0x26d635b83150d2e) (w 0x26de2b4856b0ce5 0x524dcc98b0d65 0x1df24ddc873103a 0x1b2e33b86cb0eaa))) (q (q (w 0x1a6436749bd852e 0x26fe28183a28d9f 0x1ada4e0c7710edd 0x18ac32c49c38d2e) (w 0x271e122820e938b 0x63c4e4c0ad039d 0x244442789789397 0x83a4bcc36106ca)) (q (w 0x272c00a49cd8556 0x273e439881d10ea 0x1adc14b86970d99 0x2746378838e8d2f) (w 0x213e488884f041d 0x1afa4e9c373041d 0x1362347c1fb0d1e 0x2ac0e746bf87ee)))) (q (q (q (w 0x275e09181cc93ab 0xab44e649d98316 0x15ac31789c6939b 0x271e0f986590cb6) (w 0x276e2b2856b0c1d 0x27760f981f70649 0x64c0c7818b105d 0xe1c1c584b093bf)) (q (w 0x63c0c5801493c3 0x27964c986d693c7 0x183a4f3c31706a2 0x6340e649e98c56) (w 0x1c163bb870493d7 0x20524f6c7710e31 0x165449449ef8cf2 0x1c2435a49f19236))) (q (q (w 0x23da4fac42f13e7 0x204a4fbc67b0cf2 0x221a4fcc8050cfa 0x23e24fdc8790cfa) (w 0x20ce41988ed13a6 0x1bca499c9330db1 0xc7a25fc38f097e 0x4324e9c1f303ee)) (q (w 0x27f618384a3036a 0x273414e82fb063d 0x39c4fe429d93a6 0x5740ad8543139b) (w 0x27fe0d6810c93a7 0x1fda4e9c33713a5 0x134a500c8590a5a 0x215c00a4a0387ee)))))) (q (q (q (q (q (w 0x277400a4a059032 0x6bc08649dd93c2 0x520d7c0e90946 0x2032415c8a31056) (w 0x28264088a078a9a 0x236217ec2fd0219 0x2462505c7e102c6 0x1832506c8ef0cfa)) (q (w 0x12aa507c5650ad6 0x7cc117447f88fe 0x1adc395877e845f 0x1dfe4ad81c68d6f) (w 0x2846479867d124d 0x284e2b3856b0cad 0x1f8447c84e711b1 0xe641ce846c942b))) (q (q (w 0x1d163bb8744942f 0xd223bbc25d06a5 0x1d6a50cc2030412 0x286e372875b8ece) (w 0x5250ec3b70071 0x86c46f4a1f8162 0x11ec1d14a2190ee 0x1a6c3ab4a2387b6)) (q (w 0xc041bb469b8cce 0x28963b186508eaf 0x289e09d81350029 0x28a614c89330621) (w 0x28a2515c9330531 0x2362514c2cf04ba 0x19fa516c8c70a52 0x435d8a2f8ed2)))) (q (q (q (w 0x95c12f8a3183f6 0x28d625e864e9467 0x1d6251bc6191025 0x97414c4a398ee2) (w 0x1d643b887349477 0x28de51b88148e6b 0x19fe340867f0001 0xc5a340c6190c05)) (q (w 0x6344cc4a3d93ca 0x29063b886c6947f 0x7cc1164a438dc6 0x80c1028376845b) (w 0x227c12e886a948b 0x23d429288d2948f 0x21e429288749493 0x29360c984d69497))) (q (q (w 0x28b429185251189 0x293e10d8314945b 0xd52528c3a50951 0x86c14c4a53859e) (w 0x1a6634c86ea94ab 0x74a375c32f1469 0x86c2bb4a358222 0x7e42b2855694af)) (q (w 0x2966370876c8aaf 0x198a52dc0b103a1 0xd744484a5d89e2 0x266252fc2c3059e) (w 0x6340c88a618276 0x1494293880094c7 0x231c296880494cb 0x185c3394a6594ca))))) (q (q (q (q (w 0x29a64f2831094cf 0x29ae43c85270ff1 0x26fa536c069039d 0x3cc0e644ff89fe) (w 0x29be10d8a28937f 0x299a3acca410eb1 0x1d22520c5ff0b82 0xc2431e4a678eaa)) (q (w 0xb3c1a84a718ce6 0x29d612e85b494e7 0x1b5c3a3c7710e8d 0x2664292882a94ef) (w 0x1a44371835294f3 0x1b8e34c834e8d23 0x207452580ad143d 0x148c4d4481d90e6))) (q (q (w 0x28b421080b11356 0x223c29188909353 0x237a50fc18d0316 0x136a53dc8ef0a46) (w 0x233253ec3890716 0x295453fc8ef0a4a 0x1c3e3b4870e9503 0x1da437f4a838de2)) (q (w 0x2a1630c88d68dff 0x15024d0c4f71341 0x2cc5024a8788a6 0xebc25740b38162) (w 0x2a2e24184da9513 0x8ba39bc7670e6d 0x13e41d1494d929a 0x2a3e01b84ae951b)))) (q (q (q (w 0x74a548c3ef0745 0x126c1d14a93831a 0x196c182863e952b 0x13dc54643058caa) (w 0x12ac07b81cc951b 0x2a66161835c952f 0x19d4167869b0c05 0x1a6e4f283128ceb)) (q (w 0x1952520ca410b61 0x169a54dc58b0c2e 0x2a7632a8659049e 0x16d254fc24b0cb5) (w 0x113c0cf4aa194ce 0x2a8e10d88b2833f 0xc92552c387094d 0x1ebc00a494d929a))) (q (q (w 0xa8c1bd47af8f72 0x2a9e1c58aa48f73 0x10d40cf849b094d 0x5441b85470a86) (w 0x20bc294882b154e 0xba43074837826a 0x122c10685650ad6 0x113c225849b0746)) (q (w 0x2aa625284410a86 0x2aae2a38435094d 0x73c03789e31552 0x3409a813d015a) (w 0x14a446e4aa9801e 0x1a443634aad9196 0x2ac612e8295155f 0x1a6e52982cf0d35))))))) (q (q (q (q (q (q (w 0xb04559c30106f5 0x33255ac2050412 0x34415c8ab780a6 0x28bc3784ab9813e) (w 0xf4378c38f0002 0x53408080fd007e 0x1a6a01ec1e10296 0x223401fc32f04ba)) (q (w 0x2354467885911a6 0x223a080c8750f76 0x238442d88e5007e 0x14a443b87bd11ce) (w 0x73c0af89e30202 0x119c3068655013e 0x176c2c1857d0942 0xeec1d185e10bd2))) (q (q (w 0x150c25383cf0832 0x4ac09e81110a8e 0x2aa4556800f001a 0xbec174403f906e) (w 0x17a42f285548203 0xb141668a308d37 0x19bc184864093c7 0x234429488e2945f)) (q (w 0x126c20c83a308ba 0x2ab401f85470a86 0xfe41b800f1552 0x20de255849b0a85) (w 0x52554c9e10746 0x10642a141fd83fa 0x25b45568aa91577 0xfc0e88547086e)))) (q (q (q (w 0x2aa62678542807f 0x18641ae86751041 0x7d40fb88471096 0x19d600a89bb132e) (w 0x2864410c28506f5 0x11741d14aad86ee 0x2afe1068ab5157b 0x2afc176835d1559)) (q (w 0x34055809f00d2 0xc1233ac1cf0cea 0xe8a556c6550ad6 0x19d4556856707aa) (w 0x137427e84fb09f2 0x4f409585470a86 0x11ec2428aa9039a 0xfc1c5846f0906))) (q (q (w 0x2aa604f81ce8ceb 0x26bc2ed819108ce 0x2aac09a83cf0776 0x13dc2558547094e) (w 0xfc33a8aa509f2 0xc4257403f8a86 0x4ec4d7c1d10ceb 0x151a01fc03f154b)) (q (w 0x162c32b4abb9576 0xc542b98327157f 0x73c07781d09583 0x2b16171835c9587) (w 0x1552563c3d50a8d 0x1341d145558aca 0x1494478404d840e 0xe7428e4ac9919e))))) (q (q (q (q (w 0x120c255451b8a36 0x2b2e250860c8a3b 0x1962566c48109ae 0x1e32567c655049e) (w 0x14ea568c8510116 0x135a569c1c3127e 0x1ac256ac4db0826 0x1dd43274ad78ee2)) (q (w 0x2b6630c87758cee 0x1de256dc9450a75 0x19dc2628add93da 0x148c33d84e315bf) (w 0xf7c1f286f095c3 0x134c03783fc95c7 0x26e40e34ae589ae 0x10742ea4ae78626))) (q (q (w 0x16dc1a686048bab 0xac1e9805295d3 0x70a576c24d15d7 0x2b5c38c4aef82e6) (w 0x5cc2648aef0e33 0x115e22b8abc95af 0x2af61f181630991 0x1d263a487550e35)) (q (w 0x1d561f185b7098a 0x1ea2578c1610385 0x14a579c78303ae 0x2bd606a80d1004e) (w 0x132257bc3b50961 0x263c29d4af989c6 0x1adc0e2498f898e 0x93402846b78cee)))) (q (q (q (w 0x1a34376870295f7 0x73a57ec00107d6 0x1a4c36c4aff8302 0x256c0e146938626) (w 0x2b161388ac48db3 0x14ea580c4470a7d 0xae41bd4b03897a 0x2c1e0ee87b0960b)) (q (w 0x2b6a584c7790ced 0xdac3ea4b0b89e2 0xdae27184e510da 0x1de2586c4e315b5) (w 0x198c33b876f0ee2 0x1bee37d838e8edf 0x74a3bcc24d06f5 0x110c2154b0f815a))) (q (q (w 0x2c4e34c87809623 0x129a58ac67706aa 0x215c2f18b178776 0x1b7e37786de9633) (w 0x12aa377c32f0d25 0x2c6401ac4a7006a 0x2c6e04080d09633 0xdea58ec32706f5)) (q (w 0x178458c4b1f849e 0x2c8636f83169633 0x8ba58bc035162d 0x2c8e18f83210066) (w 0x183a592c335063d 0xe3a593c62f05b6 0x165432a46f58dea 0x2cae24e86549653)))))) (q (q (q (q (q (w 0x19ca596c6170ccd 0x2c1c3fb4b2f8c56 0x545138125160f 0xd5240cc8571032) (w 0x9142d34a2782e6 0x2cce0b984c89663 0x190237cc6f9071d 0x2cd6306861505fe)) (q (w 0x15c42bb82370b25 0x12ac09287b0846f 0x2a0c1c74b37897a 0x2ce615f878a9507) (w 0x136a38ec72b0e39 0x2c4c33b4b3b832e 0x19ca59ec3511627 0x251429e4b3f8a12))) (q (q (w 0x19dc56e84c69683 0x2d0e1da84a695bb 0x151a5a2c47d1631 0x215c5a283a30832) (w 0x19c0e84b4590c2 0x2d142a14b47839a 0x2d26046877e968b 0x19da5a5c33910a1)) (q (w 0x2340e249839306 0x2344fa81c4969b 0x2d3e19c865893eb 0xbf22abc38d0aad) (w 0x7e42aa42fd81d6 0xbbe0fb82ee8aab 0x18f2115c1f30455 0x15ac31f463d8ad6)))) (q (q (q (w 0x15660fc85588c7f 0x122a176c1f705d9 0x7d4139448b8716 0x9de0fa827684e7) (w 0xfea13ac1f504e9 0x7cc11843fb8712 0xeee1c383ba8463 0xbaa31dc56b0c75)) (q (w 0x7dc17442eb83ee 0x25ae2b5896a85d3 0xffa320c56b0c81 0x15a42e943ff8712) (w 0xff61c483fc8ba7 0x169a2d2c5670b49 0x159c2d545a78ace 0x175e2b485d68b57))) (q (q (w 0x25d22d4c5670b51 0x26a44b1497583ee 0x2ce05680b292c7 0x28ba34dc1f90d35) (w 0x157c2c849a98942 0x189e2b186268b23 0xfb21d6c37f0759 0xe041f543ed8702)) (q (w 0xfa61c083e887d7 0x164a132c1ed04c9 0x158c31445938abe 0xb5e0f782d68c53) (w 0x172a16ac1ef05a9 0x15842e445cb8ac2 0x11de1c184768b93 0x98a23cc38308f1))))) (q (q (q (q (w 0x7ac110426383da 0xeae1bf83aa8443 0x153a2a8c1f10aa1 0x7c42a9454f83e2) (w 0x25ce29389728aa7 0x29aa375c67d0dd5 0x14ac577481d903a 0x29ae2918af8945f)) (q (w 0x2bf2080c1f70201 0x7b45194aef8702 0x2b8e1c08ae29467 0x263a57cc5231619) (w 0x14b44fa498f8a46 0x2bf60ed8a2e93eb 0x2345c68b0001 0x1a0c000468d8d1a))) (q (q (w 0x1a1e34380008d07 0x7ea000c6890001 0x1af40fd46898d76 0x1aee379838e83f7) (w 0x19da1c7c6f7071d 0x1df433b46bd8f02 0x1aae3b886aa8cef 0x1a9a352c7670d49)) (q (w 0x1cac35646a78e56 0x1bce3b4872e8d5b 0x1aea341c76b0d05 0x1d8439f46bb8ed6) (w 0x1a1e3b086868def 0x237ac7610de9 0x1d4c1c740018ea6 0x1a2e391868a871f)))) (q (q (q (w 0x1a3237cc7230df1 0x7cc00a468d8dda 0x806100801483e7 0x520fcc1f90029) (w 0x7d400a41e983d2 0x7de0fb801483eb 0x520ffc1ff0029 0x20d400a46ed904a)) (q (w 0x1cae3fa80148e47 0x52397c83b0029 0x210c00a473f908e 0x1d863e980148ea7) (w 0x523b3c84b0029 0x1e2400a4769907e 0x1e003820e802b 0x83a006c00d041d))) (q (q (w 0x209c10740118022 0x15461c28550841f 0x154a2a7c3850a9d 0x15742a84553870a) (w 0x153e2ae854e8aa3 0x15522a9c55d0aa5 0x15942ac476b871a 0x1a6e2b2869a8ab3)) (q (w 0x7e23b8c56b1351 0x208c0f441f9871a 0xdf61be86ec83d3 0x83a376c8ad0e45) (w 0x1ffc395420f915e 0x1cae459872e8e47 0x1d4a397c8bd0e7d 0x1f6c3b0473f9172)))))))) (q (q (q (q (q (q (q (w 0x1d8646087668ea7 0x523b3c8b50ed1 0xde414e40158f26 0x1da62958ad6853b) (w 0x1c1a3bec67b15f1 0x5a41a8478193da 0x1f4e18c89748f13 0x18323fac0f10955)) (q (w 0x208e5a288570aaa 0x208c412c4a10a85 0x11f442b88610746 0x2aec42b88610746) (w 0x3400381f69047 0x20d64f68b08904f 0x252241dc3e315bd 0x199a41fc58d0b1e))) (q (q (w 0x3cc4a6484389ba 0xa0c13a4847800a 0x3dc456c35d1097 0x177458b48af8016) (w 0x1b5634586d49353 0x13e426984110a89 0x126c5654ad78906 0x183c24e86149597)) (q (w 0x10c44f981c495bf 0x2c362c184a695f3 0x208c2a1849b1596 0x208e42b88610746) (w 0x2cfc2e9c2890ba5 0x2d162218546967f 0x6da594c62d1651 0x2d460be81cf00c2)))) (q (q (q (w 0x208a5a9c4e71579 0x176c43348239576 0x2d5e2a5861496ab 0x6dc07383070215) (w 0x1a34399410b839a 0x1a413a4b598aa2 0x73c1ae836116b7 0x2d7e346871296bb)) (q (w 0x3400880071409 0x2d8e237861096c3 0x2dc5b2c0050341 0x2d9e0e881cd168e) (w 0x2d5e161846f16ad 0xc825b4c8350991 0x1fda5b5c2e50266 0x8fc18f4b6d8302))) (q (q (w 0x2dc61dc84b096df 0x10ba5b9c9c10ccd 0x26a2044c0890752 0x21841d188670936) (w 0x129a4d4cb5510ae 0xd0c5b04b758afa 0x2c725bbc861067a 0x2dcc5844b798546)) (q (w 0x2dee384843096e7 0x199c3c485fd098d 0x26a64d485428bfb 0x12ba5bec1c30fed) (w 0x1be43a04b7f8222 0x172437c874e9703 0x1d3e2ed88628b93 0x28125c1c0a303a1))))) (q (q (q (q (w 0x2e16255803501de 0x2e1e26984d700de 0x4b40ab4b8988f6 0x2814167804110a2) (w 0x4b60c4818710a6 0xb025c5c11103a1 0x28125c6c37b050a 0x70a5c7c191031a)) (q (w 0x174c3394b9182be 0x2e4e0af84d88ba7 0x19625cac46f0955 0x5a42fe4b978c2e) (w 0xce432d45fd89ce 0x58c27384c69733 0x2e7655d89a89737 0x18f2423c0f9108d))) (q (q (w 0x1db4333463d8612 0x2e861af82ec973f 0x2dca5d1c0310961 0x18f43394ba58c32) (w 0x2e9e37e83ac8c7b 0x13945d4c3750fa9 0x2eb623784a69757 0x9f42e54baf874a)) (q (w 0x2ece2db8bb18b62 0x2d825dac2bf0bed 0x2ede1b78b6190c2 0x21925dcca8308f1) (w 0xf8c2624bbb8bb2 0x2c5c432846f177b 0x2efe58485d913da 0x1d3a1d6c0210759)))) (q (q (q (w 0xf8c2e085b10a9a 0x16423a7c5cd10ca 0x1dd43258bc1847a 0x1dec3b2854d0bf6) (w 0x1bd439e874d1766 0xf8c41d84710d76 0x12aa2fdcb090e8e 0x14541d14bb38256)) (q (w 0x7645d445158a26 0xdec1a08b609787 0x6f43fb4bc586de 0x10b429e81bd9766) (w 0x1c2c394846f0992 0x2c244ac883b13da 0x1a3c3a84bc787c6 0x2f2657484ca8ea3))) (q (q (w 0x10b421586fd0759 0xeb625c85310d76 0x14dc22384450bf5 0x129c079848a8bf7) (w 0x2f361d88bcb895e 0x21945e7c5d910cd 0x10c404c868c97a3 0x129c3fb83a502e2)) (q (w 0x1c2c40b88551766 0x256438e83e30992 0x1bec41d847508de 0x1ec45e88bc7088a) (w 0x217c25c84b3097a 0x199a5e8c86b10aa 0x21942fd8bd38c32 0x1ca44e08bd10bb2)))))) (q (q (q (q (q (w 0x215442f89591612 0x2ea22fdc86710d6 0x1d3c4364ba983c6 0xe6424e8b168e9f) (w 0x1d3c2ed8a710ce6 0x17e4210886110ae 0x1374584874710da 0x17ee43385fb09c6)) (q (w 0x1fdc0b6871108f1 0x11145d984c9071e 0x2c245e3846f13da 0x215442f83e31076) (w 0x12cc25e87b11776 0x21ac2fd88670972 0x29c609584ae8e9f 0x10c25ddc3b912bd))) (q (q (w 0x2ea42b787b1037a 0x192c2ed886d10c6 0x11145dc84910cc6 0x16c429b80e3088e) (w 0x270438587290992 0x11bc3b289ed0e8e 0x1dec584895915b6 0x176443283e31076)) (q (w 0x6f642a885f0b82 0x1244325858b1769 0x11142248bb90f16 0x14dc0718443088e) (w 0x1d944f687290992 0x20ec3bd8b0912b2 0x6f45e7886507c6 0x17ec435885510be)))) (q (q (q (w 0x21b20dec8670e9e 0x6f60de84e31756 0x17ee32882f70c4d 0x1946318847d0c19) (w 0x183a2fdc5fb0c95 0x176457246338c66 0x215c31e839d0e9f 0x1e2c15f8bc49757)) (q (w 0x2f165d487b103ca 0x18f220ac41507f9 0x2eae5d58673093a 0x193e3258bc10c9d) (w 0x1ac05180f31409 0x73c26b84d9039a 0xdbc15c8b609783 0x7943c5837306f6))) (q (q (w 0x1bd439084f4978f 0x17fc072847689eb 0xfe45c247218c02 0x28125c2c4d309ae) (w 0x134c26c8485030e 0x2f561b6800c97a3 0x2f5e1dc812f0961 0x1e2c5ecc2bf06f5)) (q (w 0xfb25edc3270892 0x2f76217842b00b6 0x2f6c390856f0a9a 0x1bd44e887010e1e) (w 0x2b6430c864b0b1a 0x1d943ad885510be 0x13b44ac870b0ef6 0x105c0664bdb89d2))))) (q (q (q (q (w 0x2e1e2418b8697bf 0x2f6c4314be189ba 0x2f84434886b0bb6 0x2f6e43381bd10b6) (w 0x28c1d980450071 0x8443fb8b8f0276 0x10943c58577038a 0x2f1429f84490846)) (q (w 0xf8426c84f502be 0x17fc2d8861b07ba 0xef42ed88630a9a 0x2b94237847b0746) (w 0x17342e885cf10ca 0x218442b8bab0b82 0x21ac210885510be 0x1cdc35e86b909ba))) (q (q (w 0x2c243a3877b0eb6 0x2f6c43689590e52 0x219c2fc81bd10b6 0x2b942e78bb48073) (w 0x1d7c2fd858b0bb2 0x215442f88570df2 0x116436885b09ba 0x105c258802b0199)) (q (w 0x70c57280830222 0x28143fb85d9038a 0x13ac3ea81830302 0x14d4433878b008a) (w 0x110c22384450892 0x57c435842110ae 0x137426b84d300de 0x11642d88690906)))) (q (q (q (w 0x206409d812f160d 0x10ac1d284b10767 0xf7403780450a7e 0x21a424184d309ae) (w 0x1c2c3948bdb0072 0x1dec4ac86b90eca 0x6f442d84dd0d7a 0x11609f8b708073)) (q (w 0xeb41ee8bbb17a1 0x12cc42a885f10c6 0xeb626e84bd0f62 0x2e144af84851409) (w 0x4bc5e844f587f2 0x2f741d284af09ea 0x14c41d6854d10ca 0x215442f86f50e02))) (q (q (w 0x12f43d884b90966 0x1f54276885b09ba 0x1d6c385872109e2 0x2744387877b12b2) (w 0x215442f84ed0c32 0x2df21d6c4b30972 0x218a27ac1110256 0xe94257453596aa)) (q (w 0x191427a85710bf7 0x11bc26c85ff02be 0x173c2d88ae507ba 0x215c5c4863d0b82) (w 0x21942a685f910d6 0x103c20285b089eb 0x1ae427a885a8e03 0x1dec3ad87370d7a))))))) (q (q (q (q (q (q (w 0x2f3c4338b090e8e 0x10841d6886d0a6a 0x1ec429981bd09ba 0x21a44358039097a) (w 0x6f442d84dd170e 0xeb637b874c8073 0x148227ac68f0e85 0x155229aca8b030e)) (q (w 0x1a3e30685db0bb2 0x185c30c88690906 0x2b9237bc85716e6 0x206642b8bab0b9e) (w 0x1f5426c81ad0259 0x16c45e2860507ba 0x17042e8846f090a 0x2ea43d88bab1032))) (q (q (w 0x2f12096c8650bf2 0x4b428387d506e6 0x218c2ec88650a9a 0x1d1c3bd875b0bb6) (w 0x2f0c5b6412d9612 0x120c26b8bc70faa 0x257e3358bb49033 0x17642aa860d1032)) (q (w 0x176c32583270b16 0x1dec3b288570eea 0xec425348198906 0x206430b868e960f) (w 0x21b409688690906 0x110c224878b0dee 0x256456d87290a6e 0x21ac210885710ce)))) (q (q (q (w 0x4b60de885b0072 0x15342e18a830e41 0x270433185d910ca 0x218c3bd8b090eb6) (w 0x217c43486190bb6 0x198e25984b910aa 0xfe41cb83990a69 0x2cd229ac4831632)) (q (w 0x14d42ed85551596 0x2e1c59b8035140a 0x215c32e86630906 0x216c01c852f10c2) (w 0xe6435812d037a 0x180439080e516bd 0x154322821f0bfe 0x281442885710aee))) (q (q (w 0x129c01a8131074a 0x205c42a8b370956 0x198e25e87b10966 0x1a241f085c70b61) (w 0x154346867f0df6 0x214450282d1042e 0xea42578131025e 0x18742b88573074a)) (q (w 0x12142ff86050c8a 0x215442f866308de 0x216c25984b9102e 0x218c2a684bd0f62) (w 0x1cdc3ad87470bb6 0x1764432877b1612 0x6f4435812d10d2 0x23459c85f687c3))))) (q (q (q (q (w 0x764306877f0cd6 0xec43ea85d90aaa 0x4441e783d10fee 0x129c5d984ff0a0e) (w 0xf842418b870956 0x218442b803910da 0x12f43d881bd10b6 0xe6433886b025a)) (q (w 0x1902096c3f909b1 0xee425741bd8612 0x171e17d82ec87c3 0x70a331cba106b9) (w 0x494502468f931a 0x3d419046f7825e 0x263622b85449033 0x135c308815f1365))) (q (q (w 0x2cde2e085f69507 0x572457c0f9115d 0x2f2a4e6c15b139a 0x2d7e1cc8b39879e) (w 0x151a5b6c3991799 0x4445ca4b7196be 0x2e16237860296fb 0x210c01c854310b9)) (q (w 0x21ac30c8b091382 0x219a421c86d10d2 0x210c5d0c823130e 0x2dc2421c03910ba) (w 0x215c2a189a509f6 0xe442e884310c2 0xe601c885d1742 0x432421c2e3063d)))) (q (q (q (w 0x39e0ad815d01ce 0xe8a5d0c9f30859 0x2f62282c5050a02 0x78c3c587b1068a) (w 0x4ec1f04ba983ca 0x2ed609d84ae9757 0x1ec404f81e70f15 0x7344be81cf0766)) (q (w 0x6040e64bbb8fee 0x198633085b0978b 0x2bd25e0c1811781 0xa2414385f70b3a) (w 0xdec1a18b77068a 0x110c224878b057e 0x19842ff4b778072 0x135c26c846f07ba))) (q (q (w 0x198627887d50302 0x198429e8b7710cd 0x25643ad87470e52 0x218c2a6877b1612) (w 0x21943fb885b16aa 0x4d4502466190da 0x7340e7802d013e 0x2f1e224878b16ef)) (q (w 0x1354085c49f0215 0xf740308b5112fa 0x20c016842d016e 0x10840e681cf16ee) (w 0x21a24bec7f70302 0x19865e7885d0cc2 0x1e2c5d48bc10fa9 0x1fdc01c844910ce)))))) (q (q (q (q (q (w 0x1f545d4886696ef 0x2ddc33b870912fa 0x20c0e7497d8072 0x216c4be866096ef) (w 0x173c339466190ba 0x1804237861715ca 0xf74520497d8c0a 0x290626b84d908de)) (q (w 0xb3c428813903a1 0x64c5c788530146 0x1d6c3a3897d1482 0x218c2a6877b1612) (w 0x1124433878b0bb6 0x25f6432842110ae 0x13641ee8b770859 0xbe41774b7790b6))) (q (q (w 0x8a45d4c3250646 0x29cc4284bc18272 0x2e3c0c688531782 0x1c245bb815f0326) (w 0x21a458486771326 0x2a3c1924b7790b6 0xb0c16788510272 0x64c5c7885306a2)) (q (w 0x1d1c5208b8f82be 0x1dec584875b1326 0x25f45bb88630a9a 0x198442d886510d2) (w 0x19865e787f710ba 0x264c29e8b8f178d 0x25f64ac87291612 0x264c4be8b8f1775)))) (q (q (q (w 0x25f626e87f71612 0x1e2c2ce895f0ca9 0x14f4221844910ce 0x2564394803909ba) (w 0x21a44be86608f17 0xdea330c85b10ba 0x1674182495f868a 0x165c182497d8732)) (q (w 0x2e3e31f865896ef 0x1e2a5ddc3450cb5 0x13fc28387d503b2 0x12bc2c083228f17) (w 0x135a5e3c1310cb6 0x281424281838306 0x1d3a5e6cbd107e6 0xc1432a839d093a))) (q (q (w 0x19fa3a7c86110ae 0x1dfc36c80e10126 0xc5e687d497a3 0x27445e883b303b2) (w 0x17fc30284010c3e 0x12bc23783a30222 0xea41d384a71712 0x1d3c2c58571074a)) (q (w 0x217c430885712fa 0xe4210881710aa 0x1d6c39b854d10da 0x21745aa88630ef6) (w 0x216c433886510d2 0x15c23a7cbcf0cc2 0x11bc1d285ff1536 0x1b6408884ab095e))))) (q (q (q (q (w 0x1cdc01c8a4102be 0x2c243a3877b0eb6 0x176c4318bc30a9a 0x90418d822a9483) (w 0x8ae25785890066 0x21943a78a4110cd 0x21a442d8661179e 0x4445e8474f90ba)) (q (w 0x27441d283a9095e 0x162c20084470ae2 0xc141d1853d0c3e 0x126c0ec85ff0c0a) (w 0x141458b87d508de 0x1c9439b875b12fa 0x153443389430ef6 0x218442b8b5510c6))) (q (q (w 0x108440b885510be 0x137443288690072 0x2f3c3a7878b10da 0x217442d886110ae) (w 0x17842ab461f8cc2 0xe641ea83048aaf 0x1d3e2a1861e8cc3 0x26a443086610a8d)) (q (w 0x187c42d874f09f2 0x13ec2a1474f8072 0x187c42d874f0f17 0x1dec3ad85fe8c3f) (w 0x29062378bb28e9f 0x18fa54dc58b0ae9 0xd0c32d4b898612 0xe641ce89a89787)))) (q (q (q (w 0x169c102863e9353 0x2f6e2ed8b16979b 0xe45eec59510cd 0x98423a868c97c7) (w 0xdac37d88531792 0x215442f84e109be 0x20ea5e4c5b7102e 0xea41d38bc9175a)) (q (w 0x218c2a68571074a 0x1cdc3ad874717c6 0x25643bd8b090e3a 0x2f3c43283e310d2) (w 0x2eb62c5885d0c3e 0x185c30082cf1695 0xdac42986550cb6 0x1d6c5aa88630a9a))) (q (q (w 0x2f3c43288690ef6 0x2eb401c885d0c3e 0xd341ae885286d7 0x195430b86010586) (w 0x13242db815f04a6 0x2c2438e875b0e8e 0x218c2a689590ef6 0xe45d6836b16aa)) (q (w 0x2f3c43283e310d2 0x2ddc5ce436b8c3e 0xdac4d4803910c2 0x2dde1d28bca9697) (w 0x2ddc2b8858b1559 0x218c2a6877b0e6e 0x219443484c11696 0x26a401c861f179e))))))))) (q (q (q (q (q (q (q (q (w 0x26942a14b4b86d6 0x218442b8597173b 0x2eb601c8b4b06d6 0x26941d28b110a81) (w 0x25643858b6d0456 0x215c2ac84c110c2 0x187c5e7886507c6 0xdac5d6865b1696)) (q (w 0xeb42e54b118072 0xf1c205827d046e 0x10ac2b885b10b6e 0x2c2438587370e8e) (w 0x15345bb89590ef6 0x2d2c32e8b1110c6 0x21941f1836b1352 0xe4321885f179e))) (q (q (w 0xdae434861f0982 0xeb658c83d1094d 0x2d8230fc4890c29 0x70a432c30106e6) (w 0x2f7458b49a98232 0x129c210885707a2 0x2d2e2378b169623 0x2dde18c869310a1)) (q (w 0x215c433859d177d 0x217427180390842 0x19525aac86d16aa 0x138c01c8b55165a) (w 0x21b44a1876d10ba 0x2c462418b10965b 0x12d410f8bd113a1 0xc4c18a84450fee)))) (q (q (q (w 0x14ec29e81350f62 0x1bdc1de886310a2 0x178419c83b3140a 0x215442f85351632) (w 0x2e1c3bd898b102e 0x120c2558111006a 0x216c588865b064e 0x21744a18725165a)) (q (w 0x2dda1d9c03906d6 0x176c2aa86150586 0x196c19383b310ce 0x120c25581111622) (w 0x2cb442d803910ae 0x2cb442d8be106d6 0x2b3c43243b386d6 0xecc1b5862b0cb2))) (q (q (w 0x2b1c41143b38072 0x2c8a29ac36b0766 0x185c5b9455585c6 0x21b401c85350caa) (w 0x1bde0df84c68a6b 0x14d43fbc4dd0a85 0x18ac5a745358766 0xe41b58535102f)) (q (w 0x214c2de835c90bf 0x131c307815f02d2 0x2564349871d0586 0x11bc088885f10a2) (w 0xc9c1e883ad095e 0x216c28887d50cb2 0x19541ea854109f6 0xe41b588230c56))))) (q (q (q (q (w 0x5021d6c5350766 0xeb42f645bd8006 0x19542cb859d0842 0xecc41185350c56) (w 0x150426e803906d6 0x14d4315865507aa 0xe41b583b31046 0xdae05481ce8073)) (q (w 0x7321d6c13508fd 0x219a1d9c13502f6 0xe601c88590bba 0x2a7223fc6390cb1) (w 0xfaa29ac3990c6a 0x8ba1f5c9d10dfe 0x18a231cc59f0b2a 0x1bfe2ff860505ea))) (q (q (w 0x1362411c3d50ca9 0xb1c30045058a0a 0xebc5e546218c42 0xdcc5db48518732) (w 0x217e1cc851890a7 0x218e2c782170ae5 0x12aa432c0f509ad 0x1832563c487026e)) (q (w 0x2c6623e8b118c5a 0x73a596c4870955 0xb9c1ae4b5580de 0x132438c81c896ef) (w 0x1b4c16a4b8782e6 0x1b4e13085b685ab 0x2bda0c1c4890305 0x18f257bc0f701de)))) (q (q (q (w 0x1c822e7c39d0b9e 0x15442db47218e1e 0x2ede24384a6975b 0x4940ab4bbf875e) (w 0x2f3e09981cc9793 0x129a4c8c99106a5 0x15125e8c483075e 0xb0c18f4bdd934a)) (q (w 0x2f8e31b865897c3 0x214a5f2c59f10a5 0x21b45f2865b0686 0x19f433d886b10ce) (w 0x126c58b485390ba 0x2096412865497cb 0x214a5f3c11915cd 0x20925f4c0390a8e))) (q (q (w 0x219c43584570bde 0xe443088570cf2 0x2fae34c8352904b 0x1c7c5f6c6df0629) (w 0x115c284854297df 0x2fa4412886d10ce 0xe4430885710a6 0x19642508b888073)) (q (w 0x214e1848656904b 0x131a42bc0a903a1 0x3cc0f9486d82d2 0x5ec4dd4be98066) (w 0x12c421d84da97e3 0x4ac3d9443b890a 0x2fd6137835c97e7 0x2fce44384bd17e5)))))) (q (q (q (q (q (w 0x2fc25fbc13b03a1 0x9c41ae4bf182fa 0x5ac0b7868c97f3 0x5b40b8868a97f7) (w 0x143c28583a297fb 0x4400689ba97ff 0x300643e800710fa 0xae4601c34106f5)) (q (w 0xdc41b68c00980b 0x9441ec8af4980f 0x2ecc3d9425181aa 0xf660ec81e30ff2) (w 0x21cc4dd89670c3d 0xb7c317860e8c3f 0xd841af8c0095eb 0x6dc143807e9813))) (q (q (w 0x302e0b4877680ff 0x303619d83411801 0x303e0b1852b0389 0xdea608c5dd101d) (w 0x7943e84c138492 0x305e1db84ae982b 0x2961db80a50881 0xa5a60ccc1114c9)) (q (w 0xb3c3004c1b8422 0xc145e68a9c983b 0x1cd639a85fe860b 0x12ba5e6c6cf1835) (w 0x23ca5f4c4a717d2 0x299460c85270bba 0xc041a1800694cb 0x27ae09a89ea9833)))) (q (q (q (w 0x2982549c1351525 0x7440e78a1f031e 0x7da50fc89114ca 0x6440e74c1b81e2) (w 0x183417f82e8983f 0x121c4a94c218c2a 0x308e0be81ce92a7 0x73c09d819114f1)) (q (w 0x28b45328a9303a2 0x2bc4f58a78984b 0x28b45328c250156 0x30a62418614984f) (w 0x120c30682ff0c29 0x30ac17486149857 0x17ac6134c2d8906 0x30be1368662984f))) (q (q (w 0x29940c8818d14f1 0x4d44174c31945a 0x179c5164c338276 0x2c407a894c986b) (w 0x4f40e881cd12c6 0x30d45168c2714ca 0x3dc21f84b0986f 0x258c61981cd1873)) (q (w 0x30ee5168a65015a 0x295412e85e311c1 0xc5436d8695111e 0x86c0e88111064e) (w 0xa3e1478352987b 0xa3c470825d0525 0x1a544c98c3d0bc6 0xc9c18a86db0dae))))) (q (q (q (q (w 0x744088885b0436 0x30f644781cf02be 0x2abe12e8aaf0525 0xdec15185e311c2) (w 0x57c4ef888f187a 0x30ec0e881cf0276 0x29ec61b88770436 0x309c532885b186a)) (q (w 0x2abc478485b945a 0x28b41bd82a30bc6 0x148c50f8c2710ba 0x29940e7815f10b6) (w 0xa4c1478a54955f 0x264c2f188f104ba 0xc5436d86d70d2a 0x287c0af8aaf064e))) (q (q (w 0x4ec09a89ab039e 0x86c5328a2d0842 0x309c42d852310ba 0x73461c8962851f) (w 0x28b4147896383a2 0x4444b1428f94ca 0x21e45328a2d051e 0x148c61a8a7b186e)) (q (w 0x64451f428f90b6 0x258e2a585b690b7 0x292a50fca6906a1 0x17644794a2d864a) (w 0x290e521834e947f 0x28fc564825d052a 0x292452f8c2710ba 0x29bc53f4a5f9516)))) (q (q (q (w 0x17642ed83271592 0x217415188f306f6 0x29245258083184e 0x1ac54586631122) (w 0x309409d8a7900d2 0x29940e6813d026a 0x198c4488a5f051e 0x29e403580691516)) (q (w 0x4f4525813b026a 0x29946128083039a 0x29bc5164a4b851e 0xc9c1808a7f05de) (w 0xa8c479837b0bb6 0x6340418c2710ba 0x292401781931122 0x30c401884b10906))) (q (q (w 0x29946128a4b0396 0xb0c5164a5f851e 0x1b1c4c9835514a6 0x217412e8a5f052a) (w 0x22440af8083184e 0x120c524802f0326 0x72c61880310962 0xa3c5328c251496)) (q (w 0x28b451f88f0945b 0xb3c51e8a52945b 0xa3c53181ce947b 0x732525ca6503a2) (w 0xa3c42d8a5f826a 0x292c05880ad1332 0x266a516ca65145a 0x2d7410d83271452))))))) (q (q (q (q (q (q (w 0x1cbc3b3872b171a 0x17742f381fd03ee 0x2b405980a90bc6 0x28a60e6802d0106) (w 0x86c52a8933062d 0x292e2ed88d09267 0x216412e893314fe 0x29565168525184e)) (q (w 0x2b24531c5d911a1 0x198c44682cf14aa 0x28a44158a4900d2 0x3cc545813d103a) (w 0x28b42928c2709b6 0x4441478a7d0106 0x28a653281cd005a 0x10f4035813514f1))) (q (q (w 0x29940e6802d1452 0x28b42928a629453 0x1a542ed8a8094ab 0x97452986e711a2) (w 0x292440e8a551592 0xc425884831752 0x2164618888d005e 0x20c5168525184e)) (q (w 0xa3c0c6819302be 0x20765328a290396 0x2c442cc5dd0e7d 0x28a40c8818d103a) (w 0x266a40ec28f14ca 0x4d43d74a29859e 0x299440e81d0945b 0x97451e872e9493)))) (q (q (q (w 0x64c10d899b185a 0x73c3b3872b02be 0x26ec0fc85e30bce 0x4f40888c1f140a) (w 0xec41d14a058276 0x29245028c24947b 0x20741478c2714ca 0xa3c532881d1526)) (q (w 0x207610d872a851f 0x81412082ef0641 0x28c2502cba9045e 0x2a62524c21d042a) (w 0x294e149831704a6 0x180a52aca131219 0x1b3c1494a639472 0x29a6167831094cb))) (q (q (w 0x29be1c2855d1461 0x2e2253cc3d1095d 0xa242eb4a7b8cde 0x28140178ba88baf) (w 0x290e521829894ff 0xa4c1a7821117c1 0x23ba540c6cf0d32 0x80c1bb4a998436)) (q (w 0x4e4522822e955f 0xd3a564c321063e 0x142c0cf4b5d858a 0x28c2612c54717c3) (w 0x180203ac07500ee 0xda441340778a9a 0x19544ba82f90ace 0xe2c07c8659159e))))) (q (q (q (q (w 0xbe6315860f0c1a 0xda6047809d0f0d 0xda4400808b0f29 0x28065008038984f) (w 0x1dfa365c6cb0531 0x86c4de4c31813a 0x2a6654c8878937b 0x1f7261ac4830c19)) (q (w 0x30de446880102c2 0x226c40781610fd5 0x30ee278853a9873 0x1b12371c6e30d79) (w 0x1cba131c2630d16 0x30f6484800d000e 0x30fe15682ab000d 0x310615682ab104d))) (q (q (w 0x266a13bc28304ed 0x310e44a800d000e 0x742622c19306b9 0x275a623c127015e) (w 0x17a41184c49831a 0x1e0421642318542 0x310e0088c428f03 0x133e267849b0915)) (q (w 0x2024003800d0e45 0x25aa625c8090022 0x12a2626c60f15be 0x112429e4c4f890a) (w 0x3d45e74c5189e2 0xa243394c53864a 0x91c12082a098ab 0x315e22488d08483)))) (q (q (q (w 0x316627184e50fe1 0x22440c7818b1331 0x62c44a801098b7 0x317e24181a098bb) (w 0x1ec2630c13d03a1 0x12aa3eac7d503c6 0x1a6c3074c6381ee 0x1fbc25e87a898cb)) (q (w 0x239c25e87bc98cf 0x224427287d898d3 0x31b609a8a9698d7 0x31be118803303a1) (w 0x10aa638c7050859 0x9041184c7387c6 0x9060c58a5e8463 0xff626d8ad507f9))) (q (q (w 0x297e09d80af03a5 0x13141d28b7b0e35 0x31d609e89dc96f7 0x277263bc35b039d) (w 0x31e609e809f0146 0x19d60c7867513b9 0x31643ef84f111d1 0x235422487a498b3)) (q (w 0x31f654288d298f7 0x31fe3d386190f45 0x32062ec85db0ed5 0x150c641cabb0a3d) (w 0x129c2c18b16990b 0x32141cc849b1596 0x32262a6887e990f 0x32c069841b0101)))))) (q (q (q (q (q (w 0x322e03486628837 0x3236093804702b5 0x552647c0af17ed 0x185c5b14c918492) (w 0x2c4df83fc96c7 0xe5c1cc851e937f 0x285662c8a149927 0xdea64acc930a85)) (q (w 0xd40a04c978686 0x117c1d14c998956 0x2cc432d445988b2 0x2cc632c863f0732) (w 0x326e1fc818709b1 0x11a6234839708d5 0x11ae15b82bd1895 0x16a20ccc06f0331))) (q (q (w 0x19622d4c5f70bb6 0x1d6c3024c9d867a 0x2f0e2cf8bc2993f 0x200a650c6371939) (w 0xf8c2644ca387c6 0x118623083a2994b 0x15c20c4c18909ad 0x141dd47358e6a)) (q (w 0x16ca653c48b1796 0x138c4014ca984ba 0x32b62cb83a29957 0x27dc47c867d125d) (w 0x32c619c831e995f 0x32ce2ee85e70b4d 0x252e2a6894b0ced 0x16aa5b4c16916d1)))) (q (q (q (w 0x12f43d545ab87aa 0x32de19a837a996b 0x4f41914cb9855a 0x314e0998c529977) (w 0xbfc30480f905dd 0xe641ce8466997b 0x33061f18922997f 0x2d3c1908cbd0955)) (q (w 0xf4458b4cc38672 0x3c41774cc5894e 0x142663c323063e 0xf5c2a34cc987ae) (w 0x333609883229997 0xdb46254ccf847e 0xad46254cd186e2 0x118c6134cd38576))) (q (q (w 0x7544d44cd588a6 0x3400887669353 0xd0c19e89011832 0x129c1e8865a99af) (w 0x137426b8a1499b3 0xdc1e9805099b7 0x300266ec4af02b6 0x300266fc2bb056a)) (q (w 0x150a670c2b30572 0x27443a4ce389fa 0x48c09389ba99cb 0x15661c6855899cf) (w 0xa3a34dc38d0d35 0x128453d403f807e 0x133e07b84ce94f7 0x30322eac5690ba9))))) (q (q (q (q (w 0x4a46734c0d866e 0x2cce2958b3299cf 0x2f4a413c011104d 0x49c5c14bd38cf2) (w 0x2af62948abc99d3 0x2d325cdc52b1735 0x14a45a94b4d8a5a 0x2586295896096a7)) (q (w 0x29ba4bec39b12f9 0x26c45724a6f83e2 0x2cd65078b3495cb 0x14d25dcc3831771) (w 0x145e045358742 0xfae1c083ea9783 0x26fa131c1ed04c5 0xc55c49bf831a))) (q (q (w 0x2b6633c8ad89573 0x29223aac5290ea9 0x157c41f4a4983d6 0x2e400180ba907f) (w 0x2ee10788268173 0x2e1a413c00b185d 0x14a441d4b878a56 0x23e40ec87f09077)) (q (w 0x310e44a8c42985f 0x33ae56f86410c1d 0xa825d1c02d1745 0xcf44294c6f98de) (w 0x28d60418a3490a7 0x15ca676c4dd09ad 0xc5b24cef8a9a 0x235c22487a696cb)))) (q (q (q (w 0x1e1422487dc99e3 0x33d617d832099e7 0x33de1778005045d 0x2f3a67cc02d0645) (w 0x83c0f94cfb82f6 0x20645e74cfd801a 0xdbc62541338266 0x2f3e2c2860e9033)) (q (w 0x1c00680110ec1 0x4f44f04cff921a 0x33d61988cf49a03 0x2e82681c3e30b6d) (w 0xc820e0c1c107c6 0xb8c6264ba18262 0x1d263a485b69a0b 0x341e67582270ed5))) (q (q (w 0x210a684c2e31086 0x2442685c555047e 0x343648689090c32 0x1d844cb86191879) (w 0x3434003800d0022 0x3400881f89a1b 0x2ea687c565000e 0x440f94d1185b2)) (q (w 0x345624e863e9a27 0x345e49486191249 0x34663f684e711c9 0x221a68dc2ad06f5) (w 0x12841824d1d8c32 0x3f407f80749a3f 0xd203ac1ab0352 0x45c34640fd8906)))))))) (q (q (q (q (q (q (q (w 0xd7c15c8c4a81ff 0x7943c3837b06c2 0x348e1fc8b3a9a43 0xc822abc5570b7d) (w 0x349617188430066 0x33e2693c0670e45 0xf5432d402f805e 0x349e0168d2699f3)) (q (w 0x33b2694c23f06f5 0x89c6884ced88de 0x2e92695c3210646 0x2d8c3334ba58cf2) (w 0x1c743b68b63898e 0x2e62696c9591286 0xd043d54d2f8b3e 0xd8c3e881e31a42))) (q (q (w 0x34861b0835f1896 0x1be4409862503f5 0x171430b8495159e 0xf1422286690cce) (w 0x250c5a08adb0eda 0x17742ec8801101a 0x201c3f987fd1a42 0xd841af8c4b0466)) (q (w 0x2014278867b051e 0xd8c3e88365102a 0x166432d4495901e 0x9244e647fd8686) (w 0x195a690c37b0a86 0xb3c1894d318686 0x34c419e8d0e9a67 0x1c45454d318cae)))) (q (q (q (w 0x151c1474d3580da 0x28b609d8a2c9a6f 0x1f0c00680110f5d 0x1d9a69cc7c3000e) (w 0x2404008800d000e 0x4400381f49a77 0xcd46878cea9a7b 0x1c4154d3f8672)) (q (w 0x35064658011001a 0x350e466821b10e9 0x25846a2c1610fbd 0x1d641494d47838a) (w 0x1b3c4b247598c02 0x15dc21485b69a93 0x1a5439c8a670532 0x86c12e834f0dce))) (q (q (w 0x1cac69d8d410a9a 0x176c2ec85dd16c2 0xd9462182cf0bbe 0x343c05d89e9187a) (w 0x2954008800d000e 0x352e1b783730c86 0x7cc6a5831f1801 0x3405d8011000e)) (q (w 0xdcc107864314aa 0x5843f44d4b86de 0x264c1a7835104ba 0x195a6a6cd470d62) (w 0xf8c46c4d4f8c56 0x5cc6a24d51918e 0x352e5e18d4a9a8b 0x19542b5863508ad))))) (q (q (q (q (w 0x16745ce4d538bee 0xde41078d530ace 0x352c1a1833d06e6 0x18d4335898c9aa7) (w 0x174410785690caa 0x352c19e83431aa6 0x16742fa8bdc8cd7 0x15a42e8820f0cd6)) (q (w 0x352c1a1833d1aa6 0x32a453b83108beb 0x177c5b0466b8436 0xd0c19e85d114ef) (w 0x15343354b619a96 0xd94621466b859e 0x2d842ed872b0cd6 0x1c69d89e90e5e))) (q (q (w 0x343c00680bb0022 0x17042e685d11802 0xce419e83270ad2 0x2e022e6cd4b0686) (w 0x8ec2c984070922 0x16dc30286010786 0x19ac14985730aee 0x1ce434a854d04ba)) (q (w 0x1b5c51c86db14ce 0x174610d82cf0622 0x19ae2e885d919ad 0x27a461e83651886) (w 0x7dc376837d0e56 0xce460083270c86 0xcf41a1820f1a1e 0x19ac61e437d9a96)))) (q (q (q (w 0xd2c335c97513d2 0xce460083270c86 0x352c19e83431a1e 0x2d841b2889496c3) (w 0x1c2ad88ab11fa 0x352c1a1833d06fa 0xd943358c4286fb 0x342ad88ab11fa)) (q (w 0x3004193864306fa 0xcf41a18d0f0672 0x30d4484437d9a96 0x34ec33985d10a32) (w 0xc9c32183750bb2 0xe7c68783391802 0xe8447e88ab0ab6 0x15ac1b28c430bea))) (q (q (w 0xd0c2e6837d0022 0x29dc2ed8d4b067a 0xdcc6a58343067a 0x173604788d286fb) (w 0x1ed433e84bd15b5 0x20ba2e8c28f1122 0x17d63a9899909ca 0x19ae0068011000e)) (q (w 0x3400880071331 0x1d4c0f280148ce7 0x7940f1878294ef 0x2e0633e894696c3) (w 0x2f760b481730fa1 0x352e294852b1001 0x1e626a9c1630fb1 0x25826aac1db03ba)))))) (q (q (q (q (q (w 0x526abc29512ba 0x19f429b4d59801a 0x23b43394d5b897a 0x44003872a8ce7) (w 0x30f26aec8fd001a 0x26242164c3d8022 0x299435e4989852a 0x221c10d891894cb)) (q (w 0x35266a486bc9abf 0x24c26b0c0e30c09 0xf3c49843d187a2 0x7dc1fb8cc49ac7) (w 0x24c4308857b01e2 0xe8c2508acb01fa 0x29f428e8a8b07a2 0xf4624184d715aa))) (q (q (w 0x26a257cc52d15f1 0xb40e64d6582c2 0x7ea6b4c1cf1acf 0xbde2b1823505ee) (w 0x30e1eb80c300a1 0x35ae2b585670ca9 0x22046b6c21b1225 0x2cd26b7c29712ca)) (q (w 0x35c61c6838b072a 0x1c9a6b9c9910991 0x22c0e247278d4a 0x13a437d4d7582e6) (w 0x12e45804d7789da 0xdae0bf836a9603 0x73a6bcc17b13ad 0x299c2d94d7b814e)))) (q (q (q (w 0x35fe0be8aa89afb 0x19fa6c0c48d08f1 0x2fac35e4d8382de 0x115622a854697d7) (w 0x151c2a1850b08b1 0x19a42d784c89b0b 0x12341e28bb88b5f 0x27044f68b629b0f)) (q (w 0xd4c4ca81c896c7 0x32763178c9c9b13 0x19fa6c5c4590a8d 0xf143784d8d823e) (w 0x15c24c80d9003a 0x14ec29e8667081a 0x6ac0d481c50386 0x1ab44e187290eda))) (q (q (w 0x13c41a886e90dc2 0x15e33d852702c2 0x149c0b984e30d1d 0xc1c0ac40d98cf6) (w 0x2af2206c3010353 0x139443644998e32 0x152623185488e33 0x2d025c2c6171709)) (q (w 0xf0c2c94d8f89ca 0x32a26c8c5730aee 0x9442fb45518aa2 0xcb410983109b27) (w 0xa640df83169b2b 0x360e0b58d829b2f 0x278a6c6c11d1b19 0x95412d82190426))))) (q (q (q (q (w 0x366e25c85369b33 0x1b8a6cec4e30ccd 0x36861618d9f84ba 0x7ec2a7861d0c01) (w 0xa8c14b461d8e62 0x25c048868a9b47 0x369e07c82e89b4b 0x16226d4c3450cb1)) (q (w 0xba26d5c5e10ab2 0x5cc5b14dad86de 0x36be0b989b309c6 0x11826d8c3e31665) (w 0x9741a7446188b6 0x36d616d8b229b67 0x36de32c82ff1661 0x18ca6dcc08f0859))) (q (q (w 0x1d442e5463385b6 0x36463a18d908ea3 0x36ee17d8301063d 0x29d26dec09d12c1) (w 0x88c6634a7587c6 0x84408883229b7f 0x26926e0c299038e 0x370e2a3854308be)) (q (w 0xce42ca82b11645 0xb5e36a82d69b8b 0x1b5649784e311cd 0x5e26e3c9410a7d) (w 0xa620bcc6870d52 0xb5a343c1c712ba 0x196a16bc1ef01c2 0x2e6a2d1c3a30b46)))) (q (q (q (w 0x315c3d046a993da 0x2b4e0b18ad292bb 0x231262bca7b0cb1 0x14fc2718dc98892) (w 0x138c5b94dcb8a76 0x339667287f896e7 0x34f26e6c09d038d 0x66a69ec20f001a)) (q (w 0x2ea6e7c011001a 0x2b4a15bc2b7057a 0x283c48442bd89ca 0x30f64848c3c95a7) (w 0x105603885b90829 0x20ea2dcc1f3063d 0x138c3cb4dd189c6 0x32ac40a4dd38f4e))) (q (q (w 0x1fac0b188e29957 0x2ec69e835c9bab 0x12b61dd84ac9baf 0x2740e284e50931) (w 0x203c6ea88e3123a 0x13ac37d44998fd6 0x2f341914dd989de 0x376e35c8c0e979b)) (q (w 0x2f326eec1730db1 0x2f363bf86bd0222 0x1f726efc2c31679 0x331a6f0c8c502d2) (w 0x9745f54de3844e 0x379e1618ba09bcb 0x303a6f4c5950cb5 0x100c2644deb9386))))))) (q (q (q (q (q (q (w 0x13845848b4113da 0x37be6888b229bdb 0x356600380111ab1 0x21ba17fc2ff0175) (w 0x18d432c4df182e6 0x37ce1228cc68c6b 0x24822dcc1f70b71 0xc1dd4a47948e)) (q (w 0x48635081209beb 0xcce19982db1741 0xe061bf838115f1 0x2cf2350c07b0199) (w 0x1240aa4af9859e 0x366e2238d9a9bef 0xcfe19f862f0cb1 0x1d4a6fcc4a302ad))) (q (q (w 0x37ee00680070022 0x3400380110e7d 0x240c45b89489bfb 0x138c47049499082) (w 0x5dc3454dff9246 0x14d42d14e0182ea 0x289e12e8a268b47 0x2cca55ec4e51579)) (q (w 0x34f23a4c25d0e92 0x7643ec42818502 0x381610d8cee9c07 0xdea703c09d119d) (w 0x5840e24da39b46 0x376c38f4e0983b2 0x248255ecabd03b2 0x376e491891d06fa)))) (q (q (q (w 0x22644068d750f3d 0x20046ba87949c17 0x1fa404e8e089aeb 0x382644c88cf101a) (w 0x1f7c04e81d91a8d 0x383644788c51006 0x383e1b9836f1a1d 0x77c3c24e118b32)) (q (w 0xdbc67f4e1383b2 0xc243074e1586e6 0x1fbc60588e69c2f 0x1dda70cc89f1242) (w 0x1fbc4098e1b82c2 0x303c7064e1d913e 0x388633d89289c3f 0x2472617cc2f1029))) (q (q (w 0x1e1a711c89b04ba 0x1fea60ace13182a 0x2e32712c88d013a 0x290a713c37b199e) (w 0x256c6a34a4384ba 0x38ae0ec8af09c53 0x351c70fce1f0fb1 0x11e638784789c5b)) (q (w 0x1e12717c1d70fc1 0x7f2718c78f02c2 0x2382719c38907f2 0x36f43d54e0b9c16) (w 0x38d63dd87bd0f6a 0x20ba71bc33119fd 0x38e6008800d000e 0x38ee47382bd0fdd))))) (q (q (q (q (w 0x38f60ee81d90f51 0x38f43d581e30fa1 0x37f64828dfc9c7f 0x39063dd84bd11a9) (w 0x390e4738173113d 0x227a71cc8dd1c71 0x38d46de8e45897a 0x1e0a71acc691c82)) (q (w 0x390422487a5097a 0x3562723c53b0a7a 0x79c3c24e498f36 0x37ea5b0cb610f52) (w 0x24ba725cd3903c6 0x387a726c7cf097a 0x2b6a70fc7fb1c4a 0x39143da4e4f942a))) (q (q (w 0x394627887ee9c8b 0x394e3ee84f111ad 0x14fc29d84e319e1 0x391c2718e4c9cab) (w 0xacc15f8dfc9caf 0x3946728892e9cb3 0x325a72ace571ca9 0x92c5cc4e578572)) (q (w 0x14bc49c853a9cb7 0x77c0f387aa9cbb 0x1e1c0ee87829cbf 0xcd44c24e619cbe) (w 0x23140478796930b 0x1ef427187ce9cc7 0x30f2732cdd303ce 0x78c3f54e6795b2)))) (q (q (q (w 0x78c3f24e698f92 0x331a725ce4b1a72 0x2c9c05d4e6b9b76 0x2c9e2ed8c811646) (w 0x39b615982b512b9 0x30f2737ca550175 0xdb471c4e7186da 0x25746e34e7386e2)) (q (w 0x138c4714dc7984e 0x383c05d89e89ceb 0x18ac62a836f1cef 0x30c461b86d898ab) (w 0x39ee41080ba9cf3 0x2c8c16d8c350ad6 0x39f62ec85db0ed6 0x313473fc3190a39))) (q (q (w 0x17643b58e7d0672 0x283c73d4e7d8bb6 0x178459182db0906 0x24fc72e4e818516) (w 0x134c0af84dd0386 0x3a0e2c28614927f 0x3a165cc857d1261 0xc8c2c3c5870961)) (q (w 0x3a0e741831e9d0f 0x39ea49fc93f09b5 0x283c7418e8985b6 0xa2c2f684831d17) (w 0x70c04e8c369d1b 0xe6458b4e8f838e 0x39f47408e8c9d23 0x12842694e7d8516)))))) (q (q (q (q (q (w 0x313430885bb12d6 0x3a362dd84d29d03 0x3a062418e7f1d01 0x3134749c5831261) (w 0x3a5e18c84aa9d2b 0x2b9274cce9112d5 0x3a6e4b5839d0942 0x1dac2418e991869)) (q (w 0xce46b885db0bb2 0x3a0619c8e809d3b 0x3a0474d8e7f0c21 0x39f673e83390906) (w 0x24fc66c83bb1261 0x44409f81371c66 0x39fe24185e10956 0x2c146134e9f866a))) (q (q (w 0x397439686b9038e 0x306c03784d709ba 0x444742893f1ae2 0x17b40228e871d06) (w 0x3a7c24183350516 0x7740a18e7d130a 0x2a461c48a909cfb 0x120c5078e7b1851)) (q (w 0x10e42694e7b9856 0x10e62418acb1262 0x10e459a83391cf5 0x178c24185e70ed6) (w 0x2a2c0d884d29cf7 0x33645228a910906 0x179c3b58439166a 0xcd42418a0f0bc6)))) (q (q (q (w 0x2a465018c1a8873 0x10e673e84391cf5 0x1ae470f8a2f1c19 0x3a245914e7b8e5a) (w 0xa2c19c8a131cfb 0xa242df4e858bc2 0x2c8c0fb8dfd04d6 0x2a3c191426b8516)) (q (w 0x138c3b44e87827e 0x3a2671c884f1886 0x39ee50a8e7b1cb9 0xf740888e8906e2) (w 0x3a1c117826b0646 0xa2c59182db0c16 0x35c42f085d90a5e 0x39ea135c4871d0a))) (q (q (w 0x1bdc706460b8a5e 0x1c9435c87171c5a 0x28543058e5d0e5a 0xdc46fe460b8a5e) (w 0x9ac198860b0def 0x3a142ec814308de 0x39f2135c1dd0872 0x3a5c308460b8516)) (q (w 0x9ac507860b1d32 0x9ae2f08e851ae2 0x2c8c305ccbd169d 0x2e6273dc3390bb6) (w 0x39f6658857f8afe 0x39ee73d85ed0c16 0xce45098821164d 0x2dd65ba8b98964f))))) (q (q (q (q (w 0x2c9e73d8b270bda 0x350469d83e31d11 0x1aa44474e7b9c72 0x353435888a10fb2) (w 0xf743b446a99c5a 0x2747128073118a 0x28540ce86a90106 0x39ec1b882870506)) (q (w 0x8bc0fb83230222 0x2c8c16182db1d0e 0x121c237852f0516 0x34ec6e8884e833b) (w 0x372a354ce391a82 0x39546e988e918d2 0x2c0c70c4dcb9c8e 0x1ac435789930e4a))) (q (q (w 0x263a581c52f142a 0x38d470f8e0d02e6 0x50c2978a151606 0x385c6754dd183ba) (w 0x263a2c2c31f0b0a 0x38662718173097a 0x38e44278c431cde 0x161416d882103ba)) (q (w 0x9ac1458b2708de 0x386467f45858872 0x77471c884f1886 0x37442c2833106e2) (w 0x9ac1458b2708de 0xdc435445858872 0x37442c2819d0662 0x9ac5938d7108de)))) (q (q (q (w 0x676145843903ba 0x2c3462645859d16 0x9ac59385851d2e 0x2cd22c2c19d0516) (w 0x6742c2876b1d22 0xa2c1358b271ae2 0x309c4a08dca833b 0x16161458b8c84d7)) (q (w 0x1ff4135cb0504d5 0xcd411383230222 0x80c4e38b248d53 0xeec2534941866a) (w 0x4fc4a0860b19b2 0x32f432b4941866a 0xc8419184ab048a 0x1aa635483351282))) (q (q (w 0x1aa419a811104d5 0x1aa6694832284d7 0x50c0ce833504d6 0x2ee20cec43903ba) (w 0x14ec07284b50976 0x27b43928a27098e 0x1ac435784031326 0x774517876901b2)) (q (w 0x24a206cc17309c6 0x23a2135c53b1cea 0x2e623b4c8a102e6 0x2c8c3058cd91966) (w 0x362305c28b0bce 0x34ec4278c430ab6 0x319a06cc0bb1c72 0x2c0c56d8e451c56)))))))))) (q (q (q (q (q (w 0xb6c06c8371142a 0x14bc14585e71646 0x10e42fc81dd0286 0x33f206cc19d0bc6) (w 0x3624a0c37106da 0x366088819d0c16 0x50c305c52f1271 0x179c743822e938f)) (q (w 0x67414580d90646 0x6762ee819c81b3 0x2514135c9c704d5 0x393a581c43903ba) (w 0x2bb42574b0d86e2 0xce40ce8b0295db 0x92c64b40d981b2 0x5cc3c7419d9732))) (q (q (w 0x71c0e1808b0f2e 0x9ac39686b91607 0x774088819d130a 0x36419a8b050872) (w 0x36606c83350d52 0x6761028d071649 0x2e42135c3311a7d 0x7cc3968ac50d72)) (q (w 0x28545cc8d711cba 0x3a7c122813706c6 0x14bc2f185e10aaa 0x44469288430bb2) (w 0xb8c1b0826b0642 0xce473e8b2284d7 0x4fc0fc443985c6 0x33ac1b08d0e8aab)))) (q (q (q (w 0xb8c1af84390d53 0x155609b85548873 0x2c941228b991a11 0x9ac1af8439066a) (w 0x50c14580d905c6 0x15fc59140d983ba 0x10e665883390516 0x3c42bfc2fb05dd)) (q (w 0x1dfa21cc0d90872 0x33fa396c1dd184e 0x3902421c84f1cce 0x2b160ee81431862) (w 0x2c362978b0d1085 0x2482593c37117a9 0x30c44654b919c3a 0x2f544a08e7897ab))) (q (q (w 0xcc08881dd026e 0xa2c18f8b230bce 0x1e9456c87a69283 0x33660e3808b0f46) (w 0x341e42183711cf1 0x177408881dd158a 0xcc419380d90872 0x256c66c4ac59282)) (q (w 0x271e08881dd138e 0x50c29789391a0d 0x2bac0674cd983ba 0x1f44a384430882) (w 0xacc39f83f70142 0x336449c8843161a 0x2b144e38137027e 0x14bc4a083270662))))) (w 0x44406c81dd0286 0x4398872 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(23,101167351849095),(26,1720455),(28,11677712430),(30,3122240455364105195389349438561857214248787978),(31,1302623),(34,127007687368839),(38,7822338328240803946633),(43,20771215915279992755492794126762762269),(58,3166841946425577551089311086220187494791651334),(59,13651113095330943262770),(63,66498447057536491931697290),(68,100949106390483070995275783),(82,936862535503716487),(89,932332543839166510),(92,927837191354318991),(93,1026919683100868776),(97,941344690694856838),(108,41875610945892349023510283760074743833),(115,7822248248550802792584),(126,16309248135),(127,1012654900665982928595003260938),(128,102266796662930),(133,544757393989323757898312097932),(144,14462490561363849658374),(150,1058466873409224843),(153,101167351980179),(188,1825580289944514897476308764278790),(193,1094495670428213395),(196,990912328639144093),(204,7490215850328657715346),(206,76171477315285562537951401),(207,8412728724089973891266),(212,101167217713302),(215,121508115734677),(222,138555110105300),(224,17780331215455261638169468966365478926),(244,80273610948643),(249,873790146729820294),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(253,14905419600110310195234),(254,873791246241448070),(255,873793445264703622),(256,873797843311214726),(263,107214464712872),(272,10847144907794660253702),(277,8560329705973257543854),(278,1035927981531660455),(279,1035923583082487942),(280,55919534564749182701256838),(283,891425031574011810672575840326),(288,12550660243),(296,8597119583838369095820),(305,163425616307353245215308726278),(306,10994736881380184383498),(309,2810224688525371307936421791379857234989416479),(313,1053944579064430763),(314,1053937981860438154),(315,128655344099466),(320,1026919682966642856),(327,1835103),(334,125356607938735),(347,8892357563211104788625),(350,2596388618048149642738140813959190),(362,14757656497436332810258),(363,282270278373146871828672757766),(372,837769598330101906),(373,1089973376620331187),(374,1089971177462849682),(375,1089973376486105234),(379,14905496164052754554914),(380,1139547611231699126),(382,116560246309013),(383,1103507265045233832),(386,623997044361407791260415721672),(409,133602945179801),(415,136905506594969),(436,711647911263723535),(437,932347937874485393),(446,16980582641),(448,2914887322415409610766),(455,14794739153262386675778),(469,1468216364308684806),(470,14295490707),(473,10671595667),(477,1035941177416278150),(488,1094502817858281626),(492,7748452219420131205149),(496,15503376519),(500,12175256455500821782538),(501,262473514573395310948597170186),(502,12175328519691929477130),(509,981897982156300426),(510,8634062630277010899082),(511,1053962173263995018),(518,12147957910),(522,130305953980587),(525,53199082445646305766228104),(540,23020725006381455626529416678010441430317947674649),(541,8080606234080112173199),(554,15101190289),(555,8892357587952331268290),(556,8412728724089973784721),(560,8892357580805304238225),(564,1080987069898670224),(565,8892141388778314014750),(571,1522266157712302098),(572,1751962932847730706),(575,136903493353653),(581,1089990970819895442),(586,123157852962846),(588,39881586497184346132115045017213853728),(598,8486448143091262210182),(607,297135835857880420980431011864),(615,133055739748507),(634,13318999609771288756258),(639,9335079443522806939842),(642,68916852301775236653883546),(650,9335079443521531822237),(653,1135030266232520860),(654,16309248150),(666,1139547611030405333),(676,132506252443793),(679,194620672491619),(680,896375582583995310105178890287),(681,194621209395299),(682,124806851911818),(683,1090000867967975594),(684,16242262243),(703,133053390676114),(706,1080965076914143279),(707,127007687237782),(712,1621353597059530792),(713,1621361843598065704),(721,5132066196407472442720089462472873),(722,1117024664621465768),(723,1080992019110232232),(724,74962293209714411527602344),(725,1117024664621293736),(727,63145347830456800377844449370605707290),(732,7158165463545855164550),(734,6715326495144419672203),(739,133053122240658),(740,269902968788159846498022473772),(741,1639378441399271468),(742,8929151935873978343439),(743,9335169527061703000269),(744,67706708771828323725033504),(745,9335151511563212128460),(746,1135037413930541228),(747,138554573168844),(762,67707889381477186628796509),(765,1228871),(766,63145348290971402350547985950191345693),(773,1117024659184558169),(782,549957784193497929607120731413282958934050),(783,601707171482019217629267410998),(784,13651153627726985224245),(787,13724936101522781667380),(788,13724936103172250435636),(793,1139544311555612853),(794,139104932765880),(796,9187564044322335940742),(797,1135043461982863540),(798,9335169527061367455956),(799,1135041812513849524),(800,1135043461982617780),(807,931039717589282765552942252104),(808,139104530219221),(816,9298280542513038762185),(817,8929066404872709161106),(821,564568365803622983227350941789),(825,1008905284121591904),(826,56524034291472454583992463),(827,28455207006),(831,14351864145614343323654),(832,13651153631026661179442),(833,14499438098204019736582),(834,10671571097),(835,232746933813729620145547165710),(836,14315123789751604543522),(837,14942159955973048975366),(838,15089733908562725388294),(839,2596388618048186500197491214073878),(840,229252134158362),(841,4722789852024635015190),(842,3481903),(843,1292559484488826894),(844,3547451),(845,1859759),(848,7674552679528794251400),(850,3449113),(851,3514649),(852,76171477315259723813372072),(853,3416349),(854,3514653),(855,3383583),(859,4722789838828884672526),(860,3547423),(861,14499591248083033849922),(862,28992077918),(863,990912328437547147),(869,4722789847075960176654),(871,3547439),(873,13355924648406880313355),(874,9298276025712023183453),(876,4722789838828884672534),(879,3547447),(880,3383611),(881,576512433309761578),(885,13872496542762679066649),(886,80273610948709),(887,38690090763102576200327190),(888,2028448957264014187361744988487686),(889,3187043),(890,14647165200672710262850),(891,131953476305053),(892,14942313105852063088706),(893,15052993570294320398402),(895,921139219441970303187357958226),(896,1630361895557636173),(898,3383631),(900,3481935),(901,3514703),(903,3187027),(906,10671562894),(907,3383643),(908,104575662488404121520398365),(910,3514715),(912,117581687070618017579352148),(913,711649014735487006),(915,2892057),(916,3514721),(917,1035908187906162790),(918,34230825868744381210708917277690109974),(919,1089951383434608754),(922,35063091988392191936053318),(923,3449191),(924,3481959),(927,131951194357894),(930,3383659),(931,3416427),(932,264948790484262715057731133471),(935,4722888963654916227154),(936,307042076661049923723839471650),(937,702641815480746012),(938,32342381650910976496230442),(939,1135009373095297180),(940,287236849347309189185243791398),(941,3449203),(944,1116972981198831736),(946,3449209),(947,1053922586415644778),(948,9298140900131283918875),(949,15705358563),(951,4722929496601989464156),(952,16645005533),(954,4722911482202540408888),(955,1414189110826229786),(956,11812544649),(957,28186771550),(958,563003285842886688),(959,4722789838828884639758),(960,12802463769505168965646),(964,1414180314733232157),(965,16980386011),(983,684627416971264024),(988,1507377),(1001,837771247530205330),(1002,6420169582762187407393),(1018,14094327955),(1019,1843293),(1022,16711999657),(1035,139104933011639),(1036,1139505275000307742),(1038,69518621698681120282239015),(1040,1507501),(1041,136905573933257),(1042,1135044011537178808),(1043,8929066404873044705419),(1045,927821796849270862),(1047,981864992377716826),(1049,1008905283852796000),(1050,23287824478),(1051,15101239446),(1053,4722848418613416312911),(1055,2454431560583041301546289728946210),(1057,5111781311526360184714158991409208),(1059,1035943925054292115),(1061,128654538793098),(1063,1135006073687965820),(1064,133055538389193),(1065,16712007861),(1067,113810125013137),(1068,113809252499590),(1069,8265127720761850642528),(1071,8265136760399987286172),(1073,13208413748962376736809),(1074,990912328639078547),(1078,104575551798932480008347677),(1110,8633918497494601515146),(1111,1053958323832209555),(1176,16309248198),(1177,31131869222130632009891854),(1178,2941231),(1179,9150621011629736509529),(1180,1117024664016846937),(1181,8264979067335235330075),(1182,8486484160886587252763),(1183,2765619112081917561277912552204649202748481558),(1185,27717009502),(1186,23690477662),(1187,4722803383716452892704),(1188,72538648572195291275821096),(1189,38689869460746878073749542),(1190,8486326530506415587462),(1191,133605428519114),(1192,8412670175645416308881),(1193,133605830647955),(1194,11142297321521979711530),(1195,1080983767806124125),(1196,28723642462),(1197,19261292638),(1198,1080977169931051089),(1199,16711549081),(1200,10551947470165694996494),(1201,1630427866859126826),(1202,11142315338119512449038),(1203,8965991420966902775942),(1204,100615985512590),(1205,1135043461982617785),(1206,14027399318),(1207,15503515798),(1208,11179150264627227738126),(1209,10551974489564368805902),(1210,837771247731761298),(1211,1139547611231568050),(1212,102816753590396),(1213,16175079631),(1214,1135044011537342665),(1215,92919001415816),(1216,86871955701790),(1217,22482518110),(1218,16174735529),(1219,16175079625),(1220,232756908816962640674497576974),(1221,3449143),(1222,8892357587952868163778),(1223,316941969902793790644325449754),(1224,190769227186202),(1225,3416379),(1226,2580767),(1227,1134987379708313724),(1228,1008886590141939808),(1229,837749804301860922),(1230,6862904954082770862138),(1231,1135009373028253852),(1232,68917073748282960456048834),(1233,1139536065151492290),(1234,9335079445721964413122),(1235,1139531116141191322),(1236,86441664338046867269173273),(1237,67705712620638843091812430),(1238,878304192523108507),(1239,10671538311),(1240,14765744323),(1241,172635338530842),(1242,1292563883072208918),(1243,16980418780),(1244,2547999),(1245,819735405792378934),(1246,38689426680315922522431502),(1247,1053962723153666195),(1248,3416445),(1249,3514655),(1250,139104933011640),(1252,113810125045899),(1253,113812004135051),(1254,121508384153736),(1255,56523997397979358288265270),(1256,14315123807345938333762),(1257,123707340300424),(1258,96217939001483),(1259,87421510426771),(1260,102815008759955),(1261,16309330098),(1262,824241204979908742),(1263,842260551895662682),(1264,1597590),(1265,16616688732438838669006218255830958086),(1266,2580791),(1267,2176963526167573512214),(1268,1139547611231699122),(1269,14698143891),(1270,3416411),(1271,1134993976173994014),(1272,1135044010932404326),(1273,2744607),(1274,24181431293125797785845777),(1275,136354475286653),(1276,1117015863494451230),(1277,1117015865105063990),(1278,14832279698),(1279,954862087452139666),(1280,113261375897646),(1281,990912328639307915),(1282,599232499111764944048062873734),(1283,8633787858466026315806),(1284,8929278060856559296542),(1285,8265123215508995563547),(1286,1117019166458519654),(1287,16309330130),(1288,136355549806721),(1289,16711983288),(1290,1135030266030686301),(1291,1080987070167130256),(1292,1116994424628682904),(1293,3039547),(1294,7637699726526800527495),(1295,2176968032516785356826),(1296,8486484158686758821927),(1297,4706083594901575758522055013187720),(1298,15200693644016407478328),(1299,94904624852840169098043423),(1300,56220437682920203387068467),(1301,1400645325454360590),(1302,716155913770188824),(1303,10551947470165694996502),(1304,2028404384168011861222355525255174),(1305,2170465435547780508135207559380998),(1306,87421509361679),(1307,9298275992726473170974),(1308,3416435),(1309,11142315338119445266446),(1310,8523422699330777702594),(1311,15772418144),(1312,10671562835),(1313,3947868971642804027406),(1314,138550948733084),(1315,9150639005139001606187),(1316,2089335797133173826439968242941962),(1317,15503835214),(1318,990912328639144095),(1319,11437445227251558113302),(1320,14094090311),(1321,6288294749438710112992674367979542),(1322,15369437304),(1323,13208332681418425950255),(1324,3121467),(1325,113810125013127),(1326,114852675792886373586575389),(1327,96217939001479),(1328,8264857500385557954656),(1329,1878064824006098994),(1330,4722789847626051567654),(1331,3481963),(1332,11437499272096421175334),(1333,12765709902292852490266),(1334,94018915745931),(1335,29922832695026112912244742),(1336,13288857753),(1337,1414193508872806426),(1338,109411771653779054783848495),(1339,47153494062834282639663137),(1340,15638012054),(1341,16443654365),(1342,14698438810),(1343,599232499111764944048062873743),(1344,130873009199293903900368938),(1345,94909679945352030904270907),(1346,9298086821201158496334),(1347,132506252443855),(1348,13893181590),(1349,133605361270938),(1350,8412728729038447247554),(1351,11208409223),(1352,544759813722756084648448811142),(1353,120407194755214),(1354,8412710709141372993730),(1355,10671538323),(1356,8486511180284925698087),(1357,1612416766616059942),(1358,9187577558973267345608),(1359,136901547139241),(1360,1914089222441615402),(1361,1035935120370294823),(1362,1302663),(1363,195),(1364,87421510361227),(1365,15101214927),(1366,1135044011537268948),(1367,1135009372759728284),(1368,3947868970543292301326),(1369,1482928),(1370,131953543463056),(1371,515043508832489561450664263814),(1372,62871522033746114272919691),(1373,1843405),(1374,32342344752912628957028366),(1375,136905573728361),(1376,7261870236196289693586831184281622),(1377,10671513742),(1379,16308953235),(1380,5111736728760132059917142681968796),(1381,133605831188693),(1382,1094498968963555482),(1383,16712106153),(1384,6715398548333900587023),(1385,15369650290),(1386,120410617782426),(1387,133605764063437),(1388,4612231017210527285304),(1389,4722803383716721393696),(1390,4722789871818260496410),(1391,133605831123122),(1392,563003285842837578),(1393,2028466290842674116885172300431366),(1394,8634067138824709456076),(1395,232749654376493142173167042574),(1396,7505387856700126030729720984199195),(1398,101715027345545),(1399,262466865186225991416331452422),(1400,86441664356061815668711446),(1401,5756068777307792465944),(1402,1121529913046163637),(1403,127007485812883),(1404,4722884448507799199770),(1405,900821639964467334),(1406,86441553675596823252877329),(1407,120407194837134),(1408,871548477747684348346489184288),(1409,5801308944721869864786460504481814),(1410,12349415569),(1411,15503868105),(1412,27918336094),(1413,38690238350587407785787421),(1415,932332544376094859),(1416,1121529913046376658),(1417,21140340830),(1418,4722789853673566847002),(1419,1035943376842195138),(1420,136905506963669),(1421,515044718053547159299254501514),(1422,1441849),(1423,15637807273),(1424,1950088878576943126),(1425,8486331036855090659496),(1426,100617260703910),(1427,125355601141899),(1428,1121529914053157077),(1429,136904768659667),(1430,16308682899),(1431,1139547611231781084),(1432,5111783787408652626005323712725159),(1433,12765561280205473407007),(1434,9298276039463033012434),(1435,1085495067505197165),(1436,1089990970819879113),(1437,986403780672577675),(1438,576512433309761562),(1439,76473561182725834091962572),(1440,4722803383716721328160),(1441,15503868111),(1442,1843281),(1443,10671538315),(1444,38689094571355955815170065),(1445,1035941177416237139),(1446,10551893412126692425745),(1447,16712106167),(1448,990879339733221515),(1449,104576695564619044209549341),(1450,111611101692043),(1451,133597307232307),(1452,282281160218219458583758716934),(1453,1053937981860438159),(1454,1414162722278776874),(1455,133055538405577),(1456,702645114417979425),(1457,8458366497383761163935109322858522),(1458,981886983818403975),(1459,539804123671108462435275817104),(1460,38689094629935189449990173),(1461,1094475876803010707),(1462,133056410894537),(1463,828762948696940713),(1464,133056008241353),(1465,4722929496601251266651),(1466,136904701526199),(1467,1094477525197996179),(1468,466993),(1469,492728548786953075409384194062),(1470,679959),(1471,1622039),(1472,4464548966684519170080),(1473,87421241925767),(1474,1666466566462398514),(1475,27808651491856696255627278),(1476,138554908754132),(1477,10671472663),(1478,1080965077316993168),(1479,9298280542511964815540),(1480,777501306705948902544131424303),(1481,120960977551387),(1482,1228883),(1483,16711614581),(1484,16712007863),(1485,12765709898993713274909),(1486,1139536065151434946),(1487,1855553423610380380),(1488,101167352135833),(1489,14094033031),(1490,563016481593081948),(1491,1765467133854670854),(1492,8929061901822569136274),(1493,15503450247),(1494,109420847483397314911485994),(1495,680007),(1496,901329760961706433388141428779),(1497,14094164121),(1498,13288857735),(1499,16309076115),(1500,34458075586179676921987090),(1501,16712007833),(1502,104576031423286146071412815),(1503,133604555956371),(1504,8929264565456209174663),(1505,16712081577),(1506,120407194837142),(1507,1121523313157791897),(1508,84122572841096),(1509,133055538430150),(1510,3732416491815380238939521087168526),(1511,1099011915244781735),(1512,133605361311945),(1513,1711436585998639196),(1514,567038802395204166381585293334),(1515,127007687123079),(1516,16174743697),(1517,1085482972743270594),(1518,711654509138894875),(1519,7674768884196946591880),(1520,68917073748277462763585693),(1521,139104932528309),(1522,8486497686535857045698),(1523,232749654376493142173167067150),(1524,108864671637642),(1525,576512433309696026),(1526,1950089428668301334),(1527,1562779860714438678),(1528,6715331001493094449206),(1529,74960116147105199498666038),(1530,1058448728716075162),(1531,10671472775),(1532,1058448728715903115),(1533,123615100291544634567647238),(1534,122407096840658888262115334),(1535,8412728729037172129949),(1536,819754099772031030),(1537,11812544665),(1538,11342651537),(1539,100066833702966),(1540,102816552386614),(1541,11585037213481465929757),(1542,101716369547318),(1543,10551947455322220896270),(1544,13892829214),(1545,12349415561),(1546,711654512695975969),(1547,13892763783),(1548,1121521663957368967),(1549,873796744135131270),(1550,13651113095330338922551),(1551,120407194714251),(1552,8966135548799832473746),(1553,87421711663243),(1554,8412728729037641891997),(1555,927828394320977935),(1556,133605831172274),(1557,133605831172277),(1558,8966135553747634798738),(1559,9298167906338033598497),(1560,38689094571364202219560982),(1561,981872140075745370),(1562,134156727894235),(1563,7600896314770914394139),(1564,1080966175754780699),(1565,871548477895258300936769241117),(1566,1089970077414260850),(1567,1026919682966675591),(1568,68915929865480813361356946),(1569,837768498281513018),(1570,986391134678106271),(1571,96217938993287),(1572,120407194804371),(1573,810742502202261534),(1574,9298276039463032791218),(1575,120409812025491),(1576,7139725130917956001269065820905489),(1577,100616455315603),(1578,9335174031210213769384),(1579,136905439813816),(1580,1135026963334570077),(1581,8264857502583775559738),(1582,54408008319311827923263546),(1583,73450028905343130795131018),(1584,12282224782),(1585,10403102867),(1586,1099011912761753775),(1587,9150287705671201398812),(1588,9150566928848098377817),(1589,8264979100320718872634),(1590,1302675),(1591,55012618834602977765089422),(1592,15237433987234829778958),(1593,100949253964441708053258310),(1594,824246152782233734),(1595,102815814115470),(1596,824246152782291087),(1597,9150512881256066981969),(1598,9298248997517256466510),(1599,9298248963432396005392),(1600,1974499),(1601,9298172444576438714524),(1602,1135030815786959004),(1603,623995230345403495819062558876),(1604,8486321992267675230262),(1605,73146911988708436817862795),(1606,828755250840281223),(1607,11745353863),(1608,6789199049178161004692),(1609,1135028616763613340),(1610,1135030815786868892),(1611,16711549097),(1612,945855987910377618),(1613,1058466873409249419),(1614,16712097973),(1615,1896078671618916402),(1616,16980582581),(1617,8043492043707663343646),(1618,104576031423286146071388186),(1619,73148498570860252624437448),(1620,13355929156955920621615),(1621,9298140884736309698590),(1622,75264229494205887253414082),(1623,138555109933185),(1624,136901480038566),(1625,128106997809320),(1626,5829855740962542395422),(1627,12282364073),(1628,12282355881),(1629,101167352037535),(1630,134704335896755),(1631,1080981022584717456),(1632,9298212923638247186507),(1633,136901681406102),(1634,1049465171109068994),(1635,8929061902373466046630),(1636,941344690761965702),(1637,15101141129),(1638,101167352037529),(1639,828762948629766297),(1640,92369581219870),(1641,1085466478122352670),(1642,8892344068353730928655),(1643,1121524962492252266),(1645,9298167934925336166493),(1646,6789158515682003042448),(1647,1085467577835462710),(1648,819754100107386934),(1649,15101288605),(1650,7600878300365559554063),(1651,716156463526002742),(1652,87421443252359),(1653,9298276039463032750258),(1654,120406858768467),(1655,13208386729564038815782),(1656,9298086833846011830353),(1657,7600761199081552486428),(1658,12282405014),(1659,599232499111751435999570624679),(1660,136903225057464),(1661,100615985537171),(1662,68915413320611904489668742),(1663,1116991675178483832),(1664,13087727775),(1665,13355924648408021327914),(1666,76171477315281164759933111),(1669,73450729886136926427553966),(1670,76171477310752275358351477),(1671,124806650757288),(1672,8412557571359201657000),(1673,564559297457987292910505246854),(1674,1135041812513841332),(1675,1135040163111444597),(1676,8929206002164486258781),(1677,12349464745),(1678,9150404784419448447030),(1679,5111783788315420822729689170419912),(1680,123707407540377),(1681,1058466323049701515),(1683,5829869268257387700254),(1684,12349415591),(1685,69823878640316744065187990),(1686,601692661014597149105536589850),(1687,136905372393641),(1688,1121530463204958380),(1689,11437499272096421175318),(1690,133605361016971),(1691,1704031),(1692,810742502202212376),(1693,1053941280395296874),(1694,1026919682631098536),(1696,927840490828922958),(1697,8486430115490425069607),(1698,981870484633411611),(1699,708167594684214036332414230542),(1700,38689574254270711222099982),(1701,113260301639771),(1702,38884340828268089537329373087879389198),(1703,1139547611231748280),(1704,8265123242997524987979),(1705,6862891406993494630427),(1706,1008885483583037465),(1707,225322920576877649162462814222),(1708,8412526040113757683728),(1709,106389936675054052161749017),(1710,1035926881885814886),(1711,9150620988537844391975),(1712,13651108582381641228307),(1713,133605361328329),(1714,86441664356074460052430873),(1715,87421510344839),(1716,10671571079),(1717,2040037),(1718,8634112112688173015079),(1719,747786514375139103323181146126),(1720,138555110088899),(1721,28413151371721600143802394),(1722,47524079416921671912502485365599625248),(1723,123315045737123898500644930),(1724,87421711753363),(1725,96217939001489),(1726,1914089222441812010),(1727,87421711687819),(1728,1522279352187379730),(1729,117570471193471488694116358),(1730,1026944423119003793),(1731,34458075608697675394416658),(1732,28411933665912711857487886),(1733,1026944424327266449),(1734,117570471175457090184601610),(1735,38689205319406831364472861),(1736,123323642009937538569273382),(1737,72846488431829688402452620),(1738,11437526291494759424041),(1739,6288294709540321106910483858055195),(1740,2028404386284037923464322595741730),(1741,871548477747684348347361648713),(1742,14020102025498824810587),(1743,4722848419710780194863),(1744,6604510897970503704623),(1745,1360188245690073102),(1746,122406174417886809864421391),(1747,950361788171845811),(1748,16712106137),(1749,1089998668676251814),(1750,1139512972521398418),(1751,69292378558581835830669463462978478111),(1752,104576031414278396255363103),(1753,1414189110826254383),(1754,73450729872625577655386280),(1755,5111783787408652626005323712716967),(1756,100948774286038799349047313),(1757,12282405030),(1758,86441553765684210439553055),(1759,73146875104243433854066857),(1760,50184158065644464861326854018845368334),(1761,1139536065151385745),(1762,75264524651093524567433384),(1763,2676369842749191530955164320352798599383605270),(1764,8043708210992957235217),(1765,479159448337125967234458777065634606596128),(1766,86441664446142054620454934),(1767,564566551012904980684949651611),(1769,9298140877039728304144),(1770,1080983767805583387),(1771,8412557569709464420506),(1772,123314123386407213708361757),(1773,128651182932074),(1774,38689094625413994817773590),(1775,806214708352213018),(1776,8043708243427744768027),(1777,73148535320217816925634729),(1778,4722848419710780170266),(1779,101167351930931),(1780,136905372786872),(1781,15827716260403152658446),(1782,38689205319406831163146266),(1783,569521333742904006832356163752),(1784,6863008500583537827867),(1785,73148609107194111763841193),(1786,1035941177416278155),(1787,6789163011584847675537),(1788,995412625906122888),(1789,8412526040113757782044),(1790,131953476337832),(1791,9298212975316300472413),(1792,122407096840672632358789126),(1793,6862891410292029530143),(1794,108203104088588605979025455),(1795,8634004026296579121167),(1796,47524647443245514013252806691600973871),(1797,47524647472956074956047890093449797664),(1798,47524322924691855586526018587576713263),(1799,16980402344),(1800,1139547610560651491),(1801,702640713216827423),(1802,139104865288312),(1803,133605830860978),(1805,11585037195888474447901),(1807,389319253399075680964821144269426287566880),(1808,138554572284001),(1809,1080992565912002603),(1810,7600896314764337471503),(1811,8855265918329013084304),(1812,539789009958180624066190499854),(1815,8264843959342521901073),(1816,6862891436128740794384),(1817,8670956114573656211590),(1819,9150418327107859185784),(1820,981883686357368922),(1821,337596332612828941804275562976772607959062),(1822,702645111263338527),(1823,711654513232846881),(1824,9150512885652569923662),(1825,9150566947541339070491),(1826,9150422813660022513722),(1827,58491062362195244701993486051009331232),(1828,810742502202146832),(1829,54408008319310178454085665),(1830,9298275989428407902297),(1832,9298275991627162722397),(1833,9298086840441269624910),(1835,16711491729),(1836,98967926145169),(1837,136901480030377),(1838,7140022271286031101436025530712096),(1839,711652310518079505),(1840,711652313672720417),(1841,8043708236831480209423),(1842,76170370100764090078830625),(1844,1080949682677227553),(1845,1089973376754573478),(1846,927838841628008529),(1847,6789212565475876470904),(1848,1089965679099224178),(1849,119858043002970),(1851,76473745663674068514472104),(1852,34231393810884068181906870472183898134),(1854,136904701305010),(1855,181856112855357263427126976609953362956749332956839967),(1856,9298253517066379665591),(1857,8966158066797835116722),(1862,1058470721767563474),(1863,47524079486250547640262190856686264342),(1865,133606166782171),(1866,76171477315283915686486194),(1868,623996742240588305052512829625),(1869,623996742240606324399093170361),(1870,76171292838829381394047159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574694,get4 s2574694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbba4a0c3dd09a9 0x10e4078831d1b76 0x11243d1443981b2 0x142bf49c791a6) (w 0x15fa31cc28b0c72 0xce419084b101f2 0x2e6431c8db70b02 0xce450983210646)) (q (w 0x22346ba88c48aff 0x18e607c84aa8b03 0x210a192cba9064a 0x8ba421ccff097a) (w 0xa2c19285db151e 0xbba192c0d90872 0x2492562c3210c72 0x3944575c92915b2))) (q (q (w 0x33d45624b0d8a76 0x394266cc0d90872 0x251472e8b0d097a 0xc9c198884306e2) (w 0x77421c857f19b2 0xc9619280d90286 0x10e6450825d1245 0x27422bfcc3111a1)) (q (w 0x2344274867f088e 0x24a445b88411206 0x8a44ee44e98812 0x1740e242299752) (w 0x1af44e186cf0532 0x2b624a2c09112b2 0xc8c450889d064e 0x25140e2821102de)))) (q (q (q (w 0x45c4e184e90122 0x25644a38adb0226 0x25160ee89270afe 0x211c5d480371409) (w 0x378a5d4c4ab095e 0x26141924cd9840a 0x2514088872c99eb 0x251671182988e5b)) (q (w 0x1af436787a10116 0x2c14598872d0bc6 0x84466c8cf5040e 0xcd406c8205198e) (w 0x211c255472d864a 0x1dfc0888a0519eb 0x9145cc87a50116 0x8141458cc7044a))) (q (q (w 0xcd4582833519b2 0x774192872d097a 0xd846f7432581b2 0x2352396c3391426) (w 0x2f546884a059862 0x341e1458b2306c2 0xc9c6188c7d0ee9 0x7740888a051a0e)) (q (w 0x2fa2683c28b0e5a 0xde1178003006e 0xd8419182d9041e 0xd844214be99646) (w 0x2fa4684c3270662 0xc942ed872d1a0e 0x2fa62ee80d90516 0x39f4683c3611a21))))) (q (q (q (q (w 0x33f2688c3391426 0xd7c683831f06c2 0x4fc09b8d0917aa 0xc940ee8d110222) (w 0x24146834bd581b2 0x2f54684832119fb 0x2fa406c83251a22 0x2bae575892697ab)) (q (w 0x2e3a5eac5e717a9 0xb645cc85a70732 0x2c8a2d3c3391646 0xdc45864b8f99fa) (w 0x2e3c19383311086 0xa2c2d389590e52 0x3640ee8be917aa 0x394c56d4843864a))) (q (q (w 0x179c586c3631862 0x81c1018d2b0222 0x4445864b8f866a 0x44c08b84e897ab) (w 0x774586894715b6 0x89417089dd00aa 0xcd45ea83230642 0x7741928843130a)) (q (w 0x20401480ce80ab 0x211c1fb83ef03fa 0x28544d884d709b2 0x22c3d082b906c6) (w 0x1b643bf815f0106 0x110c101852f0222 0xa2c56d84dd128e 0xd6435f8a1489d3)))) (q (q (q (w 0x89417089dd06c6 0x137427483230642 0x14bc5c7805515b6 0xc944218985066a) (w 0x1124638405583ba 0x17c37842258e4a 0xe94218842f0806 0x44c08b81c5095e)) (q (w 0x3904502809d0222 0x50c25d84b503ba 0x12f44858849117e 0x25644e1870b0bba) (w 0xc9414585db0e5a 0x12745ba42e180aa 0xce432c835f0c7e 0x12f419280d9124e))) (q (q (w 0x12ba274c2e100aa 0x169c49346bf876a 0x36414582e109d2 0xb8602a84bd064a) (w 0x1ff449344e9930a 0x246c03b89229087 0x1db451c8667125a 0x33142f189431612)) (q (w 0xe5424e82c319b6 0x18fc658836306b2 0x2e6432c8b310c2e 0xcd410382050a5e) (w 0xb842748843124e 0x3641928055097a 0x3661be8e1480ab 0x4441b98c311a81)))))) (q (q (q (q (q (w 0xb862ee8c810c66 0xc9605d80071299 0x320431984e986e6 0xdd428c463f8bb6) (w 0x15ac1cf89b7186a 0xa2c17086510c7e 0x39e2170cc810a5e 0x289c704463f8222)) (q (w 0x270c34c8e1f1c1a 0x12ac24189590d7a 0x18fc328c3210586 0x1764170833506ea) (w 0x344a170c3650bba 0x18fe006820f000e 0xbba421c9431449 0xdd473c494d86de))) (q (q (w 0x289608885dd140b 0xc841b78cf505dd 0xdcc4db8324961b 0x28945868331066a) (w 0xa2c2ed8adb09ba 0xd940ee805505c2 0x4446c442e180aa 0xdd4633865102c2)) (q (w 0x17641458a471c8a 0xdf42ee8e41013a 0xc9419a80d8864b 0x8dc5d786fe81b3) (w 0x1aec1c7873d0eba 0x1cdc2db85b3080e 0x2c243bd87471472 0x24ac2ed89370a9a)))) (q (q (q (w 0x19741458a4701b2 0x248448588bf0a5e 0x12f41b2837d0bb2 0x50c17084b50976) (w 0x306a06cc05503ba 0xb8649f84d700de 0x4444d884831d06 0x14ec26e8957027e)) (q (w 0xdd474786af0e4a 0xc964e285e70222 0xc941c7c96f0645 0x19467498c28864b) (w 0x27471281731189 0x19aa35dc1c70386 0x13744db837506e6 0x1aec35787250a76))) (q (q (w 0x44418c86510cd7 0xcd419885e70a5e 0xdd424c4651864a 0x12ac24183731a82) (w 0xc9419883350ca2 0x7740a185e10bce 0x2c8a192c05501b2 0x315424189b105c2)) (q (w 0x4fc2f681111cfe 0x14ec26e8957136e 0xdd474786af0e4a 0x2a42170c1110516) (w 0x30d431587711362 0x2b6a24cc4831852 0x1264328c37512ae 0xb842f1876b027e))))) (q (q (q (q (w 0x30a42dd893e85c3 0xa2c2f6866b0906 0x4440ee81430a5e 0xdc43ba8e3a8933) (w 0x183c30b8c291bfa 0xc6424c85e30ed6 0xc9c1988339066a 0x7740a1811105c2)) (q (w 0xb86192805501b2 0x30e44ab898f11c5 0x1474255846f06ea 0xb8402a80d903ba) (w 0xc96694822e85c3 0xcc424cc3731bf9 0x1a44358466b866a 0x14bc4e289388d23))) (q (q (w 0x1cf419c89388e7b 0x1540a182e10a5e 0x44450242e181b2 0x1cf62f3805503ba) (w 0x1abc39289570a75 0x2b123aec6bb06ea 0x15439e82e106de 0x24fe19a84988e7b)) (q (w 0x15406c866b0e79 0x19c03180ce8e7b 0x8fc0f98e3309b2 0x253418f8b230486) (w 0x14fc26e84431362 0x3a3c35787250a76 0x4dc6e3875d06ea 0x2c341458111027e)))) (q (q (q (w 0x19ac14585ed0516 0x2c8c00282ee8cd7 0x18dc6638245045e 0xce4122cb990cb2) (w 0x50c145866b0c16 0xb8406c805503ba 0xfdc0f9460b8e7a 0x25340af831f09b2)) (q (w 0x44409f81370db2 0x211c43241379362 0x4de09b8321129a 0x194231bcc6b111d) (w 0xa2c56d84dd026e 0x25c5fd413783ba 0x12ac08886d90efe 0x1bec3af86ff08de))) (q (q (w 0x32a42db84070df2 0x2c242a687471472 0x21244858a471242 0x391449b892b117e) (w 0x12f4122866b8bc6 0x14bc09b84b50976 0xa2c32e81dd0286 0x135c2528a22826f)) (q (w 0x5340af803b134e 0x256435381110db2 0xee4db84e91362 0x137401d81dd0ca1) (w 0x7744a38adb0886 0x169419883270516 0xee09b8339066a 0x12d425d84bd0cd5))))))) (q (q (q (q (q (q (w 0x182c09b83390076 0x14bc14582e10e7a 0x15432e81dd0286 0xee02a836501b2) (w 0x112402acbd90f0d 0x200419c894701b3 0x3a7402a41378076 0x1df44a388030892)) (q (w 0x15601d8801102a 0x2b644a3832701b1 0x4dc40980551022 0x203c01d8801102a) (w 0x395c66840558076 0xec5828cd081b3 0xcd41b88c4a826f 0x1e1c01d81370662))) (q (q (w 0x50c02a8e3f1cbe 0x32f458b40558076 0x167c2ce85951646 0xce45cc8659101e) (w 0x1ffc02a84bd1026 0xec608803b0516 0x2c8c16d8c4a80ab 0xb861b98818826f)) (q (w 0x15419c881719b2 0x205c12244e98076 0x154145833909d2 0x13a62ed880e848b) (w 0xdd471f45958076 0xb0c61488028b3b 0xdd45f58d9f17ba 0x1764640880d04ba)))) (q (q (q (w 0xec02a880f0ff6 0xcd41b98c4a8b4b 0x37cc2fb460b8662 0x170417082050576) (w 0x17644068a091952 0x110c407880b0ff6 0x1d1c25e80551702 0x204c2ca85a51612)) (q (w 0x50c2ce803b048a 0xec02a860b00aa 0x916297849480ab 0x152170cd2f0e59) (w 0x34ea01dc03b048a 0x16561b6805586e2 0x7ce00881f31961 0x16763cd836d1ab1))) (q (q (w 0x1e0a2d2c1df1c26 0x58c447460b97b2 0x97453246518fb2 0x34ec15182110cd7) (w 0xdec37fccc71886 0x3372396c36d06e2 0x22c6e0473d8262 0x2e42305c60b03be)) (q (w 0x264c3bb475d9626 0x127c17e48198d62 0x4c45d084ab02b2 0xc8c113873c85fb) (w 0x1f2239ec7c90262 0x1af2423c03b0bb6 0x34ec621825d1502 0xdb41bd82a30572))))) (q (q (q (q (w 0x1cf442382fd06e2 0x1cf62f085db0076 0xec432c5d90f91 0x253617d8b22926f) (w 0x389a4b7cccf06f5 0x24de2ec89370516 0xdec4c7c2b91cb1 0xdda504c36d140b)) (q (w 0xdec41082b91b6a 0x1cf41458a091447 0x33dc6634a25926e 0xdb45828a919646) (w 0x2c3617d8a90958b 0x2b14589ca451646 0x24dc39e828b144a 0x1b3c30587c8926f))) (q (q (w 0x9744ac86bd1386 0x24dc01d87b50f8e 0x28966cf8c428c17 0xb6c161859506e2) (w 0x16564b7828b1646 0xb6c512ca251a75 0x2b161458b230586 0x182c49b873d0b29)) (q (w 0xdec1428ac48b2b 0x24dc39e8595148a 0x247468b80768b2b 0x4140aa4ac5924a) (w 0x90c5d082ef063a 0x24dc3968205198e 0x2c4a121c5950c16 0x90c2ca873d0516)))) (q (q (q (w 0xc8c11380ba8487 0xbbe0988ba10666 0x17644068de71b3d 0x203c3fd803b0f56) (w 0xdc469c42438486 0x90c19b83350662 0x3a043de431d8076 0x1f1c5d287cb1a5a)) (q (w 0x15c0b082c31bca 0xc7471e87a909e2 0x1eac3da87cf0f9a 0xce43e087ad0f6e) (w 0x15e01d8243066e 0xdcc69c424386ea 0x1f1a18ec331066a 0xd543dd825d0bc6))) (q (q (w 0xc840e282c3013a 0x1af408889c30d32 0x58471e86d912b2 0x1ed43d582430f52) (w 0x15c01d831d0076 0xc760b086b680af 0xe3e19b8131071d 0x1f7a2cac2b91bf5)) (q (w 0x2f1a305caf1145e 0xcdc17e46b7866e 0x15e12180570e5b 0x15a121c5dd1001) (w 0xb843e4473d86c6 0xec14587cd108e 0x1adc49347ad80ae 0xdea35bc7ad0bb6)))))) (q (q (q (q (q (w 0xcdc35b828b1a16 0x33323dbc0570f5a 0xb842d382051662 0x15c19b828b1426) (w 0x2f642ee8c7a85c3 0xb847288b41124e 0xcdc02b83630f6e 0x38f2170c6b70f5a)) (q (w 0x396c6fd45a786c6 0x284c4af835f06c2 0x1fba35bc33706c6 0x7642d386b706c6) (w 0x2f32170c05705c2 0x67469c45a78116 0x1ade171835f06c2 0x1ada3d6cba50f95))) (q (q (w 0x1ea427887ad04d6 0x190c02b828b0e7a 0xee170803b0f9e 0xee01d873d1c79) (w 0x1c94628426b871e 0x250c6a087e50f36 0x2f642ee884f0176 0x37f2170c36306c2)) (q (w 0x2c8c16c82e11042 0xec19b826b0516 0xd846fe426b80ae 0xec19b896e85b3) (w 0x25c414a426b84d6 0xe3e3f28dfa85c3 0x305235bc07711f9 0x1cf602b826b06c6)))) (q (q (q (w 0xdec1af83610b29 0x76439e83630fca 0x15c01d833704d6 0x15c122805706ca) (w 0x34ec6d08b228077 0xdec1b882bb1886 0x25a202bc28b06da 0x8bc001802f0342)) (q (w 0x4f425583230906 0x176c02b828b16d6 0xb6c557803b0bb2 0x17642ed80571592) (w 0x73202bc03b0516 0xaec5484245827a 0x33ca135c36d06f6 0x2c322caccf109e2))) (q (q (w 0xa2c1358ac9148a 0x15e2ed80570076 0x32ea135c17d1391 0xec1bd8b8d047e) (w 0x83a02bc28b00ae 0x27c60f473d8572 0x1ede63c8c608f5b 0x1eda3e0ce6915b5)) (q (w 0x15e02b803b0266 0x31d2017c02f13b9 0x912423c03b19f6 0x4e44d7424582fa) (w 0x4e601d8245108e 0x30d424185dd1d31 0x227a122c5d90ed6 0x2bdc4ee45d18ba2))))) (q (q (q (q (w 0x112423c067016e 0x19c423800518be 0xa2c09e81cd03a2 0x314a022c1390076) (w 0x682117c005045e 0x120c5d1493780ce 0x19c0d089dd12df 0x8bc09e81cd03a2)) (q (w 0xec1458139008a 0x14a022c057066a 0x14e06580d107ae 0xec0228ac70f6d) (w 0x73442381d0808b 0x211e5e08139827a 0x25c6022803b0516 0x4f41178a7f03a1))) (q (q (w 0xec1458971148b 0x1160228057066a 0x1eda02bccfb0f6d 0xec022813d152e) (w 0x17362e687a2808b 0x349a061c0270185 0x4ac51649718396 0xf462b383d0945b)) (q (w 0x31ca17bc1eb05ed 0x148c38c4aaf8a52 0x2b261a08d208e33 0x2972580c5251601) (w 0x167c6e24a5d8cf6 0x2c4e33e8d9a961b 0x1722330c39b0cc1 0x7bc6cc45c98ac2)))) (q (q (q (w 0x1d462b087509663 0x1a3a282ca7d0a09 0x7bc4f145278a4e 0x278e33d8b728d1f) (w 0x30c215ec5230579 0x78403a4b6b8a5a 0x2dce2918dae80eb 0x2c024b8c0ef12e1)) (q (w 0x14945894b018cfa 0x2c4e33d8d9c8a4b 0x2cfa294c5291949 0x148c4f14b3f8c62) (w 0xaf60ec82bc8a47 0x10b24f1c67b16e5 0x343435b4b738892 0xb0c05d8d3b187a))) (q (q (w 0x73433a81d08d6f 0x2b1448a46758482 0x19d40224ac5924e 0x2dca022c03b027a) (w 0x19d63c7888d011e 0x1fa25b9c2b9196d 0x2dd66cf8b3d02d2 0x291453f83350265)) (q (w 0x8a2522c13d03a2 0x19c1b28a4518c6 0x8a609e81cd03a2 0x7440338133005d) (w 0x682017c13d039a 0x2e8c241813386ea 0x7340e8806713ba 0xd945968a7f827a)))))))) (q (q (q (q (q (q (q (w 0xec022813d0452 0x1774463403b8516 0xb940cc4045813a 0x66630a84d709a6) (w 0x1ac44c98e2306a5 0x2e3e6bf89988453 0x26141b0835f0ce5 0x155c2f183fa9723)) (q (w 0x155e2738ba487f7 0x274c0e880c106f5 0x1fc25ccc129066e 0x2e640284bc782d2) (w 0x261c4e981d1004e 0x2da094c9850252 0x76c3c249d380ce 0x2bce57987aa9733))) (q (q (w 0x2f5640a81d50fe1 0x2fa640781d50fd5 0x307e1b0835f19fd 0x30c61b0835f1879) (w 0x33fa628c36d0ce5 0x7545cc4c5586da 0x75c5784b9995e6 0x25643f081111386)) (q (w 0x19cc448836d081a 0x26144028b910f32 0xcdc1bd828517b2 0x1c00681f2881b) (w 0xd7c72d820f1cde 0xa1419c8a130c86 0xc24586865683e7 0x732586c33905f6)))) (q (q (q (w 0x23824e9c1d113a6 0x237a5bacd9f16ea 0xb52630c7e702d2 0x38bc40242d58002) (w 0x57260acc150f32 0xe2635c5471992 0x2bf44074c718bbe 0xab41558c5495fb)) (q (w 0x6745914c5586f6 0x1dac1718d050bbe 0x169c3d04c738bb2 0x169e151898f101e) (w 0x169c5f4cbe90f91 0x31e61bc802f06be 0x2f2c1c389050745 0x150c28584fd16be))) (q (q (w 0x31e263dcabb0a8e 0x37f263cc86706c6 0x2acc1bd8361066a 0x2745e64c7998f2) (w 0x32de0ea87e0994b 0x70265dc7f71749 0xab46fe41c182c6 0xdec1b0835f197b)) (q (w 0xe945bf4c7998f2 0xcd419882d896ff 0xd8c17e4c7998f2 0xda17ecc79066e) (w 0x4c419189e1047e 0x331c11f8a90806f 0x2a44102894c9523 0xaac65e494d86f6))))) (q (q (q (q (w 0x31e4106829c98f3 0xa761bd82fd129a 0x1fac2e184f30edd 0x12dc1648c7b107e) (w 0x2b1444d89390c9a 0x24a468b891d0f92 0x24544928841116e 0x1d8c51c8dfd04f2)) (q (w 0xbf44a18b0915d6 0xcd419b8331064e 0x2a0214ec927053a 0x170e01c84f384ba) (w 0x1f24088813d15f9 0xccc3d0832111c6 0x31e415782db1856 0xa8c2e1889b0ed6))) (q (q (w 0x226c35e86b9123a 0xcce14e82fd06f6 0x3a6a2e1cc670fc1 0x20fe61a84830bd6) (w 0x302c1618c2911c5 0x16bc5f5494d9b3e 0x20fc47184e702d2 0x2474494894d10ce)) (q (w 0x250c3b686bd0d32 0x1faa41fcb0913da 0x226c6fe883f06e2 0x1dac1998331066a) (w 0x2c8a14ec29d05fa 0x8fc1bb82fb0bca 0xa741bd8e6b050a 0x119c2a3433385fa)))) (q (q (q (w 0x208455a8376907f 0xbf419985e51446 0x13745d24333853a 0x24e465d892490cf) (w 0xccc19b832715d6 0x11f458b43339252 0x32546b18546929b 0x2a062418b169447)) (q (w 0x5a469682c30f11 0x288c54088e309ce 0x1fac47986bd0d32 0xec6b885e31136) (w 0xa7419985e50072 0x253464242fd85fa 0xbf447c8a231502 0x178c01c8d710076))) (q (q (w 0xbf614e83330bca 0x2a42199c2051b7d 0xcd437b4afd86da 0x76c2d34c0b8662) (w 0x203c4c787c90f42 0xbc1bd836d006e 0x179417e8c0b0072 0xdea14ec927053a)) (q (w 0x68217ecc5515fa 0x33622d3c1cd168e 0xd7c3544afd866a 0x6762f082e3033a) (w 0x1834171c5830961 0x1aa674a8e9b0632 0xec441fcabb107d 0x2e34113824b0b12)))))) (q (q (q (q (q (w 0xdec479898f06f6 0x179c01c803b06be 0x315614e85e10ab2 0x19ae3fd866b1019) (w 0x1ed471281d51799 0x381c14b4bcd8fb2 0x1fb2279c6cf09e6 0x1af263cc7cb03aa)) (q (w 0x179c3358bcd09e6 0x155c40144f38072 0x155e40a88110fa2 0xbec5d085e109e5) (w 0x315473583770422 0xbc1bd82a3050a 0x32ec61e44f3853a 0x119a335c8f306c2))) (q (q (w 0x2e8655d854712da 0x15fe479857f0222 0xcc43358361109d 0x13cc01c803b066a) (w 0x314c07b85868cd7 0x4f40e681390f6e 0x2e642bf41399782 0x2ac22bfc5e7101e)) (q (w 0x35046218161013a 0xa8c159838f1a76 0x278441b84589563 0x31e40e088e4906f) (w 0x2e9448f87ed11a6 0x1ac26e806709b6 0x150c2528083017a 0xc6c09f858900a6)))) (q (q (q (w 0x110c2d588370222 0x1d5c143820b0a8e 0xcd419b83311562 0x4e42ac85e70072) (w 0x15660b08bea8637 0xc6c45087f10872 0x23cc09c857f101e 0xec2798337053a)) (q (w 0xa742f0866b0072 0x36ec1848bce8273 0xdec142837705b6 0x1462f8ba28637) (w 0x2b1c4ee44f380ce 0x7340e8806709e6 0x8a46a344f3827a 0x203c5cc889b1872))) (q (q (w 0x120c3544229984e 0x7540e0457f8bc2 0x22643da888d111e 0x10bc46841c18fb2) (w 0x7222c4c6b50e12 0xe940e085891a8a 0x3c22c847d094e 0x4fc0298083017a)) (q (w 0x151c22188370222 0x2ac43ab82870416 0xcd419b8331101e 0x8a401c803b11e6) (w 0xcdc27985e70afe 0x17840ce80390636 0xa742f4829d0272 0x67663d86728273))))) (q (q (q (q (w 0x1bfa0e0c3630271 0x67218dc37b06da 0x2bf401d831b0662 0xdc40e08039053a) (w 0x67614e85e10272 0x7340be83e113b9 0x355a1f0c13d19f6 0x1f243d088e303b6)) (q (w 0x23ca279c89b1c46 0x61c26b857f89fa 0x309c40784f30906 0x4fc6b885e70b72) (w 0x2c94177832305ca 0xdc41518207044e 0xf842f0837b171a 0x2c1c1d1413f8072))) (q (q (w 0xec605813e844f 0x263a09fc29d0072 0xcc46fe42e586da 0x4fc5b983711412) (w 0x17a409c81c1033a 0x1ada09cc927053a 0x2d2a09fcb2306be 0x15343a7897b130e)) (q (w 0x34ec61e8d0d1aba 0x4fc0cec331041e 0xec5c88b091472 0x17644c2836118e2) (w 0x11bc4a0413f8272 0x1ddc3a785b702be 0x1af434c854d04ba 0x155c4338b090e8e)))) (q (q (q (w 0x18643fd880b101a 0xa762ee8e8e8383 0x70414e81111751 0x70601c89591386) (w 0x5840ea80450389 0xdc462840459122 0x1efc02287e1053b 0x20144ac840d1386)) (q (w 0x11609c89850076 0xbbe4088cbb1029 0x1fb444e8e1b123d 0xc8c5cc81c08647) (w 0x219c2a241c18072 0xe419181c108c6 0xbbc35e86990e5a 0x11409c85d9148a))) (q (q (w 0x70609f8039148a 0x71404e85dd11ad 0x1fc43e7816117aa 0x270c17781c11142) (w 0x114396813912b2 0x70609f8039148a 0xdc44c2819d0635 0x291402285d90272)) (q (w 0x4e40e0813f0072 0x4fe4c28c1e808b 0xbf20cec5d90eb9 0x29140ce83711c6e) (w 0x1144358985027e 0x11609c85db0272 0xb0c0b48c2911b1 0x23c412e8d9f17d6))))))) (q (q (q (q (q (q (w 0xec3b588910fc2 0x2f745f5413f8072 0x1fec406880304ba 0x1e3c0458c0e833b) (w 0x2cd20e0c88f0fb2 0xbbe24181991596 0x7441178245126d 0x4f4680802f039a)) (q (w 0x351c0df8776848b 0x1a647058b030382 0x2e644ac86bd1386 0xa243ab419d833a) (w 0xafc231837b0b52 0x4fc511872d033a 0x261412282ef0072 0x4e463985d90ed6))) (q (q (w 0x57c5f5413f808a 0x67612e813d039a 0x1a6451382c319d5 0x283c05d42458d7a) (w 0x91471c84831852 0x310c69d819d19a2 0x261409f837106da 0x1764639876b0072)) (q (w 0x2062022c139008a 0x176c022413f82e6 0xcd419940458272 0x4e42ef8044848b) (w 0x2a4209cc365008b 0x4e4022836f06f2 0xdbc49f837a85df 0xc72177c04505de)))) (q (q (q (w 0x312c1c7809d03aa 0x310c17ecd391a82 0x66627d81988637 0x289a18ecb6f1645) (w 0x120c0cc43338586 0xc6430484aa8333 0x1f8412e85588633 0xf8644888f1100a)) (q (w 0x120c27d8e8d0331 0x309c714880e881b 0x10362f1889b081a 0x270c0ea82b90381) (w 0x1ed43ec87fb1886 0xb0c0cc8b7512b2 0xdd418e803707c2 0xec017837b1042))) (q (q (w 0x1141b781390072 0x8bc53f41c18ed6 0x18541c589a2845f 0x289218cc56b0632) (w 0xc6430783730586 0x17b40e0833511e6 0x4e401c803b0ed6 0x706022836f05de)) (q (w 0xae46a08ca5026d 0xdd447982a3081a 0xbc1bd88210076 0xdbc17781c10bc6) (w 0xc6609c8039008a 0x2bcc3e881e10f0d 0x7541c743e19732 0xf8415c81371a72))))) (q (q (q (q (w 0x20841ba80370632 0x1141b7802f06f6 0xdcc18d403785de 0xcdc19a822f06ea) (w 0xdbc0e085e3006e 0x4e4022803905de 0x4de0b48528806f 0x9140e0c36f0931)) (q (w 0xdcc65c8dfc845f 0x1dac1178633048b 0x4e402280370bca 0xdbc1b98672806f) (w 0xec01b8045130a 0x17746a0422f8072 0x1e2c71c83e305df 0x357461e854d0b6e))) (q (q (w 0xc662ec8d3b04ba 0xdd41a981991a89 0x1a643a38c4b0632 0x97435e8b09033a) (w 0xdbc1b98d3b1886 0x17643b5822f130a 0xdc09c80450072 0x23ca01bc0370bbe)) (q (w 0x12c201dc0390076 0x134c2c1806f0aaa 0x120c27d819909ae 0x31740ce8d3a8273) (w 0x211c0e687b706e6 0x178401c836f027a 0x66601b8afd008a 0xbf2117c3731885)))) (q (q (q (w 0x8bc1ba872d06e6 0xdbc57e85e70332 0x11401b83650072 0x121c2c38c528333) (w 0x8a2117c13d14fe 0xe4117872d0272 0xdc2f385e106ca 0x8a602281990076)) (q (w 0x2740ea813f1a8d 0xe3c69c8c4b1c72 0x2dcc1b98d3b1a82 0xdd439681390452) (w 0x6642f3822f1136 0xec1b783650072 0x17a402280370bc2 0xde01b85db006e))) (q (q (w 0xe8a01dc1870a09 0x1d4a022c3af134e 0x231209cc18b02fe 0x184209fc88d1bba) (w 0x12c066418788fa 0x62c0c78760819b 0x8a66bf87608333 0x8be40685291001)) (q (w 0x352c401852d1189 0x202429688ca85fb 0x203c29688d08633 0xcde0c88b0e8637) (w 0x1036391852d1055 0x13ce471852b101d 0x2a720c3c631030d 0x11f4255452b8c5a)))))) (q (q (q (q (q (w 0x134e1f984d28a5b 0x119a2aac543051d 0x4c20645578cc2 0x134c572440d801e) (w 0x1036004840c89a7 0x18122acc54d0e69 0x177417e45879436 0x112c59f819e85fb)) (q (w 0x5044f0444b88a6 0xc6a2c4c0090026 0x155427b840d08ae 0xc6669b8319051e) (w 0x114c55389051341 0x34dc2aa8319051e 0xa3c27982fd051f 0xbf668f8a9c851f))) (q (q (w 0x126c2508b431539 0x2e0a18cc44f033e 0xfc147431b8276 0xa3e09a8b2c807f) (w 0x296a206c13503fd 0x12141fe44f3824e 0x4b60c8812c8aab 0x16ae4988aa71479)) (q (w 0x21ba1dbc3b71769 0xdea2dcc8810eee 0x2532304cab30692 0x63c39f46319652) (w 0x2ffc2a146338316 0x1aa61e784a68cd7 0x1ad61bd8a190ead 0x1ade48288b90745)))) (q (q (q (w 0xe341c580131841 0x1cd66b18a8c8dff 0x1d7609d80b103a5 0x55c0ad83030219) (w 0x34cc4f28a728607 0x20666b5890c8f6f 0x24a2423c03f1285 0x14a447448678cf2)) (q (w 0x23a2435c92311ae 0x20d4294493f978e 0xc401684ae9283 0x250e33c89268063) (w 0x1e5a4a6c98717fd 0xfc6ee877f011a 0x200441d880c931f 0x263c09f49a79006))) (q (q (w 0x5cc263413f807e 0x2343d3498f807e 0x1e0429449dd885a 0x1e6c0b983e3011a) (w 0x237446588091202 0xfc221845708c6 0x1e0628584dd0a8e 0xeea504c835131d)) (q (w 0x4f44b484af0062 0x39040f38ada8777 0xfc46387950f76 0x11240f38b408f2b) (w 0xfc478879f0f8e 0x20ec7318d4892d3 0x1e5601f879512d2 0x39843df8d551009))))) (q (q (q (q (w 0x16962d2867292d3 0xfc1f18bdd1ae5 0xfc0b48d729433 0x203a512c3e31437) (w 0x306a513c8e31b62 0xfc01b4a3d8276 0x176c5f2851e948b 0x34b2548cc931576)) (q (w 0x3082558c03f1bbe 0x2c24237874712c6 0x151c231879692c7 0x2bf612e8a2495e7) (w 0x33ac33c819d12e9 0x24446b5890d06f6 0x32042f9820d1202 0xa3c5488547129a))) (q (q (w 0xfc1a585df0072 0x11bc5ed419d8bb2 0x1ddc374871d10da 0x378446785df1402) (w 0x2a4601f88c50fba 0x351a50cc25d1431 0x351404e8777132a 0x19e45844777807e)) (q (w 0x9744f68a1b0fde 0xfc5ee83e30a52 0x248433c8ab0960f 0x3212583cbdd160e) (w 0x324c5488b070c62 0x6742ef8a0109ba 0x1ddc0eb8af2960f 0x2c1c40188e10fbe)))) (q (q (q (w 0x324c54885df1402 0x28023bbc4dd033a 0x248c47485df1432 0x67426e8a910eee) (w 0x1e023bbc5d91926 0x6763bb819d0bb2 0x1dde1cb83990a2d 0x36cc2db8b570989)) (q (w 0x1c5c37083e304ba 0x2da370c03f0e8a 0x89429e47458062 0x89601f8449011e) (w 0xfc1a5896315c1 0x7440be87448f03 0x2aca4b1c12b039a 0x4043ca8ceb0546))) (q (q (w 0xd2c01c8caf006e 0x8923cac03f0ed6 0x541f1867b03ce 0x34e471c8d3b0ce6) (w 0x2f0c6a08007001a 0xa3c4b1879506da 0x176c2ef803906e2 0x9423cac03f0bb2)) (q (w 0xafc2fb81b10d0a 0xe7c20c841f0f2a 0x2c5c565846f0a2e 0x176c2ec85d50ed6) (w 0x1ddc28d84dd06e2 0x36e43d341b1833a 0x1e5601f88d719e2 0x2acc06a824d109d))))))))) (q (q (q (q (q (q (q (q (w 0x1c243ca82bf17b2 0x131420c841f0e36 0x2b2c23783e30a2e 0xe43b58b171246) (w 0x177c1b885db0bb2 0x6c447c88d711d2 0x6743bb851b09ba 0x86c36541b1807e)) (q (w 0x2d2c4c746cb807e 0x263a4b1cb0913da 0x269a4c8c1731322 0x13742ed8b1708de) (w 0x28660d8819d0eee 0xfc463894111e1 0x28642ed89629283 0xfc0ce877709ba))) (q (q (w 0x2804046896492c7 0xa8c15f82b10f32 0x19ca50cc805118e 0x167c548c3711566) (w 0x106420e8a190bee 0x1c7c56586cf0a2e 0x20142ed8b330ed6 0x19ec4fb88f11aa2)) (q (w 0x67428d84dd12c6 0xa724b1c5d90362 0x3c425649f79786 0x97436544ad800a) (w 0xdc5008877013a 0x200c2ed88df0bbe 0x280601f88e1118a 0xafc2fb895f04a1)))) (q (q (q (w 0x94620f841d0832 0x1e5c22481df1681 0x1dac565851704a2 0x236426e8a010bb6) (w 0x176401f88c51006 0x6744b188d90cf6 0x20d443549638362 0x20d601f8caf09ba)) (q (w 0x20d2256c4ad12e9 0x6c440a81730bb2 0x20d60ce896311d2 0x145c1288cf113b9) (w 0x1c6c3b587091596 0x248c43585db07c6 0x23a446b88f909ba 0x3941a849dd807e))) (q (q (w 0x263c29c848d15c6 0x264c4f687251666 0xea41d386b10d5e 0x33c43d389f5169a) (w 0x5cc46b890f109a 0x12b432c40e5807e 0x126c2508611169e 0x1e9c0ef80e4895b)) (q (w 0x246c256851704a2 0x5cc41a89dd0bc2 0x258c47c88e9102a 0x13740ce87770362) (w 0x117c35b40e58696 0x6c65078226833b 0x2472113c1691561 0xf3c253846f1076))))) (q (q (q (q (w 0x2aec2a3819d08ce 0x263c4d3419d9286 0x1fac285819c8a73 0x250c26e88d1044e) (w 0x444377419d81ca 0x2ecc255834d0f92 0x249c441846f0f02 0xf8c41d852911e6)) (q (w 0xa3c4a18b0913da 0x250c01b891d007e 0x278c40646ef807e 0x23443778a2711e2) (w 0x1af4584869913da 0x13740ce803f1286 0x67607288e301ca 0x320a377c45f0a8d))) (q (q (w 0x324c2f08b170936 0x12dc3ba4781833a 0x2b8c3e48623065e 0x131440781750256) (w 0x224237898f098e 0x25b41e787a1094e 0x220c35b8459077a 0x23444208903122a)) (q (w 0x2c244f68443120a 0x22601f89590e16 0x2221dec48705d1 0x142c28785470bc2) (w 0xdc0ce84dd0f02 0x249c01f80e51286 0x257429b408981ca 0x23cc39f89391afe)))) (q (q (q (w 0x734016812b007e 0x57c4ac8729039e 0x27b458b846f098e 0x203c01f89431612) (w 0x2c5c2378487131e 0x27b43bb851b09ba 0x67404485e11612 0x22601f80e51286)) (q (w 0x22604480e511c5 0x143c6b58cad0ca9 0x208c2a3419d8a16 0x388c51244b7953a) (w 0x1e061a5891d0fd6 0x151a3e9c0f10fa5 0x208e0e4811112da 0x195241acd6b1539))) (q (q (w 0x258e2508acb0af2 0xec467c86070455 0x6c40ce822b8b2e 0x17a44b1851f0746) (w 0x12b464249dd9ad6 0x211c5cf49f59926 0x277425b8a018c2e 0x39426e8abb0a8e)) (q (w 0x183a4eec0891ad6 0x2d3c32a81010af2 0x1db437080549433 0x286430b80558cce) (w 0x17a42f0803911a2 0xa3c1a584dd0ffa 0x1b8601f851b06da 0x1ddc3708a011069)))))) (q (q (q (q (q (w 0x22407284dd13ba 0x2244b18c848dc3 0x6c4115854692c7 0x142c2878bff033a) (w 0x35ac2f48963033b 0x264c4f1422b8112 0x28642be8bb68a1f 0x18bc02a457d8caa)) (q (w 0x1374468857d0c2e 0x17a401c851b0ffa 0x183202ac03f0696 0x183a2bdc6550af6) (w 0x1c7c2a586990666 0x5cc1f185290e92 0x8ac2f080548667 0xef202ac08901ca))) (q (q (w 0x1964306860f067a 0xdc460c422b969e 0x12da2bec4870282 0xd2c4fa44b79ad6) (w 0x258e04480550e93 0xce41a2857d094d 0x151c67c83cf12da 0x2246b5896317fe)) (q (w 0x28244d3457d8dc2 0x26444074963807e 0x181c4b185bf04a6 0x181e41a8b1708de) (w 0x258e1a18a9f192d 0xe8c20e84130c0d 0x1542be8777095a 0x3941a584dd0dc2)))) (q (q (q (w 0x67202ac0891ad6 0x1e020cec5e91ad6 0x17a401c819d0bc2 0x23cc468808909ba) (w 0xfc07280550cf6 0x33e41a186f6833b 0x18bc3a48bff0a8e 0x19ec479819d096e)) (q (w 0x2240728d6b00aa 0x24a202ac0e511c6 0x24ba02ac05501ca 0xfc5a0408990ce) (w 0x6765de880c81cb 0x346a20ec2ad192d 0x36f440244ad8682 0x4f461044b791b2))) (q (q (w 0x29c22bec28f0956 0x18be2a38607879e 0x4f40d08df5095d 0x31a456d43bb8776) (w 0x1faa370c03f11b2 0x2c244f6852902d2 0x2ccc40246f7807e 0x18523a4c8f11aa2)) (q (w 0x1e062558c2101e2 0x67601f898f0339 0x20045dc80df15e1 0x219e01f88c90fba) (w 0x14a42128d471019 0x37b41e2848d10ce 0x14e4264853d0a76 0x27b44e187290e92))))) (q (q (q (q (w 0xfc5ee8b0912b2 0xfc4da81c28a73 0x219e0828bc88e93 0x1faa42fc39710bd) (w 0xfc4ac871d10da 0x231c1998804925f 0x256a4c8c8f111b2 0xd2c4738e0d0cfa)) (q (w 0x17e429c495b807e 0x376a29cc99112b6 0x19f44fc88d50666 0xf8c12e8d728667) (w 0x232c3f2890102d2 0x239a4adc03f11ba 0xeec4c8867d0666 0x26941b782e9006e))) (q (q (w 0x1834243860f0cba 0xe44ad85db0ed6 0x137402a834b0bbe 0x261c42f4333807e) (w 0x142435b43338666 0x1bdc46343bb8a1a 0x15f235bca1111e2 0x2d022bec4a70b06)) (q (w 0x284435b895d16c2 0x2d8437046b7807e 0x4ac55c86b711b2 0x183c2c181f9095e) (w 0x106420f836f05d2 0x2eac2be849b0a32 0x284401b834b09ba 0x183a20fc03f051e)))) (q (q (q (w 0xa3c20f876b1b5a 0xfc50880370696 0x184409282e8883f 0x1244bf457d8956) (w 0xba4086860f1c1e 0x38fc2be84870936 0x13744c88539182a 0x14e601f80370696)) (q (w 0x17a458b83bd18c9 0xdc20f85390072 0xdbc1a583bb1422 0xef601f80550666) (w 0x238c20fc25d0ea9 0x152c01c88d1123a 0xba4237860f18ca 0x169c1e7813d094e))) (q (q (w 0xdbc1a5828f0a8e 0x6c43b54539807e 0xe641cb860d0363 0x152c20f80388afb) (w 0x26cc01f860f18ca 0x2f740ce871f0d32 0x24742be846f11c6 0xef442f853911a2)) (q (w 0x67602a84dd0666 0x6760ce837500a9 0xcce463867d11a9 0xef6339867d19fd) (w 0x520d8c1b10f01 0x19f4478441f83ae 0xd2c01c825d148e 0x19f446c4539807e))))))) (q (q (q (q (q (q (w 0x1dc40ce457d91ce 0x21b41978bee833b 0x1fac44187c90436 0x238c01f8927122a) (w 0xf3c08884a708de 0x18bc01c85470b4e 0x137414785e10bca 0x1540ce85d90776)) (q (w 0x220a317c03f0696 0x1cdc2bb86b78436 0xe942a581c90d66 0x12ac25387810222) (w 0x208a370c03f0696 0x11bc4c7871f0d72 0x203c5ee89150dc2 0x17843778c2711c6))) (q (q (w 0xe426e83bb0c5e 0x1540ce85d90bca 0x2844497462f807e 0x178458b846f11c6) (w 0x13742ec862f10be 0x18be02a8375033a 0xf632486470079 0x15d410e821500e9)) (q (w 0x1fac3e487a1007a 0x1cdc49389031082 0xf7c1f286ab0d4a 0x2e1c1c086b10d66) (w 0x2f7461383e10392 0x4f409883a5101e 0x234425584a70222 0x1cb41f0403d807e)))) (q (q (q (w 0x263c38f86b912c2 0x11bc53f880f184e 0x14441dd86ef007a 0x176450888e3122a) (w 0x18bc01b8ac70bc2 0x13740ce85e50072 0xf601f80550696 0x8aa03acbdd06a1)) (q (w 0xf43158acf1c1e 0x254a01ec0550696 0x169c0e6848705c6 0x166469840558256) (w 0xf20cec76b0263 0x2c7c2fb403d954e 0x250c04442158b52 0x8ae643851a8113))) (q (q (w 0xb8e3ce821b0f19 0x20ea1ddc7f51931 0x223444c85d11482 0x146e4b388ac87cb) (w 0x2dea2bac46f14a1 0xfc25584af08de 0x17466b5894c8b33 0x2cd4317c46f1075)) (q (w 0x19e42ed876b1596 0x223444c88a1113e 0x8ac1b1803d09ba 0x1aae22b85468c93) (w 0x19ec12889830ce9 0xf8c35588910a2e 0x223444c88a10072 0x235a128c03f112a))))) (q (q (q (q (w 0x94228bc8c70cf6 0x176c3b58acb06c6 0x8ac01e85df0c92 0x9441b1888e84a3) (w 0x3732128c22b007a 0x220c40787c90232 0x9b40fa4649807e 0x9441b1889a8ceb)) (q (w 0x226a128c03d0456 0x944370c03d0bb2 0x2452115c22b06c6 0x388447942518d6e) (w 0x1bde2ef889a8d6f 0xe40478b450859 0x1bbc37b803f0f1e 0xf8c262871b0e12))) (q (q (w 0x13740d8889908de 0x2694284850d111e 0x8ac370803f112a 0x2af20d8c03d111a) (w 0x131644687fb1c4a 0xf940f180550f69 0x223c2f48039098a 0x224444f867d1132)) (q (w 0x2c5a02ac03f0fb2 0x226426e80550c5e 0x227c33e888d111e 0x6c442f803d1122) (w 0x226a02ac22b06ea 0x15401e822b06fa 0xfc3bd40558dc2 0xf9601f8adc8363)))) (q (q (q (w 0x156115836500a9 0x2712262cca31019 0x261c4d2462f848e 0xdc33e88911136) (w 0xf401f889f112a 0x8ac1b280550456 0x2a9c1158055102e 0x2c5c5f28ca6806f)) (q (w 0x31f446a403d806e 0xd4452c8bd280ab 0x70e01f81c28457 0x14fa0e3c03f038d) (w 0xfc29d453f807e 0x71601f81c48a77 0x13220e4c03f0391 0xfc26344c9807e))) (q (q (w 0x14f601f853c898f 0x132a29bc03f0a6d 0xfc21644cb807e 0x10be01f842e885b) (w 0x10c2215c03f0855 0xfc3bf4431807e 0x1c6e01f8ae68dc3 0x2b62396c03f15b5)) (q (w 0xfc5784755807e 0x1a4e01f86928ef7 0x1af23bac03f0ee9 0xfc58446bd807e) (w 0x205e01f89588eff 0x2c5233bc03f0ced 0xfc36c4823807e 0x17f601f85fc8db3)))))) (q (q (q (q (q (w 0x251a01cc03f0071 0xfc5b4485f807e 0x21b601f886c925f 0x1d3a4a1c03f1295) (w 0xfc4d4474f807e 0x252e01f8988928f 0x351a3b7c03f0edd 0xfc5d24959807e)) (q (w 0x25fe01f8b3c92b7 0x35924c1c03f1a59 0xfc6ad4989807e 0x26a601f8b809323) (w 0x16ba4d9c03f1a99 0xfc6cf45af807e 0x277601f8b62936b 0x363a371c03f0dc5))) (q (q (w 0xfc53249e3807e 0x26f601f89bc93eb 0x2faa500c03f1bd9 0xfc5a44a09807e) (w 0x289e01f8e469433 0x2f9a528c03f1cb9 0xfc57c4a59807e 0xb8601f82e094cb)) (q (w 0x1602538c03f15d5 0xfc3434581807e 0x29fe01f8e288d0f 0x2c0a305c03f0c15) (w 0xfc61d4a9d807e 0x2af601f8dca9563 0x210a563c03f18e1 0xfc73c4843807e)))) (q (q (q (w 0x1aee01f86ba95b3 0x1f0256dc03f1615 0xfc6ee47c1807e 0xfe01f8dcc95bb) (w 0x24b2571cdeb102d 0x2b9e33d892506fa 0x39c2575ca8d0079 0x2bce5e18af186e2)) (q (w 0x151a23fc33d08fd 0x2c0e2e68af988c6 0x2044583c1110399 0xd4c191831502be) (w 0x1b1c36489931316 0x227410d825d0532 0xc9c19c8361110a 0x2bcc5e1837b187a))) (q (q (w 0x245c2ec891f1566 0x177c4348b030bb6 0x29ec32b432392f6 0xad42a28c3d067a) (w 0x2f0c19185f30be2 0xb6e16d8e6e8647 0x17c66b58aa71319 0xe641ca8a870c61)) (q (w 0x17da2f8c3230be2 0x91e10182470baa 0xe641c88d6b0d55 0x18c65538a8c8be7) (w 0x17cc2ee80371ad6 0x18c2191c3230be2 0x17e41be8d6b12fa 0x2cac57245f18646))))) (q (q (q (q (w 0x26342a0839d0bde 0x26c42ec85dd1ad6 0x27b426345ef8be2 0x315c2a045f18d62) (w 0x70c5178d528be7 0x1aae6e78dd68c63 0x26361a1833d1bf9 0x257a53dc08d038d)) (q (w 0x1c540ad8b8d0182 0x10ba060c3450256 0x1ec0db4a8796fe 0x2bce27d8b5e80f7) (w 0x2c0e25a84bb0df5 0x74409d81350e5d 0x12345dc4b099846 0x2c3e04e842e9617))) (q (q (w 0x2c5622284e10a79 0x1a3258fc1610389 0x38c3784b238226 0x36c37840e3891e) (w 0x27c39740db892e 0x4ac3e5448f8146 0x35fc3d181e7092f 0x49c091872e964b)) (q (w 0x1e8c2478b088247 0x2c9409187cb03ce 0x78c24b4123826a 0x39c2091c1230fda) (w 0xcec61e44978572 0x125c1bd8b258682 0x1f2c3d187ed06e2 0x20440ee81df03b2)))) (q (q (q (w 0x2c1461e41238246 0xdc45928107092f 0x5540248e709653 0xdc45928b291657) (w 0x77c0ec87a30fda 0x2ca609181cd1022 0xdc40d68b251655 0x2cf66fb8c3c9657)) (q (w 0x7643d18b2b0fd9 0x2cae594812303be 0x9c0ad83711649 0x744033817b0e5e) (w 0x14942e486689683 0x1db41ef83e30922 0xf9449785230e52 0x32bc4958817108e))) (q (q (w 0xacc1b9895f125a 0x139429788bb04f2 0x149459281588a4b 0x3a40c6889d11ca) (w 0x2a424788d30316 0x2d043f681e50f46 0x57c595881103a2 0x742292c1231652)) (q (w 0x1fb40e6817b091e 0x79c0f188110f46 0x48c29287cb03ba 0x14960af81c88247) (w 0x7242e4c6b90d79 0x150c4a689249653 0x48c47a88bd1212 0x48c2a388f49657)))))))) (q (q (q (q (q (q (q (w 0x1e8c57c89249683 0x1f2c59587ed03c2 0xa5a595c12311ea 0x25fc50486cf1662) (w 0x241c2e68b498d7a 0x49c6354b4b9176 0xa3418a4b5782b2 0x2d2c35e8a090dbe)) (q (w 0x2d2e08885df10d2 0x2d2c0e880c302ad 0xd8433c889d02d2 0xc9c1a28b251256) (w 0x4a4564888516ae 0x239449681d71022 0x13dc28484a30fda 0x114c3d1854317fe))) (q (q (w 0x261c5a0846308ae 0x48c47a88bd1212 0x6bc0ab41239656 0x63c5fc41298a86) (w 0x48e09189249657 0x1a825a0c5e311a5 0x179401c46a18142 0x2d5e10c868e9697)) (q (w 0x24aa5b1c25d1045 0xff2573c67d15ce 0x3525b4c19501e6 0x24825b7c285050e) (w 0x1c742944b758a9a 0x86c167875896f7 0x2dfe13e83528eb3 0x150a2bcc5790ed5)))) (q (q (q (w 0x4340ab4b818a22 0x2e1e4c38b9c9707 0x10b25c8c5d91169 0x126c5d94b998886) (w 0x2e7e04581c4973b 0x35bc44b89bd10dd 0x182c318888e974b 0x89e27382268c17)) (q (w 0x1dfa318c4e713b9 0x58c4a349dd94c6 0xfd61fa84da928f 0x19aa531caa10ced) (w 0x138c29d4aa1930e 0x2e0e1cc8b829753 0x294a5daca670ced 0xbb2529c6cf0dbe))) (q (q (w 0x13942644bb781f2 0x2f0619482d6977b 0x298a5e3c70b102d 0x320470b4a6387c6) (w 0x27bc4094bc985be 0x2f361f184ca93df 0x150a5e7c3750111 0x16c3784bd5951a)) (q (w 0x21b459980df091a 0x71400e871d1402 0x58436c88171386 0x21b6072872d078a) (w 0x392599c1690991 0x2ef25edc67b09e2 0x11745464bbd82d2 0x2d165a288f297cf))))) (q (q (q (q (w 0x29e653c851d1559 0x1aaa5dacbb50b6d 0x5cc44d4beb86be 0x19c42ea4bef91c6) (w 0x2c8435e45d58512 0x2fe616788229643 0x302e3c1832f0f49 0x7ce19c81f306f5)) (q (w 0x19e449283231255 0x35403080809833 0x2e642a2408181a6 0x10445ef4b998e12) (w 0x65445783fc8823 0xaec61e48af8016 0x46456e4bdf856a 0xb8604582e09877))) (q (q (w 0x12ba2cdc59b07b5 0x2742184c538056 0x23bc0ee87c498ab 0x12742454c579016) (w 0x201262fc65918bb 0x27cc62a4c6b9956 0x257447949f3807e 0xc03e805298e3)) (q (w 0x1f563ea885c80fb 0x2c7a1f5c48d07d5 0x17244b0485d8b92 0x31ce159837a92c3) (w 0xc7c4c982c300e9 0x19f444840758d62 0x145a29cca470a72 0x2052199c33306fa)))) (q (q (q (w 0x35ac6c54c7b8cf6 0x320e157837a98fb 0xdea643cdbb1881 0x330c5224ca38556) (w 0x291419c8ca2994b 0x19641848d409947 0x328c52283390446 0xce45098c868447)) (q (w 0x291465880f11146 0x291419c822306f6 0xc92111c5eb194a 0xcc52283390bce) (w 0xacc16d8e6a8067 0xce4321837b0572 0x2e3216dca451962 0xcc16d832592c6))) (q (q (w 0x39ba019ca450672 0x8fc5c642db850a 0xcc652423f86f6 0x2dcc17d82da8067) (w 0xb6e19c864306f6 0x291411183390649 0x2d3e1848b4e990f 0xdec5b982851a82)) (q (w 0xce41118033190e 0x179c18e4033948a 0x234419c8c8306f6 0x2245b981c08447) (w 0xc7416d8222863b 0x22e44d142238066 0x258c4688a110112 0x22216dc033040e)))))) (q (q (q (q (q (w 0xce16d80330382 0x321e1b9836f1a81 0xce446885eb1719 0xce11182db0066) (w 0x33fc111c679109d 0x306660c892c85b7 0x1e92651ccaf1489 0xef2652c7990cfa)) (q (w 0x2614653c37306de 0x5841704cad86fa 0x32c62ee803285c3 0x32c40198985190d) (w 0x32ee33c88d4990f 0xad46a04cbd948a 0xce44c2837b161a 0xcc64388d7197a))) (q (q (w 0xd9404440339962 0x7cc0198b0d948a 0x7cc0194c878066 0xd7c1118c1e83e7) (w 0x88c1b782ee8447 0xcc522898506c2 0x2b92019c1f3190e 0x1eb43b341f388de)) (q (w 0x4e60c78138983f 0x2cfa306c62b0c19 0x19ec5584b3f873a 0x173e28185ce9563) (w 0x134a5d4c67b1751 0x139c51244d39406 0x28960058b689407 0x88a03ec20300f9)))) (q (q (q (w 0x2a9c58b4b6986ca 0x1aee0dc86ba962f 0x112295c3990a55 0xe645f24045870e) (w 0x91e127824697cb 0x2b6a127c3d71705 0x2a9c01e4adb8cf6 0x38e1c180e2807b)) (q (w 0xbf2182cd6b0609 0x2a9c57542fd9ad6 0x2e0e4c6808895d7 0x2f92295c3a10a55) (w 0x190c5384be5872a 0xd0419d800694e3 0x32c60b487e0990f 0x328c5228cad1421))) (q (q (w 0x32b65f385471947 0x22433c88c31222 0x24466518a4509f6 0x32b265ec5a10bed) (w 0x224488890d1182 0x150c6518a4509f6 0x6e461c49119946 0x239c33c88e8995b)) (q (w 0x1e9c33c87a49987 0x331e56387a0998b 0xe466385df0639 0x331e019809d011a) (w 0x73c56180630341 0xb6c5b48c4b06ea 0xafc0688ab3050e 0x328c18e8b7308c6))))) (q (q (q (q (w 0xdbc7244b739222 0xcc563808f198a 0x26140418cc716e6 0x33140478ac69993) (w 0x2dcc0198cc906e6 0xe2664c083198e 0x224047836f048a 0x331c5b98cc90f42)) (q (w 0x312a122c0830066 0x29125b9ce49011a 0xa246c94245848a 0x325410a4cc7850e) (w 0xad4144837306e2 0x10842ed803c9993 0x227c33c88a0807b 0x117401e8032999b))) (q (q (w 0xf64888ca31992 0x5a449f86790fdd 0xf42a1493f9986 0x1a5c0e4403d9946) (w 0x36ec19081110422 0x2acc1518331048a 0x24fc16d82fb158e 0xf44c28223199a)) (q (w 0x27ba111c911148a 0xb6c1988223005e 0x88e01e8985148a 0x286c37384dd1731) (w 0x34ec1f1825d06a6 0xd9462185d902d2 0x88c1b78e39071e 0x261412289111946)))) (q (q (q (w 0xce019803d158e 0xdb4522837505b5 0xce01e89850066 0x2f3c522403d961a) (w 0xcd401742238066 0x75c03a8c0e805f 0x1fac3d0802f101e 0xc7444d823f0446)) (q (w 0xf465c8245066a 0x2914019891111c6 0x2914044836f0932 0x18fc18f402f8066) (w 0xce43218a551cde 0xdec1428b4f005e 0xbc4b1802f0672 0xce1848658805f))) (q (q (w 0xf642f85950e59 0x15ea03ac7d30c21 0x32dc3df42238c5a 0x46443b423f9c7e) (w 0xcbc3ba42458f7a 0x23140b9888c863b 0x5cc5e6431f9002 0x1efc61d88908643)) (q (w 0xcc640288d910f2 0xcd64ac86510389 0xce624382e70c29 0x3922bdc5c90389) (w 0x3304474459598d6 0x18fe63d88048b93 0x19460ef844901c9 0x1a5e0ee81190dc1))))))) (q (q (q (q (w 0x361a436c4e510d9 0xa24597417582ea 0x16562ca88049223 0x234249fc4e311ad) (w 0x26164078959813a 0x2312522c12501f5 0xdb460a493f927e 0xee1fb803a961b)) (q (w 0x39a597cd191259 0x7e430a404f809e 0x12ac26b8c1b01de 0x253c241803507f2) (w 0xfe631683a281cf 0x14ec29f84471aed 0x2e662ef880e969f 0x2f366698c031895))) (q (q (w 0x20245e7c97b15d5 0x1d4a607c80f09d2 0x3c00987ff083e 0x75c3f2441f8012) (w 0x107c4d188090f36 0x31ee3ed8d8a9013 0x312c72481d7071d 0x13c4d24ca386de)) (q (w 0x144410282070682 0xdc5b8404f8a12 0x328c10589a509f6 0xf8420f8809009e) (w 0xf8c21648098a22 0x2dce5b98d4096e3 0x2f760b18bdd0fb1 0x14443f287db1349)))) (q (q (q (w 0x35145ee888e9947 0xae4026808097bb 0x2062f881c2809b 0x28222f8c62b159d) (w 0x37c443b4acf84ba 0x32e62f88e76996f 0x3306197802f0fad 0x25f2664ca8b006d)) (q (w 0x254365497d8bf2 0x102c2d84ccf84b6 0x8d42b94cd38806 0x22c42e423d847a) (w 0x2fc60a87eb101e 0xc0473b485d8d6e 0x17c64e285f11ad6 0x225a66cc67b0edd))) (q (q (w 0x220266dc8990a9a 0x9744aa4c899912 0x33c60418a5899bb 0x99206dc3c901b5) (w 0x259c5fa42658d8a 0x17c648885f08793 0x340c02e83a90de1 0x334c1df847508e2)) (w 0x20ec2a685290862 0x299c38483e316e2 0xefe40b871d0cee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(23,183),(24,1171591),(25,16711614645),(26,1720455),(27,133605495619790),(28,1425454),(29,8412701699742826209419),(30,623984045235574551670631890976),(31,10551893420373096783894),(34,76472970792327787375550618),(38,524949448326766572244862992529),(39,9335065932722246852761),(41,53198934853679317580349574),(42,9298276038911934242894),(43,100615985537169),(58,9003105598140916899991),(59,13651113095330943262770),(61,8117274542246028517515),(62,6494033120253912924299),(63,66498447057536491931697290),(64,27808651527870649867649046),(68,138555110064257),(82,936862535503716487),(89,932332543839166510),(92,927837191354318991),(93,1026919683100868776),(96,9187559508286712832153),(97,114910240563337),(102,7674750842310646415500),(108,1121483179171127326),(109,136128400686889749762659555718424179056646),(113,2028471242300489109506482273075206),(114,576514084792041504),(115,1094503916833038530),(126,16309248135),(127,1012654900665982928595003260938),(128,102266796662930),(133,544757393989323757898312097932),(144,14462490561363849658374),(145,16241279009),(148,8301845566324644954248),(150,1058466873409265803),(152,9187577554025263235241),(153,9335034388280784339082),(155,104576031414278396255363101),(156,842260551895662620),(159,4422075381112613579960434238414870),(186,2312442310330493794906204889636891),(188,1825580289944514897476308764278790),(193,1094495670428213395),(195,139104530112690),(196,990912328639144093),(204,9150427321111833264248),(206,9187577555674530676905),(207,8412728724089973891266),(212,101167217713302),(215,121508115734677),(216,3440768),(222,138555110105300),(224,16980508840),(225,1288047087694594070),(226,1288047087694594062),(227,1288047087694561294),(228,1288046537603203086),(244,80273610948643),(249,8634067138824441004115),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(253,14905419600110310195234),(254,873791246241448070),(255,873793445264703622),(256,873797843311214726),(263,107214464712872),(266,9150670557826466250928),(272,10847144907794660253702),(273,9187573050424696651975),(274,316941969902739739749866799121),(275,8965694149300729634845),(276,74959267587867864047075448),(277,37783396492987538063376410),(278,1035927981531660455),(279,856725236946700783730016108570),(280,55919534564749182701256838),(283,891425031574011810672575840326),(286,1612345298024603689),(287,8264852999535111446559),(288,12550660243),(289,132501754986526),(290,8043600154838469697559),(291,76171219020328988810092713),(295,63173790476715710720688274),(296,1080990366620311591),(305,163425616307353245215308726278),(306,14905446625006609326090),(309,113810125070475),(313,1053944579064430763),(314,1053937981860438154),(315,128655344099466),(320,1026919682966642856),(327,16308756627),(334,123156577886304),(347,8892357563211104788625),(350,38689205305894379926560790),(362,1338782651207984607975840436797446),(363,282270278373146871828672757766),(364,131953946165416),(365,9298276004824792498305),(368,146091433479693359695507202065),(369,8486322008206566809616),(370,11879555217),(372,837769598330101906),(373,1089973376620331187),(374,1089971177462849682),(375,1085466477786890318),(379,1819518574713471015),(380,1139547611231699126),(382,76171514204273412019036360),(383,1103507265045233832),(385,7822122132917426733192),(386,76171514204273412018962632),(396,616566683526024983688022450370),(397,10671497351),(398,4722911482202137485337),(399,8043708259925788049435),(400,104576031409769848825667615),(401,136905372737650),(402,1121528260960043152),(408,4543799549296868539339439805825056),(409,1085490669324083278),(410,86446239720617418101612558),(411,986402128519151755),(412,133605830910099),(415,136905506594969),(436,711647911263723535),(437,932347937874485393),(446,16980582641),(448,2914887322415409610766),(455,810742502202245148),(469,1468216364308684806),(470,14295490707),(473,10671595667),(475,13892837511),(477,945855989319712920),(478,9150593965844059193473),(479,174243681686432774924282416076835116040206),(484,601709890642776143012215996550),(488,133606300934298),(492,7748452219420131205149),(496,711654513233231905),(498,576511335945879578),(500,12175256455500821782538),(501,2150183032896596138257680794451978),(502,12175328519691929477130),(506,1058466323049865370),(508,75264672270106851274195138),(509,73148720008353628869181578),(510,8634062630277010899082),(511,1053962173263995018),(518,7158115910756150100102),(520,923349533773119624),(522,130305953980587),(525,53199082445646305766228104),(526,16711540905),(527,878288799226003489),(533,1504246261309063238),(534,1504246261309063182),(535,1504246261309030414),(536,1504245711217672206),(540,9298212957725321977899),(541,8080606234080112173199),(549,626471110756047178741516460226),(554,15101190289),(555,8892357587952331268290),(556,8412728724089973784721),(560,8892357580805304238225),(564,1080987069898670224),(565,8892141388778314014750),(571,1522266157712302098),(572,1751962932847730706),(575,16711852213),(581,1089990970819895442),(583,8928940284290255675506),(586,123157852962846),(587,8929052892974449565810),(588,139104328515752),(598,11745435801),(603,5801323809674264364125649811922976),(607,297135835857880420980431011864),(610,8634058098081557733406),(611,1558296054712647706),(612,1558296054712582170),(613,1558295504352788506),(615,133055739748507),(617,1053963273782313099),(628,15503441950),(633,113810125037703),(634,13318999609771288756258),(639,9335079443522806939842),(642,8412701696994047139994),(647,126039482375448200147853343),(650,9335079443521531822237),(651,1135030265225158734),(653,601709588411321238805166506118),(654,16309248150),(657,68727262158939),(658,1288114707659669518),(659,316941969902744220258676195350),(660,12765628834750780792858),(661,1121529913986040021),(662,16309198998),(666,1139547611030405333),(667,12987084341976316444752),(668,74962034901242087692312619),(669,12987084341976316444704),(670,12987084341976316379168),(671,12987084341976047943712),(676,132506252443793),(679,194620672491619),(680,896375582583995310105178890287),(681,194621209395299),(682,8634062628074497925258),(683,623997044361407779714067169424),(684,35063092001903540909523014),(698,10067009607),(700,15705383139),(701,576478346570055694),(702,1117015867520983130),(703,1080985421301915744),(704,5801308950768048777645503533146144),(706,1080965076914143279),(707,1418697111117643826),(708,107214598815896),(712,1621353597059530792),(713,1621361843598065704),(714,623989487689222133035544346654),(716,5534437603311664840718),(717,8523332621290513440904),(718,774711505421729808),(721,5132066196407472442720089462472873),(722,67706487500997273770532895),(723,8043618173089700036754),(724,74962293209714411527602344),(725,8966158076695788814540),(727,7708172342585058639872490431930394),(732,94909310753744476157894682),(734,6715326495144419672203),(737,9150593952648576835612),(739,133053122240658),(740,9298212975317508284491),(741,1639378441399271468),(742,8929151952371149299727),(743,9335169527061702992077),(744,9187564039927443767453),(745,9335151511563212128460),(746,15906717917),(747,138554573168844),(759,136905372737755),(760,139104933011676),(761,1121529363223412920),(762,67707889381477186628796509),(765,1228871),(766,7708172398800220013494626989596701),(771,114912455286937),(772,1116992774958547096),(773,86446239720617418101612566),(774,1139547611231699154),(782,549957784193497929607120731413282958934050),(783,601707171482019217629267410998),(784,13651153627726985224245),(787,13724936101522781667380),(788,13724936103172250435636),(791,1139547611231297705),(792,1032515441575166157706720682010),(793,1080966725577695366),(794,139104932765880),(795,8265123232005697019962),(796,12013715603),(797,1135043461982863540),(798,9335169527061367455956),(799,1135030262003933214),(800,1135043461982617780),(804,708174244735740890132368449568),(807,931039717589282765552942252104),(808,4722803382616336883729),(816,1135044011537080521),(817,8929066404872709161106),(821,1026944423521960093),(825,1008905284121591904),(826,7158178969948368552070),(827,3473536),(831,14351864145614343323654),(832,13651153631026661179442),(833,14499438098204019736582),(834,10671571097),(835,14206428078128464511811598),(836,14315123789751604543522),(837,14942159955973048975366),(838,15089733908562725388294),(839,2028404386284037923462673126735878),(840,157783878352922),(841,576491542320398358),(842,3481903),(843,4722803362272150495246),(844,3547451),(845,1859759),(848,7674777866107433869448),(850,3449113),(851,3514649),(852,14094573769),(853,564566551271195428713596698780),(854,3514653),(855,3383583),(858,76171477058551796005568664),(859,138554573062273),(860,3547423),(861,708167596529302768272017711126),(862,3539072),(863,15503843478),(869,4722830383870988599310),(871,3547439),(873,13355924648406880313355),(874,9298276025712023183453),(876,576478346570055702),(879,3547447),(880,576478346570022926),(881,70372704010282),(885,13872496542762679066649),(886,80273610948709),(887,15101141137),(889,3187043),(890,14647165200672710262850),(891,12483682362),(892,14942313105852063088706),(893,15052993570294320398402),(895,133603750527158),(896,1630361895557636173),(898,3383631),(900,3481935),(901,3514703),(903,3187027),(906,10671562894),(907,3383643),(908,12765583798204147130397),(909,16926990841650492131688462),(910,3514715),(912,117581687070618017579352148),(913,711649014735487006),(915,2892057),(916,3514721),(917,1035908187906162790),(918,576514084792107040),(919,1089951383434608754),(922,73450656270317760810721474),(923,3449191),(924,3481959),(926,878300895263424657),(927,131951194357894),(930,927837190414786698),(931,3416427),(932,16926990787607296603275286),(935,576524531696156754),(936,37480722140563735033741346),(937,702641815480746012),(938,563016481593032760),(939,1135009373095297180),(940,2353044271366085089298874074783786),(941,3449203),(942,113810125045895),(944,1116972981198831736),(946,3449209),(947,1053922586415644778),(948,9298140900131283918875),(949,15705358563),(951,576529479565672540),(952,16645005533),(954,576527280542253112),(955,1135030266232520905),(956,11812544649),(957,10551803340134145040406),(958,563003285842886688),(959,3408000),(960,1094498968359354550),(964,1414180314733232157),(965,16980386011),(970,827020116169976890161529176111),(982,120407194738827),(983,684627416971264024),(987,4243016880121228509206),(988,1507377),(992,72541305245646266477281368),(1001,102266997989527),(1002,8264925057129149480993),(1018,14094327955),(1019,1843293),(1022,16711999657),(1028,9335065932719830728737),(1035,3506304),(1036,1876088),(1038,69518621698681120282239015),(1040,1507501),(1041,576493191252230170),(1042,1135044011537178808),(1043,8929066404873044705419),(1045,927821796849270862),(1047,981864992377716826),(1049,1008905283852796000),(1050,1121530463741853896),(1051,1026944424125579409),(1053,4722848418613416312911),(1055,1080987619453108368),(1057,576527279736946744),(1059,3383424),(1061,128654538793098),(1063,1135006073687965820),(1064,133055538389193),(1065,16712007861),(1067,113810125013137),(1068,113809252499590),(1069,8265127720761850642528),(1070,623994323613861535828511416337),(1071,576514084523606048),(1073,13208413748962376736809),(1074,15771828248),(1075,86321931640968),(1077,856730678146176996341057290266),(1078,21269676413706892252499262635289862173),(1110,8633918497494601515146),(1111,8634062628076712738963),(1160,1139547611231649965),(1175,4722780864068108902429),(1176,16309248198),(1177,31131869222130632009891854),(1178,2941231),(1179,8043618171440365453455),(1180,1117024664016846937),(1181,8264979067335235330075),(1182,8486484160886587252763),(1183,9298140911124588765262),(1184,579423645832091459789945266202),(1185,4722884455657577693222),(1186,91282754872004453815599118),(1187,10551947467966604615705),(1188,72538648572195291275821096),(1189,24181431311148993462222862),(1190,8892357587952935125149),(1191,133605428519114),(1192,8412670175645416308881),(1193,133605830647955),(1194,11142297321521979711530),(1195,1080983767806124125),(1196,1080977163420950543),(1197,68727597850716),(1198,1080977169931051089),(1199,16711549081),(1200,4722776342873476685838),(1201,2039977),(1202,11142315338119512449038),(1203,8965991420966902775942),(1204,1008893188151312417),(1205,1135043461982617785),(1206,14027399318),(1207,133605360787591),(1208,85222285762590),(1209,10551974489564368805902),(1210,837771247731761298),(1211,1139547611231568050),(1212,102816753590396),(1213,16175079631),(1214,1135044011469906035),(1215,70372704010266),(1216,86871955701790),(1217,73448811159008440918695962),(1218,1080977170870165519),(1219,16175079625),(1220,10551803352778528759833),(1221,3449143),(1222,136905305301164),(1223,12765561280206010277919),(1224,12987052816778924785689),(1225,3416379),(1226,2580767),(1227,1134987379708313724),(1228,1008886590141939808),(1229,837749804301860922),(1230,6862904954082770862138),(1231,1135009373028253852),(1232,68917073748282960456048834),(1233,1139536065151492290),(1234,9335079445721964413122),(1235,579421832443497163427190292510),(1236,544988887132012576),(1237,67705712620638843091812430),(1238,878304192523108507),(1239,10671538311),(1240,14765744323),(1241,4746623636261903210980570399236110),(1242,576519580135342127),(1243,16980418780),(1244,2547999),(1245,819735405792378934),(1246,4722830383871055749134),(1247,1053962723153666195),(1248,3416445),(1249,3514655),(1250,139104933011640),(1251,8929151952371149709393),(1252,113810125045899),(1253,113812004135051),(1254,121508384153736),(1255,56523997397979358288265270),(1256,14315123807345938333762),(1257,7600842272124739649670),(1258,96217939001483),(1259,87421510426771),(1260,102815008759955),(1261,16309330098),(1262,576524531696025650),(1263,842260551895662682),(1264,1597590),(1265,4722803382066648186909),(1266,2580791),(1267,2176963526167573512214),(1268,1139547611231699122),(1269,14698143891),(1270,3416411),(1271,1135043456143466526),(1272,1135044010932404326),(1273,23879015370789649801011222),(1274,576487143736950822),(1275,1121528813400072288),(1276,1117015863494451230),(1277,1117015865105063990),(1278,14832279698),(1279,954862087452139666),(1280,4722803382066446860314),(1281,37782879876059936313393181),(1282,12349505681),(1283,8633787858466026315806),(1284,70372703944730),(1285,8265123215508995563547),(1286,1117019166458519654),(1287,16309330130),(1288,136355549806721),(1289,16711983288),(1290,1135030266030686301),(1291,1080987070167130256),(1292,4722722284834474082321),(1293,3394610777814538207261),(1294,7637699726526800527495),(1295,2176968032516785356826),(1296,8486484158686758821927),(1297,1135040711861280924),(1298,8634062628076712550547),(1299,7140022261010161706786314215194656),(1300,56220437682920203387068467),(1301,1400645325454360590),(1302,87421308977176),(1303,10551947470165694996502),(1304,2028404384168011861222355525255174),(1305,2170465435547780508135207559380998),(1306,87421509361679),(1307,9298275992726473170974),(1308,3416435),(1309,11142315338119445266446),(1310,873796744672108682),(1311,15772418144),(1312,10671562835),(1313,3947868971642804027406),(1314,7748434236364347834515),(1315,9150639005139001606187),(1316,2089335797133173826439968242941962),(1317,15503835214),(1318,990912328639144095),(1319,11437445227251558113302),(1320,871584749912845593437014818848),(1321,1072112596985051201050039861270),(1322,15369437304),(1323,13208332681418425950255),(1324,16926990841650492131713038),(1325,113810125013127),(1326,14020088509751603503133),(1327,96217939001479),(1328,8264857500385557954656),(1329,4722852930459380867114),(1330,576523978181894170),(1331,3481963),(1332,11437499272096421175334),(1333,12765709902292852490266),(1334,94018915745931),(1335,29922832695026112912244742),(1336,9298249016208953901112),(1337,1414193508872806426),(1338,109411771653779054783848495),(1339,47153494062834282639663137),(1340,9298280529867581235350),(1341,10551893412126692392977),(1342,14698438810),(1343,65892213129641477445771278),(1344,8966153568147486605506),(1345,94909679945352030904270907),(1346,9298086821201158496334),(1347,1504246261308645390),(1348,13893181590),(1349,133605361270938),(1350,8412728729038447247554),(1351,11208409223),(1352,1008903084829810784),(1353,120407194755214),(1354,8412710709141372993730),(1355,10671538323),(1356,8486511180284925698087),(1357,1612416766616059942),(1358,708167595791243854139286085654),(1359,136901547139241),(1360,1085492869622939805),(1361,1035935120370294823),(1362,1302663),(1363,195),(1364,87421510361227),(1365,15101214927),(1366,1135044011537268948),(1367,12322906976431257542726),(1368,12987070831177165439005),(1369,1482928),(1370,131953543463056),(1371,515043508832489561450664263814),(1372,62871522033746114272919691),(1373,1843405),(1374,58491143595840572172175143684769849376),(1375,136905573728361),(1376,7261870236196289693586831184281622),(1377,10671513742),(1378,916151800548492188690220367922),(1379,1974318),(1380,15100879001),(1381,133605831188693),(1382,1094498968963555482),(1383,576519580135317530),(1384,6715398548333900587023),(1385,15369650290),(1386,120410617782426),(1387,133605764063437),(1388,4178636939805184104210838994542614),(1389,563003285641101341),(1390,4722776342873476685846),(1391,133605831123122),(1392,563003285842837578),(1393,4722776328030002585614),(1394,8634067138824709456076),(1395,133049564938337),(1396,7505387856700126030729720984199195),(1397,8486529218331325087944),(1398,101715027345545),(1399,262466865186225991416331452422),(1400,133052182536306),(1401,9335142496116747673801),(1402,1121529913046163637),(1403,127007485812883),(1404,16175079569),(1405,900821639964467334),(1406,32342160285471893740707869),(1407,120407194837134),(1408,12987052816778052313120),(1409,123314123386405014953541657),(1410,12349415569),(1411,10671570967),(1412,1089958531535323250),(1413,34458075608697675058839570),(1414,1008905832937685025),(1415,12322785372643577421855),(1416,1121529913046376658),(1417,1711436585662947419),(1418,106390194929469433955590176),(1419,126457931743432),(1420,136905506963669),(1421,515044718053547159299254501514),(1422,1441849),(1423,10551803340134145040398),(1424,576490992228941846),(1425,1012654900665982928595003195398),(1426,1089972826193207410),(1427,125355601141899),(1428,576477796478664718),(1429,1058448728715944075),(1430,16308682899),(1431,9298249004116675018845),(1432,247607957310063223079140941863),(1433,12765561280205473407005),(1434,9298276039463033012434),(1435,1085495067505197165),(1436,1089990970819879113),(1437,986403780672577675),(1438,4908798740426169514289282929533042),(1439,9335147007963584798933),(1440,133056678477902),(1441,15503868111),(1442,16106913873),(1443,10671538315),(1444,2596396037224723877486678037970958),(1445,1925166),(1446,10551893412126692425745),(1447,67797767510161627584789409332214644768),(1448,990879339733221515),(1449,104576695564619044209549341),(1450,111611101692043),(1451,16616688732438838669019731254139215882),(1452,282281160218219458583758716934),(1453,1053937981860438159),(1454,1414162722278776874),(1455,133055538405577),(1456,702645114417979425),(1457,4722848400468722704410),(1458,981886983818403975),(1459,539804123671108462435275817104),(1460,1116995523469181057),(1461,4722722293080878473238),(1462,133056410894537),(1463,114360820310152),(1464,12322906976431257542670),(1465,62266321312731443424788495),(1466,9150638968851158327395),(1467,1094477525197996179),(1468,466993),(1469,15827788350986566361114),(1470,679959),(1471,1414190210337841178),(1472,16980385949),(1473,1135039059909247105),(1474,1666466566462398514),(1475,1139543212178546882),(1476,138554908754132),(1477,10671472663),(1478,1080965077316993168),(1479,67705712670180088998838368),(1480,16174833770),(1481,120960977551387),(1482,1228883),(1483,16711614581),(1484,11745345566),(1485,12765709898993713274909),(1486,121510330359961),(1487,10551749296938616569873),(1488,1080987619452698768),(1489,14094033031),(1490,6125867125761287662362824324538382),(1491,1765467133854670854),(1492,12987070831177367224352),(1493,15503450247),(1494,109420847483397314911485994),(1495,680007),(1496,901329760961706433388141428779),(1497,14094164121),(1498,576519582752784426),(1499,1089987120515678387),(1500,34458075586179676921987090),(1501,16712007833),(1502,12765583798203610259485),(1503,133604555956371),(1504,18942837722587165978532398015749111814),(1505,16712081577),(1506,120407194837142),(1507,2744448),(1508,133606837543093),(1509,133055538430150),(1510,8892141386029535010846),(1511,8892366596801725964488),(1512,133605361311945),(1513,1711436585998639196),(1514,1026944424797077698),(1515,127007687123079),(1516,16174743697),(1517,563003285104230429),(1518,8043618172539943247899),(1519,1090003613055852658),(1520,68917073748277462763585693),(1521,139104932528309),(1522,126458669998286),(1523,72846193360510446223368386),(1524,1080950782457741345),(1525,68916815340717699916611740),(1526,1950089428668301334),(1527,1080983769818849307),(1528,6715331001493094449206),(1529,74960116147105199498666038),(1530,1058448728716075162),(1531,10671472775),(1532,4722884429266077171738),(1533,123615100291544634567647238),(1534,122407096840658888262115334),(1535,8412728729037172129949),(1536,819754099772031030),(1537,11812544665),(1538,11342651537),(1539,100066833702966),(1540,102816552386614),(1541,9150269686871960772624),(1542,101716369547318),(1543,1013431425616298014),(1544,13892829214),(1545,12349415561),(1546,1008893188419747873),(1547,13892763783),(1548,1135040162104877170),(1549,873796744135131270),(1550,13651113095330338922551),(1551,70730240837512706336538730),(1552,8966135548799832473746),(1553,87421711663243),(1554,8412728729037641891997),(1555,927828394320977935),(1556,133605831172274),(1557,133605831172277),(1558,8966135553747634798738),(1559,9298167906338033598497),(1560,133053457694834),(1561,981872140075745370),(1562,134156727894235),(1563,7600896314770914394139),(1564,1080966175754780699),(1565,38688983800832165461352473),(1566,1089970077414260850),(1567,1026919682966675591),(1568,68915929865480813361356946),(1569,837768498281513018),(1570,986391134678106271),(1571,96217938993287),(1572,120407194804371),(1573,810742502202261534),(1574,9298276039463032791218),(1575,120409812025491),(1576,1008900885806555232),(1577,10067452039),(1578,12322780866295170981919),(1579,8486511167094544711713),(1580,1135026963334570077),(1581,8264857502583775559738),(1582,1103514964244193426),(1583,9187568539678109270162),(1584,8486484144393913065499),(1585,10403102867),(1586,1099011912761753775),(1587,9150287705671201398812),(1588,9150566928848098377817),(1589,9298167939323516395550),(1590,1302675),(1591,55012618834602977765089422),(1592,1080987069696835665),(1593,12349448337),(1594,824246152782233734),(1595,102815814115470),(1596,8928926776787827171359),(1597,8412728724086416613404),(1598,1121520016502046865),(1599,9298248963432396005392),(1600,1974499),(1601,12349464721),(1602,1135030815786959004),(1603,1026922431410020487),(1604,8634112154473641828406),(1605,73146911988708436817862795),(1606,828755250840281223),(1607,11745353863),(1608,6789199049178161004692),(1609,1135028616763613340),(1610,1135030815786868892),(1611,16711549097),(1612,945855987910377618),(1613,1058466873409249419),(1614,16712097973),(1615,1896078671618916402),(1616,16980582581),(1617,1139534415615557660),(1618,1117015862554927120),(1619,1139547060200341633),(1620,13355929156955920621615),(1621,9298140884736309698590),(1622,1080966175619538971),(1623,138555109933185),(1624,8264843959346414444571),(1625,128106997809320),(1626,5829855740962542395422),(1627,8043618185727237677083),(1628,9335174031210213441708),(1629,1117005965943611470),(1630,8892393607402762928297),(1631,1080981022584717456),(1632,702628066148712473),(1633,1135043460169998426),(1634,1135043455203942416),(1635,8892267489019131265169),(1636,1094496219311980698),(1637,15101141129),(1638,1135043458022514746),(1639,38689426612764127604891659),(1640,92369581219870),(1642,8892344068353730928655),(1643,1121524962492252266),(1644,563013732344275036),(1645,8634112156672665083962),(1646,91277847448039477437923375),(1647,1085467577835462710),(1648,819754100107386934),(1649,15101288605),(1650,7600878300365559554063),(1651,716156463526002742),(1652,87421443252359),(1653,9298276039463032750258),(1654,120406858768467),(1655,13208386729564038815782),(1656,43221164334284717909336089),(1657,7600761199081552486428),(1660,136903225057464),(1663,1116991675178483832),(1665,13355924648408021327914),(1670,76171477310752275358351477),(1671,124806650757288),(1674,1135041812513841332),(1675,1135040163111444597),(1678,9150404784419448447030),(1681,1058466323049701515),(1688,1121530463204958380),(1689,11437499272096421175318),(1690,133605361016971),(1692,810742502202212376),(1693,1053941280395296874),(1694,1026919682631098536),(1696,927840490828922958),(1697,8486430115490425069607),(1703,1139547611231748280),(1710,1035926881885814886),(1711,9150620988537844391975),(1712,13651108582381641228307),(1713,133605361328329),(1715,87421510344839),(1716,10671571079),(1717,2040037),(1718,8634112112688173015079),(1720,138555110088899),(1724,87421711753363),(1725,96217939001489),(1726,1914089222441812010),(1727,87421711687819),(1728,1522279352187379730),(1729,117570471193471488694116358),(1730,1026944423119003793),(1733,1026944424327266449),(1734,117570471175457090184601610),(1736,123323642009937538569273382),(1738,11437526291494759424041),(1739,6288294709540321106910483858055195),(1745,1360188245690073102),(1746,122406174417886809864421391),(1747,950361788171845811),(1748,16712106137),(1749,1089998668676251814),(1753,1414189110826254383),(1758,86441553765684210439553055),(1761,1139536065151385745),(1764,8043708210992957235217),(1769,9298140877039728304144),(1770,1080983767805583387),(1772,123314123386407213708361757),(1773,128651182932074),(1780,136905372786872),(1787,6789163011584847675537),(1788,995412625906122888),(1790,131953476337832),(1791,9298212975316300472413),(1792,122407096840672632358789126),(1793,6862891410292029530143),(1794,108203104088588605979025455),(1799,16980402344),(1800,1139547610560651491),(1802,139104865288312),(1803,133605830860978),(1808,138554572284001),(1809,1080992565912002603),(1810,7600896314764337471503),(1816,6862891436128740794384),(1820,981883686357368922),(1823,711654513232846881),(1825,9150566947541339070491),(1826,9150422813660022513722),(1828,810742502202146832),(1829,54408008319310178454085665),(1830,9298275989428407902297),(1835,16711491729),(1842,76170370100764090078830625),(1844,1080949682677227553),(1846,927838841628008529),(1849,119858043002970),(1851,76473745663674068514472104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c64bf8b311411 0x11d622481e710bd 0x1b160c08d6715fd 0x1bc63d0808b101d) (w 0x334e33e867b1bb5 0x33d66b588370a8d 0x1d4a5eac6ef17a9 0xdc59c4cf78f5a)) (q (w 0x33ee1518cdc9673 0x1d8267ece111a61 0x30d2680c13b026a 0x341624184d70ee2) (w 0x341e08087710c21 0x52684c15f0d09 0x4d409d8a2d03ce 0x12ac03a86589a17))) (q (q (w 0x2c5a03ac47d0c5a 0x117622b845d08fa 0x10aa354c6a9162d 0x402215c7250e0a) (w 0x18ac306860f090e 0x4d40c881f88e0b 0x120c28e8ad50276 0x1f604f807c9a23)) (q (w 0x344e1b683710021 0x88e1d18223094d 0x73c4ea80af1335 0x7c4681883c9a33) (w 0x138c07241f183da 0xd845924d1b8cf6 0x150c5f385469a3f 0x4ec0c7872e97cf)))) (q (q (q (w 0x1cba690c1d1039e 0x7340c78d258062 0x1cba693c2411a42 0x349c0e5802d1916) (w 0x322e01782411a42 0xc6c6bf83b30e5d 0xbc12082ec9a43 0x29643e54d2786be)) (q (w 0xd841bd8327164a 0xbc442892517be 0x14252cc1230116 0x29643d14d299826) (w 0x349c40882c310d2 0xd8459e4a5985ba 0xd8424b4b3d9a3e 0x31e4678841a892f))) (q (q (w 0xae412683630f96 0xbc4428327187a 0x296459e849706c2 0x2c07882dd01d6) (w 0x171c69388110586 0x19e435e42dd805e 0x1ae44958365125a 0x2c945828c30892f)) (q (w 0x75c5cf45c786c2 0x1e8c0918b9e94b3 0x125e43484970b8e 0x1b2c48b85db1249) (w 0x1e8c045802f110a 0xd74129892b0cf2 0xd9449688690b8e 0xb7616e849702be))))) (q (q (q (q (w 0x1cbc68f8c8d1861 0x20444ec8685031e 0x2a7c61842dd85ba 0xb7616e834512be) (w 0x249224bcc8b1021 0x4645b545c78bba 0x171c4698123092e 0x1f2c017888510d2)) (q (w 0xd9460c42dd85ba 0xb7616e8ae711ea 0x306445e8909170d 0x125e4928ae711ea) (w 0x1a2c5bf87310aa1 0x57c41182cd0d1e 0x22c0428811039e 0xa5410c82130106))) (q (q (w 0x22ec42289f519ba 0x9740178885120e 0x299c35e86990d9e 0x21c14c40858cee) (w 0x2b3c0bb868f0432 0x21415382a5136a 0xbc44289071176 0x21635e86cf04ba)) (q (w 0x30f423182470a91 0x1fb41ba8371124a 0x2acc1bd8acf02d2 0x91e04287a30b5a) (w 0x57c0b981cf1021 0x2545bf8a6e8aa3 0x179c4698a631a06 0xbc42a88823059a)))) (q (q (q (w 0x86410989170106 0x27d466e8295187a 0x91c15182b90566 0xbc44280850f46) (w 0x1b3c44e825d11ca 0x19dc53386bd0d32 0x22c0918960810b 0x91e3d188e51022)) (q (w 0xdec19384710629 0x1b7c5a482a31047 0x5f46924a638d7a 0x4440e681d102f6) (w 0x221448388bb14c6 0x2c220bdc247005e 0x2274123817b0106 0x380419481fa82f7))) (q (q (w 0xd3410c82130d26 0x1b3c14a829704aa 0x2d5c18a4a9f8d7a 0xa941bd83270d26) (w 0x1f2c54f82a3054e 0x73404181110256 0x5ec0af81770aa2 0x22ec42286bd0dbe)) (q (w 0x23940178885120e 0x227424b82470f46 0x247a0bdc86905ba 0x125c04282a58bc6) (w 0x2d9a153c86905ba 0xa9c2e68a630222 0x91c0bd87ed02d2 0xbc44289071176)))))) (q (q (q (q (q (w 0xb7424b88e5113a 0xbc4518417b90d2 0x96c12a82190426 0xacc14a8297187a) (w 0x22ec42282a30572 0x91e0178885120e 0x8cc3e5811b0d1d 0x241c45d8c3d164a)) (q (w 0x1a72153c02f110a 0x12441ef807908f2 0xf9449781ab0cce 0xa9c1b9892d165e) (w 0x28244bf825b04aa 0x35c1238ab306f6 0x74403381a10106 0x1ab405f8111039a))) (q (q (w 0x270435e86cf102e 0x22743f681690efe 0x208a03cc12311ca 0x24aa0d5c6bd0dbe) (w 0xc54193832d0066 0x25fc23882550d1e 0x221435e86df1412 0x30f445d8907005e)) (q (w 0x2540d582b90566 0x22ec03c8a630136 0x5a40178885120e 0x1e6472889d0fda) (w 0x204404ac1231b79 0x270c472889d00f2 0x22f44848d85102e 0x21448f817b1682)))) (q (q (q (w 0x1e624b82dd10d2 0xdc45778bbd0fd9 0x21141bd8b25159e 0x2492042c8170e3a) (w 0x4743e58085057e 0x30ec500801d0122 0x221409189610db2 0x125c4348173005e)) (q (w 0x2274408807911ea 0x258200ec8e505ba 0x743d181df0116 0xb7444e88691022) (w 0x1e447a849711ca 0x2165ef837a803b 0x96c12e83c507d5 0x1cb450083e5125e))) (q (q (w 0x245c27286cb01ca 0x57c6bc8af70fda 0x20c05681cd0e5e 0x241c38a84f30256) (w 0x234c091802f110a 0x5ee15288d28137 0x28045b182cd1771 0x1c7448381690e32)) (q (w 0x2bc43f64247902e 0x12d44958963048e 0xbc44284bd0976 0x91e47281230f96) (w 0x24b427283750fd9 0x5ec123877d0e5a 0x74472809b0246 0x125c16e889d10d2))))) (q (q (q (q (w 0x2c2a00ec07911ea 0x278c38c872d088e 0x2c5438e890709ca 0x24b204dc8170e52) (w 0x271c07284e306ea 0x5ee09184211a42 0x26c21280df14c5 0x139449789e30e32)) (q (w 0x48c0bd87ed02d2 0xbc44289071176 0x227204dc8170e3a 0x270c47282dd012a) (w 0x125c434801d102e 0x25404d8810812b 0x125c03c88f5003a 0xb7444e886911ca))) (q (q (w 0xdbc5ef8924803b 0x1e61b98b2506f6 0x13c43f681810d09 0x1e600e8079125a) (w 0x24b41b98ca11879 0x258c57887ed17b6 0x1e43e584bd1256 0x2b9c09180e510be)) (q (w 0x17644df848e80f3 0xafc1bd824d01a6 0x104624872e812b 0x25461e8b6f198e) (w 0x24943d682bf1566 0x7403c8443138e 0x1a5c44240798842 0x25604e8ae7005e)))) (q (q (q (w 0xdc41b68b250109 0x270c58f87ed124a 0x2543e58123102e 0x2b9c03c8811013a) (w 0x1e643482dd113a 0x242445e8be71249 0x7600e807911ea 0x7600e85c711a5)) (q (w 0xfa03cc1911391 0x111c37d40858232 0x2c0c396885f09be 0x25640b8729162a) (w 0x5b436c80df0995 0xc5204dc8170e3a 0x177c00e40d3963a 0x48e5918b02803b))) (q (q (w 0x2a1a00ec01d1249 0x29ea0bdca7b011a 0x5cc0e4424783b6 0xb2c2398604854b) (w 0x1d2c3a6867f0dea 0x9fc11d85cb0ea2 0x27d41e1805b0042 0x1af43678cef0532)) (q (w 0x1dfc51c86770e72 0xa9e2a68bb5080e 0x150a165c4831505 0x261c57542dd806e) (w 0x1842178c7c30a86 0xbc21efc4a10936 0x2f1c55742f192f6 0x11c62ec87c687d7))))))) (q (q (q (q (q (q (w 0xbc63e485db05e1 0x119a239c735006d 0x11e620c855715e6 0x3274247c3731971) (w 0x151c18c8542892f 0x299426189dc8aa3 0x130e30c82cf12b6 0x138626f84e113a1)) (q (w 0x35fc18d83b30f5d 0x29a4146834e8aaf 0x30a400e428d859e 0x1f341be87c88b8f) (w 0x60c64c45cb8cfa 0x34e472b863b0906 0xdd4017837106da 0x395c69c41838aae))) (q (q (w 0x60c1b8877106da 0x18443fa8d068307 0x33b2165c4830596 0x29944ad860302be) (w 0xb2c00e8619059e 0x1af40d886990eb6 0x1ed469c8e570f9a 0x60c1b1837106da)) (q (w 0x1f3c33d802f0f66 0x1f320c1c7bf06ea 0x141423785970d02 0xe943e28dab09b6) (w 0xc5c21782110436 0xb3c36f870b0eb6 0x1ed435e88170362 0x1f3c00e86630cf6)))) (q (q (q (w 0x1ec41ba8a8b0892 0x275403587bb0222 0x20c0568069039a 0x27ac57f81810f5e) (w 0x60c4b487830d8a 0xbc3d987bf0f86 0xc6c4f587ae8307 0x60c71f8b610f5a)) (q (w 0x172c3e741838f7e 0x1c7c34c87888597 0x139443287c70a52 0x141601787b3059e) (w 0x14143dd85dd0f91 0x740c787b502be 0x14163df809f039e 0x1f22165c67b0595))) (q (q (w 0xf942378c211902 0x73c0c7815f005e 0x139416585050f5e 0x1ebc04f87bf0f7a) (w 0xf8c23845058636 0x2a43dd87c9125e 0x90409a87b503a2 0x1ea471f84e50a0a)) (q (w 0x60c3de87bf0596 0x1f3c287801c88e3 0x1eac0b9837514ca 0x60c3de877f0aae) (w 0x1efc16587b308e2 0xbc43df4505805e 0x1e3404688748a1f 0xb2e16587be8b97))))) (q (q (q (q (w 0x388a2e6c67d0a7d 0x14e601c853906fa 0x253431dcc95179d 0xdf45f385db0a86) (w 0x23c448088b50d2f 0x2e1a34ec91d19a6 0x334c4788901116a 0x291c33c84390d5b)) (q (w 0x1bd648e828b0d3a 0x34ea356c6ad1239 0x24845e1836106be 0x1bd435689230cf2) (w 0x19ec21c46ad923a 0x97414585391122 0x2e1c44d44398d5a 0x1ab412e88951116))) (q (q (w 0x19e4460453986ca 0x81c16d46f59186 0x32ec46b472f841a 0x1d362ed8aea8e6b) (w 0x1cbc3a647519ad6 0x25ec2a189870ea2 0x2e0a3a6c53906c2 0xc64239882506c2)) (q (w 0x2a9c2a385431ad6 0xb1c51947898112 0xbc44147a385a2 0x14e43a687888f63) (w 0x333434b889a8e9b 0x14e43a6888b112a 0x213a29cc6ad04ba 0xd7c34bc6730cf6)))) (q (q (q (w 0xd841be8bc30d5b 0x1d341b28cae8e9b 0x1e241b286b68f13 0xbc221cc5390872) (w 0x19ec48d45398232 0x19ec3cc478991de 0x156400e47bd8f4e 0x1a5c23783a515ea)) (q (w 0x12bc30b876b0ab3 0x162c2cf89f10956 0x196c32c83610bb6 0x1f2e65787cf068a) (w 0x185c3b585590f11 0x162c2cf84ab095e 0x196c32c83610bb6 0x1f2c33d87bf068a))) (q (q (w 0xd843564559995e 0x1f2e51a83168d5b 0x38123f6ccd311e1 0x2222408c955126a) (w 0x208e01788790cf6 0xbfa422cabf1021 0x19e444342ff8ad6 0x75c17048659112)) (q (w 0x1514286804c90d3 0x3c431c450d88b2 0xdea31cc1010a8b 0xbc31c83611706) (w 0xd3c4ca8b9e8c73 0x226c65687a107c2 0x2ec601850d101e 0x3e459f81cd141e)))))) (q (q (q (q (q (w 0xbac00980f101ea 0xd941ba83730202 0xb0c21c802f0c72 0xf84170463985f6) (w 0x203c3f5889b0f42 0x2ec15c824902aa 0x3e407581cd141e 0x40417580f101ea)) (q (w 0x10e4017836506ea 0xa141bc82a305f6 0x258c04442e18c72 0x18e414282e11bfa) (w 0x58c3a442e185f6 0x14e419381d50436 0xe3c6258d5d1c72 0x17bc0e68c091a72))) (q (q (w 0x3c45e1895f06f6 0x176c1b1836106b2 0xc8c2fc82eb05da 0x18e617082fb005e) (w 0x40417580f11659 0xbc16d8361110b 0x1fa44ec63905f6 0x2cd4565839d0a92)) (q (w 0x2c07a80f901d6 0xbec017810106ee 0x15262ed876b0406 0x1f12432c02f10c9) (w 0x24cc38d87e703aa 0x177439a809d0a72 0x300c432837b064e 0x177468282dc8e37)))) (q (q (q (w 0x176c3b5854906b2 0x152631c82e1113a 0x3c438d81cd13dd 0xbac176836306b2) (w 0x18e444e85db0a92 0xbec1618439005e 0x21146ae454985c2 0x34ec17f83230bb6)) (q (w 0xa1415d8cdf05b6 0xbc2a482a306f2 0xb8617082fb0872 0x221217fc4fb09ad) (w 0xbec170802f06ca 0xcce2ee833285c3 0xb841be89f9013a 0x2742ee85168a93))) (q (q (w 0xb842a485178c7e 0x224433e889e8a93 0xb0c28e89b28c73 0x30541a08df68e37) (w 0x3ac31c871b047e 0xbac1de89f901e2 0xdd41b9837d0202 0xb8417d802f06ca)) (q (w 0x176c3c440eb8a92 0x208c521821b077b 0x224433d88a08e37 0x44408c8558908b) (w 0x10e42ed87891266 0xb8441187ed0586 0x156438d88448ab3 0xb0c2a480eb0c7e))))) (q (q (q (q (w 0x343a075c2e10fda 0x18ac306876b0262 0xdcc08082eb01f2 0xbc50886b706ca) (w 0x1f2c521413185f6 0x176c506821b05d7 0x3d41a786e51316 0xdf408089fb0c72)) (q (w 0x1526161802f06ca 0x3d41a789e505d5 0xb0c0178101108a 0x1e2410d874d1046) (w 0x152465788230bb6 0xb843f6813101d6 0x2f0c65740eb8872 0x25545bc8a6881eb))) (q (q (w 0x1b9c37286951316 0xb8610d82cf069e 0xa6418a80831715 0x1b9c37286951316) (w 0x20c515831485d7 0x57c0e681cf0222 0xdec19382eb06a6 0x3d435688450436)) (q (w 0x1a5a2a4c4391046 0x742a482851c2e 0x208c075843905c2 0x1ab4422856d0ed6) (w 0x1f8207ac3bd01ea 0x27da1dec7f10cf6 0x145c343823f03ba 0x32bc2ed87890436)))) (q (q (q (w 0x208c16581190872 0xef228bc0f50c7e 0x1ef4422836d10d2 0xaec15f874d0d2e) (w 0xdec65782a3050a 0x3d431f8517068a 0x7207ac439195e 0x219417083bd989a)) (q (w 0x15b43b580eb0872 0x15262ee88748a2f 0x1f5c43b85599406 0x21cc4448c0717ce) (w 0xd0c34e82e110fa 0x10e401785170646 0x18ec2a1451781ea 0xd0c5f38c4306e2))) (q (q (w 0x145c666888b112a 0xdec2b680f50602 0x4445ca85fe8603 0x262c2d983150cbe) (w 0x1b1c36487471472 0xa6404782ee8a2f 0x39242a6821b0a2e 0xd0c66b8c09109e)) (q (w 0xd7c1b0802f0646 0x3d4180837b064e 0x26bc4e942ef8872 0x145c29c89ee8a2f) (w 0x1b244c583150222 0x177439a808f0532 0x2da4662821b1806 0xdec19382ef10ca)))))))) (q (q (q (q (q (q (q (w 0x10e4145830106c2 0x19e448c42ef81ea 0x145e2ed83019236 0x145c5e185db1ab9) (w 0x357231dc36106be 0x110c1b885f70b3e 0x29d45b887e70b82 0x1774466808f1406)) (q (w 0x1b9c3848a671566 0x2f9c16788df069e 0x225c43f88b31226 0x176c47e891b0f3a) (w 0x18ec21c802f0646 0xbbc28b80f505de 0xbbc57c80f485df 0x145e2ee88cc85df))) (q (q (w 0x225c1b687e71406 0xaec6ae891b1226 0x176c21c82ef056a 0x2f9c510835f0b3f) (w 0xaec6ae88b311fa 0xbc07a85db056a 0x15643eb463f85de 0x28841af836d10de)) (q (w 0x220466f888917ce 0x18fc10d887d10e6 0x3d42ed843905de 0xf8c2a44559805e) (w 0x32245f385b710ee 0xbc43e88731102 0x340c71c463f8646 0x17be2f7835f1a82)))) (q (q (q (w 0x213c621865f0eb1 0x162c2ee85ef10a6 0xc8c2a688110b66 0xc8e14986c70e8e) (w 0x2f9c46f863b0b3d 0x1a7419188b311fa 0xa4c36387470c7e 0xad415d85db0ab2)) (q (w 0x10e417780f50546 0x248c33c89208527 0x156616e801c8647 0x167e2608d030a9a) (w 0x330a2f7c6150039 0x177439a859f17ce 0xc044aa86c70e8e 0x1bd421c80f50546))) (q (q (w 0xbbc15a872f10ca 0x3d62ed82930646 0x2e1c149c5dd1145 0x177446542ef81ea) (w 0x26dc5c342ef85de 0x22a433e88c08603 0xbbe17783328647 0x57c1ee8a8b0af9)) (q (w 0x1c2c1a9842d16e2 0xa6436386cd1326 0x110c2308ca5011e 0xbc4fd821b0646) (w 0x17dc2d082148647 0x81c0758adf0646 0x176c506876b0576 0xbbc3f683650c72))))) (q (q (q (q (w 0x85607a837d0872 0xc8e01782e113f5 0x283419182150039 0x10e41b286390bb6) (w 0x183a10ac0f506fa 0x3d410a80eb0cda 0x2832191c56d0ed6 0xdf419183338bb6)) (q (w 0x1534199432381ea 0xd3c3738a670b66 0x27ec1b28639059e 0xc8c00e802f06fa) (w 0x1fb421c82150b82 0x358c00e421581ea 0xdf410a8ca68647 0x2bf4445421581ea))) (q (q (w 0x22d445287db06ca 0xc02199c2ef01ea 0x2bf471c4301841e 0xe3c18084dd09f6) (w 0xdcc1b78d3b1886 0xbbc07a836506ea 0x115c65e42ef842a 0x14242ea8333134a)) (q (w 0x81c10a84dd09f6 0x3d41ba82ef0576 0x3d42a1821481eb 0x150c498847881eb) (w 0x238c21783a50a8e 0x2241f18421168a 0x3d448e8e210d6e 0xbbe5a2842c842b)))) (q (q (q (w 0xd841af87fd1bf9 0x2d62199c0890603 0xccc44d82cf059a 0x86c48a821903d6) (w 0x15f61f388b70f62 0x15f41a783011135 0x22421c85b50b66 0x1ec410d8915123a)) (q (w 0x3d43a3899311a2 0x86c19989148603 0x2eb2199c0f50f62 0x1a3c16786f300be) (w 0x2d741a9834f0d12 0xc042e283331136 0x240c21c88b71252 0x86410981eb123a))) (q (q (w 0x1ec410d89150bce 0xc063a3899301ea 0x1c1c5a282150859 0x179c4688e210602) (w 0x3d43d8821b122a 0x2e0c5828dfc842b 0x238a180c36106be 0xbbc546833387c6)) (q (w 0x150c429870b0b2e 0xa545098dfd0d9a 0xa8c1bc82850572 0x388445c80890872) (w 0x1adc2f388d1123a 0xccc48e437981ea 0x1a64146889a8667 0x10b44a5870d0dbe)))))) (q (q (q (q (q (w 0x126c308801d0666 0x31f422184f70942 0xdec19385430a8e 0x234410a830106f2) (w 0x10e410d89150bce 0x22e43d8808901d6 0x1ada10ac0f50d6e 0x2092146c0f50a8e)) (q (w 0x19642a18abb07f2 0xc541938cf91426 0x1adc45c87b10112 0x2aec6b58a948603) (w 0x444255896d0a86 0x1b244c5828d0602 0x22421c82150532 0x85607a86b71172))) (q (q (w 0x1b9c34a87b90529 0x27a42bc8d4e851b 0xb3c146834e8603 0x37f41a18301003a) (w 0x10e401788831136 0xdcc1b280f501d6 0x238a146c21506de 0x28440b483018f16)) (q (w 0xbbc1f183008667 0x86c48a85e711a2 0x1b9c34a87090532 0x1fac297833306a6) (w 0x28443d8891d1136 0x8541b28375051a 0x284210ac0f50872 0x17ba146c0f50a86)))) (q (q (q (w 0x1dac48a846f05c2 0x234438e85e7098e 0x286c1a983e30dd2 0x137427d88e302d2) (w 0x3ac21c889b051a 0xdd43f5891d0f62 0xd9407a80891422 0x258c146c0f50112)) (q (w 0x179c1708d5c85df 0x27a404e801d1a82 0x310c6008d0f1896 0x10e4017836f06ca) (w 0xbbc146821501d6 0x2e0c0198dfc85c3 0xa3407a82e10067 0x362c5c642e185de))) (q (q (w 0x34cc1938a130c6a 0xb3c1aa86e51316 0x83c68789e9003a 0xdbc1b28c431802) (w 0x7440af81110066 0xbc17782e1039e 0x3d407584390516 0xb8614682150106)) (q (w 0x1f40d084f718f9 0x150c6c283610566 0x1544468808f0f42 0x73c41083451172) (w 0x85404180f51586 0xb86170820b051a 0x1bc404e845511a1 0x85407a82e1101e))))) (q (q (q (q (w 0xdcc72b8dfc85c3 0x325c24c42ef8d6e 0x1adc1b783018d6e 0xd5607a828d05c2) (w 0x185c3ac83651135 0xa8c408858b0caa 0x27a400e854d06aa 0x23442f3876b122a)) (q (w 0xdbc17787a1011e 0xb843f688830d6e 0x10e40178215051a 0x39da075c0f501d6) (w 0x3d64f4862b033a 0x37f20cec01d13b6 0x85610682070416 0xa3656181a1039d))) (q (q (w 0xb861c58391162d 0x2bac23983d51559 0x150c2a385e317ca 0x3ac10a82ef8bc2) (w 0x15942474355954e 0xbe601782f9193a 0x2aec0068d3d07f5 0x2ad407582f912c6)) (q (w 0xa2c1aa8aa71b86 0xde4338854286f3 0xde61aa837306aa 0x5a450f83271425) (w 0xd94621821b059e 0x26dc46e88fd1946 0xe6c103820b10fa 0xbe400e8379041a)))) (q (q (q (w 0x3ac01783550bc2 0x8543c582ee85f3 0x176455380eb05f2 0x178407542ef81d6) (w 0xbbc2ec808885f3 0x1764075435581d6 0xf561b7835486f3 0xfe62d68b911171)) (q (w 0xfee07585d90381 0xd241fd882105b5 0xb6e177802f07aa 0xdec19983270f6d) (w 0xcbc49343d58f62 0x86c0ea874907f7 0xfec18a44398f62 0xfee3d8821b1316))) (q (q (w 0x1a3c14b80870f41 0x22fc48582a30572 0x8cc193832f06f6 0x21e12a825b0f62) (w 0x15dc323801b0299 0x1a3c37985530ae6 0x249c48188b70d12 0x1b6c36e87390d4e)) (q (w 0xfec3648087062a 0x86c11980eb0b5a 0x1ec416782c503de 0x143200dc25504b6) (w 0x81c10183f9030e 0x21e075835505b6 0x1a5419387b912a9 0x6c1a986e705d6))))))) (q (q (q (q (q (q (w 0x203c04387a103c2 0xb0c167801d0872 0xbe448a821b13ce 0xd9444d83330f62) (w 0xbbc16d83750fd6 0x120c2d3401b86aa 0x368a043c4ab165a 0x287c37383270d2a)) (q (w 0x21c00e82cf14e6 0x46440781d10106 0x226c199801b0222 0xbe448a821b06ca) (w 0xd541ba87eb0f62 0x3ac2ec87c905de 0x22402785428037 0x70407583f90036))) (q (q (w 0x300a043c3790112 0x27f40ac41878576 0xf5c02880050052 0x150c2a389cd0192) (w 0x21c1a2895f1592 0x25dc00e401b8036 0x7be04e82a4810f 0x6c1bc82090601)) (q (w 0x8cc4c6837a8467 0x92c6fe423386f2 0x263435b8be30cb6 0x8cc1b9801b06f2) (w 0x8ce1bc801b0d6e 0x2842125ca130b45 0x6c11980eb0bb2 0x3ae2f580388037)))) (q (q (q (w 0xb2a119c01b1695 0xab40e042bb9806 0x70600d80390562 0xd4400e82c318c9) (w 0x14a438f869914e6 0x19bc27d8e3902d2 0x83c1ba838f09ba 0x17ac6a082331a76)) (q (w 0xdcc1b7801b0072 0x70464b42cb8a86 0x7041bd42cb8596 0x31943b8854285b7) (w 0xe2c1b2802f12ea 0xb6c243801b0072 0x1f4c59642db8596 0xd9401786151842))) (q (q (w 0x6c01c85e90ed6 0x70416d837b0466 0xbae08884aa85b7 0xdd42ef87eb07aa) (w 0x70400d80390596 0x161a177c2db003a 0xccc48a8a730a9a 0x177c3f5891d0bd2)) (q (w 0x8cc1ba801b0072 0xb6c00e82cf0596 0x2842165c2ef08de 0xb2c00d80390bbe) (w 0x1d7c194862885b7 0xe9c08886f91a66 0x17ac1d288d10962 0x195c200858b0ae2))))) (q (q (q (q (w 0x22e4321865d0496 0x11bc4c586e70e72 0x181424885630706 0x1d6c30086170576) (w 0x24542a682cf0dca 0x7453987ed0bd2 0x8cc098820701ea 0x37f44c6801b0072)) (q (w 0xdcc16582db06fa 0x7f207ac1c106de 0x2b5426c848507e6 0x203c1258a5f0a06) (w 0x57c0b4816111c6 0x1fac6fe85e901ea 0xb6c1be898d1172 0xdd41b9801b0072))) (q (q (w 0x6c56340f586de 0x1bdc07a87b10263 0x3d600d803906ca 0x720e0cceb0039) (w 0x177c04442338c1e 0x22607a801b0072 0xca125c3090cb2 0xac415680338556)) (q (w 0x22407a801b0072 0x325c0178c6e8577 0xb2e044801b0072 0xb2c05780ab0819) (w 0x6c01c837b1706 0x7fc54b80f51172 0x2e0c16580af0156 0xe445c880f06f6)))) (q (q (q (w 0x177c15d80f50036 0x28c2057c01b0072 0x85c10f82610702 0x20c48a891d11a2) (w 0xb342f485e50bd6 0xd4c1a882a1058a 0x1d244c9821103d6 0x226c4c481610d62)) (q (w 0xdc41b087eb17d2 0x2e0c3e4853904f2 0xe41bd895f064e 0x2bc0dc80890036) (w 0x4c448187b10d6e 0x3d401940af81ea 0xe405782ad0262 0xa02019c0890036))) (q (q (w 0x2e0c1bd82ad0496 0xcc00d80390506 0x6e09880f5042a 0x1f32019c5df124d) (w 0x2ddc00e40899806 0x3d6596801c815f 0x1e9440981db0111 0x11545ea82dc8113)) (q (w 0x4c2108c01d0263 0x2742bd4131954e 0xdc411f42158036 0x79c3d742178372) (w 0x986157895e8497 0x2c82140c08f0f1d 0x6c5fc82cf0522 0x7440af81110577)))))) (q (q (q (q (q (w 0x228a162c083039e 0x196a165c7ff013a 0x32d440942cd9536 0xb76241801c85b7) (w 0x7216fc2df0039 0x184c00e42ef8c22 0xc064b3801c85f3 0x122a176c5f905d9)) (q (w 0x6c29f43298bf2 0xd4600d853a8667 0x192a1aac62b0039 0x6c32643798036) (w 0xe0e23e801c8703 0x721d3c4810039 0x121c00e43d58912 0xfee00d866887f3))) (q (q (w 0x14f2200c01b0cc9 0x6c29b440d8036 0x11f600d86668873 0x72240c62d0039) (w 0x6c37042e785ce 0x121e545801c8907 0x1cb2244c5f91559 0x2b3400e448b8036)) (q (w 0x126659a801c891f 0x72258c01b0d25 0x17e431e450395ae 0x14de2fc8bca8a1b) (w 0x1dd229dc01b108d 0x6c327453d8036 0x154600d86bc8a7f 0x1dfa0d8c01b0361)))) (q (q (q (w 0x6c40b45538036 0x15ee00d86768af3 0x722bec01b1075 0x2b7c00e45879596) (w 0x167e00d86d88b2f 0x722d0c01b0bf9 0x17e45b645a39632 0x1756498801c8b6b)) (q (w 0x2d7a2fec5f90cc1 0x17e4428460f8bf2 0x184e5df801c8c23 0x7230acbd10039) (w 0x30ac00e4629985a 0x18b600d885e8c57 0x72182c5f90609 0x17e4331463595ea))) (q (q (w 0x18ee2fc88268c73 0x7231ec5f91711 0x17e4267461f8c3e 0x18fe00d8942899f) (w 0x72323c01b0e9d 0x319400e464b93d2 0x193e2fc8c7e8c9b 0x7207ec0fd0039)) (q (w 0x6c0724655986a 0x149e00d852681cb 0x343232bc5f91a2d 0x35c400e465b8bf2) (w 0x198600d876e8cbf 0x72331cc210039 0x6c4bf46659a6a 0x6c4c1801c8ccf))))) (q (q (q (q (w 0xf461e8801c8cd3 0x16ba28ec51d0039 0x6c4da45af8036 0x19be4e2801c8cdb) (w 0x27d2338c01b0dc5 0x6c15e46778036 0x19e600d89bc857b 0x286233dc01b16d5)) (q (w 0x6c513467d8036 0x1a4e00d8a508d0f 0x29c234bc01b14c9 0x6c53f469d8bf2) (w 0x1ade540801c8d5b 0x2af235eca230039 0x17e456246c78036 0x1b3600d88428d93))) (q (q (w 0x1f0236cc01b15b1 0x14ac00e46db8036 0x1b8600d8adc8a57 0x722e7c5f90b9d) (w 0x6c11246e392a6 0xde01b801c844b 0x72365c01b0d95 0x253c00e46e58f02)) (q (w 0x16ae2d5801c8dcf 0x269a1f2c01b07c9 0x1bfc00e46e98036 0xa3e147801c8de7) (w 0x89e00e801b044d 0xbf209fc01b027d 0x146c00e42fd8bf2 0x1562fc80548a37)))) (q (q (q (w 0x2c52317c62f0039 0x6c5d246f58036 0x17ce2fc85f28def 0x72306c60d0039) (w 0x17e468a46ff993a 0x1c3600d8bf88e0f 0x2ed238dc01b15c5 0x2f2400e472d8036)) (q (w 0x1cd600d886c8e5f 0x317a3a6c01b1651 0x6c318474f8bf2 0x6c01e4631803a) (w 0x1d6600d89dc807b 0x31723b7c9db0039 0x2c4400e47718bf2 0x1dfe488801c8eeb))) (q (q (w 0x72073c0e70039 0x6c5b147819992 0xc7600d831c8f13 0x2d3a3d7c01b12c1) (w 0x6c2ca47b78036 0xcc600d83308b2b 0x333a19cc3390039 0x1c1400e47bd8036)) (q (w 0x6ae00d81aa8e0b 0x723e0c01b159d 0x6c4a047cb9a0e 0xefe00d83be8fdb) (w 0x72328c01b0ca1 0x6c04a42238446 0x117622e801c812b 0x722f8c5f10039))))))))) (q (q (q (q (q (q (q (q (w 0xf2400e407580ea 0x14b6296801c8793 0x2eda408c01b14c5 0x112c00e48178bf2) (w 0x11d600d84748897 0x72411cd110039 0x6c04d482592de 0xa9e00d82a68137)) (q (w 0xfaa1efc3df0039 0x11cc00e43eb8036 0x11e62fc847888e7 0x130a24bc4970039) (w 0xcfc00e401b8036 0x76098801c867f 0x6c2098cc271289 0xf92261c3171316))) (q (q (w 0x209e25585f988de 0x73c05582410e7d 0x15e2055c5df191e 0x265a41dc4e716f6) (w 0x4e40af883b06ca 0x20ac2f2876713be 0x62c647818f0bd6 0xb741fe40ab8156)) (q (w 0x211663a89ba9087 0x5a427385af06a5 0x211e16784b08b5f 0x21462bd854d1af9) (w 0x225a429c3750fd1 0x32a242fc8990c7e 0x2196405880d140e 0x154434c82c91b65)))) (q (q (q (w 0x23dc38c87ee8593 0x225c702886e8e33 0xc6c5c748699132 0x224431b848a90db) (w 0x1fa40ec880c910b 0x22a61678788913b 0xecc6bf831b1375 0x79c3fc878d1177)) (q (w 0x133c25548bd83ba 0x23062ed8882917f 0x221a461c4f112b5 0x254459c48d392b6) (w 0x1e3428385130a2a 0x21e40ec81df0fae 0x141e3fc887d10e6 0x21cc2838dc31011))) (q (q (w 0x30c38a450790fa 0x128c6fc8159049a 0x141c09586070746 0x141e20c887d10e6) (w 0x26943eb81e310f1 0x144e439887d0a2a 0x1fe43c688bb0fad 0x14560ee81e703c6)) (q (w 0x1f5c0f086ef0f19 0x144c28a88790a22 0xdbc67045138f66 0x14561b98c0d06f6) (w 0x794303c54710f1 0x144c28a878d0a0e 0x144e1ba87d68a0f 0x370c43c45078a0e))))) (q (q (q (q (w 0x21cc43e87d703c6 0x14561ba85150f66 0x79445dc54310f1 0x1e341ba87d711cb) (w 0x1f5a283c5070a2a 0x26ec0e680f707b2 0x78c3d98ce919ce 0x7643fc81e50f1a)) (q (w 0x1c521ecc7d710f2 0x1fe41ecc3d9013e 0x1ecc0f2878d03b2 0xf6228ac87903c6) (w 0x78c45d43d98a86 0xf663eb83d90f66 0x1f5c1ec88e50f19 0x1fe40ec88ba87b3))) (q (q (w 0x1f5a1ecc7d707b2 0x30340ae45158a2a 0xe8a064c2b30192 0x21f443986ef173a) (w 0x239628a83d91576 0x28c4dd813519e9 0x3004546807d051a 0x151c64b845f1812)) (q (w 0x14541ec887310fa 0x11ca472cab311ca 0x21cc43e854712b6 0xf6426e85071112) (w 0x239647288870a2a 0x2a3427b845f0099 0x145422a88e4809b 0x117c15f888288bf)))) (q (q (q (w 0x78438a87b288bf 0x23963eb845f0f1a 0x1a1247ac5470a29 0x273419d812b0252) (w 0x239447a8ac90186 0x117c3c681e10f66 0x30e28a87d707b2 0x3241bd834511a5)) (q (w 0x8442a384590946 0x141c444887310fa 0x75c3c683d909ba 0x1f5c28a81d50f66) (w 0x6cc061c0c30ff2 0x33821ecc15d0193 0xf6406580c306da 0x27c05189ba87b3))) (q (q (w 0xf64062837a88bf 0xf6406480d487b3 0x5740838ce102ba 0xd0460340c98186) (w 0x30a064c0c90186 0x3260648049180e 0x2d441248ce702a9 0x77c45d40d59806)) (q (w 0x30c60380d50ff2 0x303206ac0c90f1a 0x30c06a810786e2 0xf5c083815c81ab) (w 0x3240618467020f 0x11921ecc0d50832 0x30c1ec8aa1020e 0x106443e88730192)))))) (q (q (q (q (q (w 0x337c601410781aa 0x30c1b683711802 0x2bfc0568ce687b3 0xf5c3bb87f902ae) (w 0x141c43c846d03be 0x1e341ec84190186 0x21cc43e810717c2 0x41e06a80c90186)) (q (w 0x13cc5f889c91375 0x21e40ef87f91af2 0x3243c681070a8e 0x5f434241578186) (w 0x21e40ef87f907b3 0x1e3406181070a8e 0x22fc01b44198192 0x106467381cd178a))) (q (q (w 0x21e40ef87f902ae 0x30c06a81070a8e 0x6b406ac0c90f1a 0xf640618ce7039a) (w 0x6d42a141078186 0x1fe40ef887901aa 0x3243c680c3020e 0x35616182ee8193)) (q (w 0x41e2a385fd0cd5 0x150c27e8c25006d 0x30c43e8873020e 0x256c01b41078a0e) (w 0x13745ff84fd089e 0x41c2a18547110e 0x141c444887310fa 0x22f443c41078186)))) (q (q (q (w 0x3243d980c3020e 0x32661285428187 0x113c27e860f006d 0x21f4439854317fe) (w 0xe9429b41078a8e 0xf6627e803682af 0xb740c444198a86 0x224431b80e48313)) (q (w 0x11b62218438889f 0x16a228ac1610d2d 0x80c6638b6f0096 0x1c64473404b850a) (w 0x19ae65888d88b53 0x128c0ac8afb1bf1 0xcec1a0800c8e33 0x26640ec87528eef))) (q (q (w 0x26640ef80149177 0x22fe2f18036917b 0x1f92469c2bb0e99 0x31ea472c7c303aa) (w 0x142447282f103aa 0xdd40dc83e1047e 0x239609a8a6083ab 0x23d662181690d2d)) (q (w 0x83410387e506ca 0xdcc017850706ea 0x14241c38536920f 0xe1e4838dc309f6) (w 0xe1c46e88a51b85 0x183c2a3438789f6 0x1e6c3c989a50a13 0x1422483c4fb03c2))))) (q (q (q (q (w 0xe1c4838ca309f6 0x38fc402438785e2 0xc6c4f587528a13 0x57c33349078f5a) (w 0x24460e68909859e 0x78c12081350fb2 0x32e3bc80ca922f 0x18c1b78e4b0572)) (q (w 0x245c3a9809f039e 0xdcc01785070636 0xdd41c3850903c6 0x27ac4cc491783aa) (w 0x266248fc31b0f5a 0xc6c492c8e5152e 0x1f5415d88109257 0x229c475802f0a0e))) (q (q (w 0xabc118837a8fab 0x1b462d81110faa 0x27c0e781d102be 0xbc48b831b1256) (w 0x7541ba83870a12 0x1b61ba838708e2 0x1e643df81e10fc1 0xdd41c3806d16c2)) (q (w 0xd0419d883280db 0x6bc64841d58cba 0xdec1b9836f0ce6 0x1b409581cd03aa) (w 0x7340d7815883ab 0xe3a0d7cc150256 0x6ba0f2ce4903ca 0x7920d7c06d06de)))) (q (q (q (w 0x6bc1a0833b06e6 0x6be0368c1503aa 0x24020eacac900d9 0x2e1c16285d912ca) (w 0x7541078c430582 0xdbc1b985510d9e 0x141c14582a3035e 0x29041f241d5805e)) (q (w 0x38e41c78c4302d2 0x13740ea8039095a 0x6bc27d836f06e6 0x23d41c741d580da) (w 0xdcc0ea8c031c72 0x13ec017850706de 0x7561b2806d035e 0x2cac31c8b5b039d))) (q (q (w 0x2022107c18f0c76 0x1a5a0d7c1af03aa 0x23741b28c4302c6 0x13c6e1820d0416) (w 0x328c017850709f6 0x303c553806d0dde 0x1ffa027c1af0dde 0x2400780131176)) (q (w 0x1f7c0ec88d8835f 0xb0628a889083ab 0x9542a782f70c01 0x1a2c398834f0cda) (w 0x5bc0b5821b0432 0xb3c46984b1062e 0x1d6c2a886990dbe 0x6ec34b42c58362))))))) (q (q (q (q (q (q (w 0x3c428e42c5858a 0x33a17bc6290b8e 0x1124441878d056e 0x10ac20640cf90fa) (w 0x19430380c3019e 0xe941e9887500d6 0x3f42ea86151376 0xe8c26e83dd0646)) (q (w 0x123c26b848715aa 0xb9c31582dd10e6 0x21f43b582f70b8e 0x135c1ac85c6819f) (w 0x33a15bc2dd05ee 0x3f42d589bb1a46 0x171c17382dd15aa 0x187a067c87d05ee))) (q (q (w 0xc8e17b819701fa 0xadc1918587019d 0x35630b80d4819f 0x33e0678c811105) (w 0xade55982bf1cd1 0x552191c4dd0d0d 0x1b5447b4047808e 0x6340c8899a82ab)) (q (w 0xe1e27d89b6831b 0x2b4a215c2c30edd 0x123e106876f1b4e 0x17ac480866d0071) (w 0x21f424782cf0bc6 0x2412283c895005e 0x133458b46078bbe 0x19b448085e10b7e)))) (q (q (q (w 0x94c28386070072 0x15942a88699069e 0x123c16785690736 0xd9444a802f10fa) (w 0x26dc29783750a32 0x284a266c39f0742 0xd8c3f24507868a 0x153423786468a33)) (q (w 0x213c1cd8619162e 0x35742ec8901099a 0x81c10589050bb6 0x10ac18844cd841a) (w 0x86c2a886df099a 0x81c10585db1aba 0xe4017887d041a 0x19e2215c9050bbe))) (q (q (w 0x119404785f70546 0x159c1cf839b0f36 0x14bc017887d0ad2 0x82c10385db1aba) (w 0x10842ef8861041a 0xc9c215439b920a 0x10842838bd9121a 0xd221cdc39b120a)) (q (w 0xbc10682071ad6 0xcbc215439f8736 0xe6c3e1839f14aa 0xe6e017887d0842) (w 0x232c1cfc5dd1209 0xbc247439b8736 0x2de433c442b86ca 0x1594677865488cb))))) (q (q (q (q (w 0xbc43e821b0ad6 0x64c10788ac899b 0xbb430082cf112a 0x6c43ad854d0c32) (w 0x26fc480802f10fa 0x213c48285d9073e 0x81c1cd88ed070e 0xc5a107c20d0416)) (q (w 0x123c1618193160e 0x15ac2b2820f0466 0x21f42a886df0436 0x15f2107c02f0072) (w 0xd8c23787e509ce 0x10ac2478ad3109e 0xbc1058207041a 0x18fa1c3c39f1196))) (q (q (w 0x83c46e838702ae 0x86c1d085d91202 0xbc01c887d120a 0xb3c33641579032) (w 0x23f42ed8904841f 0x24120abc157070f 0x17dc482439b8bb2 0x15a42b38b0f0886)) (q (w 0x19e4151857b0e12 0x55c625809d10fa 0x232c106820b040e 0xe860178039073e) (w 0x15bc32d87a30c01 0x83426686550b1e 0x82c2b582070aca 0x1cdc43e88ab0ab6)))) (q (q (q (w 0xea401781b10eb6 0x35ac486839f1196 0x23745a985188857 0x22541b2884f0856) (w 0x86c36583a11476 0x55c625809d10fa 0x1b3c106820b040e 0xe42a989ed0aa2)) (q (w 0x24041cf88cb005e 0x24142ef83870736 0x26b427e89b082af 0x4442928970840f) (w 0x1b2c422420b8106 0x2cc056802d0106 0x8342f38d5c841b 0x310c2f1876704ba))) (q (q (w 0x7fc10081fd06ba 0x2b40598c1b03ea 0x2ce079838b005a 0x83605089510881) (w 0x6da1c3c08b0905 0x8321cdc06500de 0x2e4c2cf420d82ae 0x9d410482ec873f)) (q (w 0x3052104c639115a 0xa9444d407f80fe 0x22f43914275901e 0x181431c8a28854b) (w 0x7d44dd872b0a9a 0xe2c016820b0ece 0x392105c0f308de 0x23cc1cf82ed89ba)))))) (q (q (q (q (q (w 0x1cfc0978969101e 0x82c220844312a2 0x15e40d889c30eb6 0xbc07981110bce) (w 0x11ec2ee85e305ba 0x82e0ab838b094a 0x23cc37881df038d 0x77c1c3439f8f42)) (q (w 0x203a1c3c79d11de 0xe862bc89c3073e 0x82c10685eb0072 0x12941c581110bba) (w 0xe7c01c420b88f6 0x10ae2bc89c30222 0x16417a80e105a9 0x167c323860515d2))) (q (q (w 0x220464480170906 0x206c43889bb0186 0x154c3a381b10eb6 0x17742f5842a85ab) (w 0x153457488a88857 0x123e3b3872b1336 0x1f1432c832f1abd 0x180c193821b0c2e)) (q (w 0x21a41678d33062e 0xa409783db0b16 0x17ac1048039091e 0x1b7c39b875b0e8e) (w 0x15440d8855305aa 0x11bc088842b12a2 0x13441ee84a501e6 0xe2c23d83ef0746)))) (q (q (q (w 0x178c10583f70bce 0xb560ab82dd005e 0xb3c12986390ff5 0x1d6c3a386050b6e) (w 0x202c0d88553140e 0x179c16a87f9101a 0xb7410583dd09a2 0x178c01780f308de)) (q (w 0xb561ba87d08417 0xf6e54e807b0c15 0x18422085dd142d 0x1ee0db807b0736) (w 0x72426382bb0c6d 0x30c03d8bdd03aa 0xaec44d439b87b6 0x70c0e485dd0186))) (q (q (w 0x270c38e839b02be 0x4442f580390af2 0x126c24f8c1108de 0xbc10584a50a6e) (w 0x6c41678c9e8393 0x1d9c395899b0a9a 0x31c36f80d28577 0xe410d81b70aa2)) (q (w 0x2942f58c57047e 0x30c03f82bb025e 0x127c608846f0222 0xffc01785e70936) (w 0x178c2528537073a 0x82c07981c90346 0x18b468d8c6880ff 0xcc42e988350ed2))))) (q (q (q (q (w 0x11042ee84430b3e 0x31e088802d025e 0x31c069c2bb1375 0x11bc0e483ff00fe) (w 0x3cc3b886111822 0x129429b849b073a 0xbc2f185e70416 0x167c0af863880ff)) (q (w 0x167c0af8208818f 0x304407981110bd6 0x68e2f1807f005e 0x6de0978363047d) (w 0x68c0db83631175 0x68e03f80f31822 0x37520c2c18500f5 0x75450a83e50bba))) (q (q (w 0x31a0c2c365030a 0x174c50a407180e2 0x11042ee8443081a 0x14ec3928a0b00e2) (w 0x1ec24180830b3e 0x68c0c2859f02be 0xe7424f849b00fe 0x11bc08885370ee2)) (q (w 0x82c252802f01e6 0xe8a038cc110bc6 0x8341f88065019a 0x2a7407540658142) (w 0xe7a03dc5791386 0x17ac01c85791386 0x3044088895100ff 0xe2c03883830bba)))) (q (q (q (w 0x19403f40a182ae 0x177460881110142 0xe2c25280710706 0xbc07980030282) (w 0x263c3cb406582ae 0x4bc4b4407f8f1e 0x44403d40a1917a 0x304403280a10416)) (q (w 0x22c075407b81e6 0xc52063c0150906 0x1e443c183171782 0x164568808b0436) (w 0x15442cf84830dbe 0x4bc2f58039070e 0x1ec1a580c7002e 0xbc07981110142))) (q (q (w 0x1c403285e71822 0x29420883fe802f 0x178c1058029005a 0xe2c00b895100ca) (w 0x1ee0ab80710706 0x57c4cd85eb0a35 0x1ec417859f0dc2 0x178c10580f30222)) (q (w 0x1c41c580651822 0x2eec1ba81bc80f7 0x306c45d8cb30466 0x34401482490282) (w 0xffc1cb84170822 0x129401780f30882 0x179c3b58c110416 0x5c4a885e300ca)))))))) (q (q (q (q (q (q (w 0x1ec03883830716 0xd8c4cd401782ae 0x1cac45d86cb04ba 0x5c041802d0ece) (w 0x30442f180f30072 0x1ec06180650bce 0x67a00bc5eb005e 0xe2c2a185470936)) (q (w 0x5e00b802982ae 0x5a032c49d1069 0x22b415d4071827a 0x179c51e85eb1376) (w 0xe2c16e83f709a2 0x4ec03880f308de 0x1bac70a407b802e 0x6c44cb87650be2))) (q (q (w 0x8cc209861715c2 0x7f40fc83ff1866 0x239451e8a2d1376 0xa4079846f0716) (w 0x1ec09d83dd00e2 0x16a444f408b802e 0x2960568b548143 0x1ec25285370116)) (q (w 0x2941ff408b802e 0x5c03d808b073a 0x394479407b8bc6 0x129422084430117) (w 0x177426c84dd0052 0x29600b80b300f6 0x6343b388a90b8d 0x3cc1c58c1b1376)))) (q (q (q (w 0x6442f5803902be 0x179c2f1876b0326 0x4ec0388017014a 0x3cc42c40a5802e) (w 0x3946118a148167 0x24e2063c8f3015a 0x18b426e85f10256 0x110c06388f301ca)) (q (w 0x129405685dd0882 0x5c01480a500f6 0x33409d80b2819b 0x346c4cb40b3802e) (w 0xa406388e51866 0x178c2e980170276 0x126c1ce87710bba 0x3cc05280b30652))) (q (q (w 0x2b410480d2814b 0x29422184410396 0x1c423785e70bc6 0x4ec03d84a50bd6) (w 0x1ee00b80f30166 0x2ada03cc079002d 0x4ec4728d0b03fa 0xffc1cb84170256)) (q (w 0xe2c21e81cf00de 0x1ec014801701e6 0x342c03d406f8bc6 0x3cc01689ab0152) (w 0x2b40148421002e 0x1bc2528441005b 0xb400b406f802e 0xb42528440805b))))) (q (q (q (q (w 0x10f426881ce805b 0xb600b806f005a 0xaec2cb895114ed 0x11bc1c58c1b1332) (w 0x179c3b580c30052 0x178c0c98aff00f2 0x1ec0168437039e 0x55c0798071002e)) (q (w 0x1144032895080df 0x1ba032c1570716 0x6aa037c0170276 0x23c44778c5b19f6) (w 0x1b3c0af88a711d6 0x126c2e940798aa2 0x28425e8cc10d3a 0x684106849d0706))) (q (q (w 0x15e438e846f0716 0x19423881e30272 0x4ec03c8b61089a 0xa407981110256) (w 0x178c2f380710186 0x10cc2f580390bba 0xb421b81cf086a 0x1be037801700f6)) (q (w 0xaec03283750381 0x28f44728d0b0402 0x4ec037817d02fe 0x1dac0168437039e) (w 0x30c2f385e30bba 0x5c014807100f6 0x5e1c5846f01e6 0x178c3b583630dc9)))) (q (q (q (w 0x18fa016c0171686 0x26ec39587670436 0x1be0ab8b2680cb 0x35fc64c86a10092) (w 0xe940168065086a 0xd42f58039094e 0x12600b8b430bc6 0x1940248c230741)) (q (w 0xe41d2843f005a 0x17ac2f184a7006a 0xbc00b8b430222 0x17740ab800f0192) (w 0x126609815c805b 0xc0a081531825 0xca401b4071805e 0x1c6038806e80f3))) (q (q (w 0x1c40ae83710eed 0x55c01780030282 0x326c128813080e3 0x238a03dc5510d9e) (w 0x15e44e1807b04ea 0xe46138111005e 0xec42cd407b86c6 0x150c234806f00f6)) (q (w 0xfcc139807280f7 0x7bc47140739936 0x203c44d88d11386 0x1ec1d180730af2) (w 0x3c08880390172 0x12b40ab836306e2 0x504084814f005a 0x6d4037802f0006)))))) (q (q (q (q (q (w 0x1bc58280710366 0xc0a0807102a2 0x1ddc024402d805e 0x55c1b8806f035a) (w 0x1c60ab8d848093 0xc0a080490059 0x61c0374049805e 0xbc00181410092)) (q (w 0x1ce0ab83a28093 0x269203dc1571345 0x55c27f40a182ae 0x2ce0ab819e814b) (w 0x4205cc15708ad 0x55c006401182ae 0x1e0ab8006801b 0x310205dc1570175))) (q (q (w 0x55c61f40c782ae 0x3460ab8458819b 0x34f2069c1571341 0x55c41b40f382ae) (w 0x1160ab80448213 0x2a32098c1570b55 0x55c5ff413d82ae 0x5460ab8460829f)) (q (w 0x370a0a9c1570d55 0x55c575418582ae 0x68e0ab8b86833f 0x2faa0d9c1571541) (w 0x55c64341b782ae 0x7260ab8bce837b 0x88a01dc1570075 0x55c68941cb82ae)))) (q (q (q (w 0x7be0ab845c83ab 0x112a104c15717cd 0x55c24b420b82ae 0x9260ab8bd48447) (w 0x72108c1570421 0x55c18c401d82ae 0x9d60ab847284e7 0x322026c1570099)) (q (w 0x55c3bb40c982ae 0xbc2ed8a9882af 0x57c3e042bb8072 0xc6651d8083039e) (w 0x1b3c01c88f10576 0xaee44885df0aa2 0x532194c5df11e5 0x36e204814b01b6))) (q (q (w 0x1fea198c76b0b8d 0x5c35f4383892a 0x1ce42bd43879686 0x177c42a821b0aee) (w 0xe141bf85db1162 0xe16088851c86ff 0x15021bfc37f116d 0xbc438439b806e)) (q (w 0xec4039437f86fe 0xe7e2908ae4873b 0xe8604981710389 0x3fe1bf811301fd) (w 0x17c21d1c0d10a81 0x15d430243db806e 0x28c0e943ef8ae2 0x265a051c1930276))))) (q (q (w 0x8a20e9c13b026a 0x1e94114c3b30636 0xfce25e848a87e3 0x70a1ffc28301e5) (w 0x1746c644098d22 0x2b02208c37f042a 0xde210fc11f043e 0xde62c685710782)) (w 0x20bc0cf10ed 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,14161666199),(13,4612231017210325721143),(14,15100682354),(20,15101223119),(22,72541379055154856727822475),(23,183),(24,1171591),(25,16644431992),(26,1720455),(27,121510666289266),(28,1425454),(29,986402131270672523),(30,76169927396920719559032864),(31,10551893420373096783894),(34,9335038906177552965786),(35,6789163011584847675527),(36,711655062921953419),(37,9150670557826466029713),(38,4564089396515205752745554817024145),(39,76472860120840854135791649),(41,53198934853679317580349574),(42,9298276019114752237646),(43,100615985537169),(50,4746653354684074017435684610555951),(54,1139532211961094177),(55,11275575435),(56,123708078530705),(57,116561924391106),(58,136903493369970),(59,13651113095330943262770),(60,8154442781860782784658),(61,139103322104002),(62,6494033124102673408139),(63,856720400505489511869548060688),(64,27808651527870649867649046),(66,86441110935733452277014553),(67,1139547609016713330),(68,74959894831216162702819361),(69,1080987062045900832),(74,1010189298781438891347935494169),(77,409868250168680467),(80,1139534415615557826),(81,986391133402833031),(82,1139532216458084546),(85,12550791327),(87,842266599142613106),(89,1013426478418354370),(92,1085491219483205826),(93,98968060395688),(96,9187559508286712832153),(97,12214255649),(99,7158147446950403104914),(100,123708951249053),(101,792726452881703052),(102,98967926202503),(103,120408737988662),(104,1013426478418247825),(105,8302030249097497796802),(106,115456573587507),(108,1121483179171127326),(109,209530010150096005081521412084636491548285924710367238),(113,2028471242300489109506482273075206),(114,53332488618016),(115,1058466873409552498),(117,1695790),(121,98967590625448),(122,10067533938),(126,14697947250),(127,15089589791725851959306),(128,102266796662930),(131,123707273224246),(132,123709085106321),(133,544757393989323757898312097932),(144,14462490561363849658374),(145,136129065463146919049809389030130734678022),(148,8301845566324644954248),(150,1058466873409265803),(152,1040451924674576498),(153,9335034388280784339082),(155,104576031414278396255363101),(156,842260551895662620),(158,1013431426891710658),(159,539804123670973299462550839318),(167,1013431425616593053),(168,1085484072456175761),(169,65893357062023359596052636),(170,9298276029017134923869),(171,101716369547403),(186,2312442310330493794906204889636891),(188,1825580289944514897476308764278790),(189,100955857835763100998164497),(193,1008926723255050264),(194,139103321997457),(195,16174620825),(196,990912327095394418),(198,8080511661237051899962),(204,9150427321111833264248),(206,76473745623115283454853234),(207,1035951624186085576),(209,139104395993282),(212,101167217713302),(213,435785119409180182841259147286),(215,1008913529519177761),(216,420),(217,132506252230813),(219,8043622683836958359708),(222,101716369547399),(224,9298276030114096889970),(225,1288047087694594070),(226,1288047087694594062),(227,1288047087694561294),(228,1085493969134788808),(229,75264155612640805295505522),(233,1134994527406342268),(234,11275575443),(242,54408008319310177917214753),(244,80273610948643),(247,72846267147480143119270002),(248,1630431714076123171),(249,8634067138824441004115),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(253,14905419600110310195234),(254,873791246241448070),(255,873793445264703622),(256,873797843311214726),(259,8302021228702559617179),(260,132506252435650),(261,76473192180276620386910322),(262,64080706301457851414093963),(263,517972784979566639),(264,123708078432370),(266,355810211233259546),(267,1008901434487611423),(271,7261870236196289693586831184224263),(272,10847144907794660253702),(273,16980582514),(274,29319845682389375690997777),(275,563012631691485213),(276,1116980129299570808),(277,37783396492987538063376410),(278,1035927981531660455),(279,856725236946700783730016108570),(280,55919534564749182701256838),(281,134155586650226),(283,891425031574011810672575840326),(286,1612345298024603689),(287,8264852999535111446559),(288,12550660243),(289,132501754986526),(290,8043600154838469697559),(291,10551893411576533925905),(292,123709756555409),(293,45944568216195854193926161),(295,63173790476715710720688274),(296,1080990366620311591),(304,136900942962833),(305,163425616307353245215308726278),(306,14905446625006609326090),(309,113810125070475),(313,75264487721597472930914498),(314,8302030243599738224754),(315,128655344099466),(320,6862837357200896548879),(326,8043618173089699971210),(327,10671513714),(329,16174833742),(334,123156577886304),(338,67705675727151245697269793),(339,1382802750310584181911351040286974821047517218),(347,6678423999797342773281),(349,8892384608998594437216),(350,3579078226246335963158),(352,67706708605181391133728797),(354,284746158488624629126218915871),(356,517972784979550255),(357,927848736225615887),(358,13208990254245236752422),(362,139098824359964),(363,282270278373146871828672757766),(364,131953946165416),(365,9150296712870456139806),(366,14698569842),(367,102816485367922),(368,15436726467),(369,8486322008206566809616),(370,11879555217),(371,102816350888050),(372,837769598330101906),(373,1720343),(374,121502545084448),(375,134154512908402),(376,15100739608),(379,1017933924792713330),(380,1099002567986659442),(382,76171514195260714602004595),(383,1139534415481421978),(384,7158178972145177116786),(385,7822122132917426733192),(386,76171514195260713998024819),(396,11142549551689152978982),(397,10671497351),(398,544999332492271641),(399,8043708259925788049435),(400,104576031409769848825667615),(401,871584749212112526213223555104),(402,1121528260960043152),(404,15033819232),(408,1053968771340189810),(409,1585320401054597152),(410,86446239720617418101612558),(411,986402128519151755),(412,124257364500594),(415,136901345615986),(424,1585320401323098144),(426,139104933027954),(436,711647911263723535),(437,932347937874485393),(444,113652235457531251960594505),(446,16980582641),(447,67),(448,1693419988130267192),(449,123155905986590),(450,14697775127),(451,1892559),(455,810742502202245148),(461,1013429776886120562),(462,1040448075846967490),(463,5111746643766533032005462230925468),(464,10551947481160811274251),(465,1013430876666085521),(467,120410819158130),(469,1468216364308684806),(470,14295490707),(473,10671595667),(475,13892837511),(477,945855989319712920),(478,9298276030114432434290),(479,19109822912281631034617071769791774734),(484,581890458266250536891381235826),(488,128107802738802),(490,120410684416114),(492,1013431426018943090),(493,1139547609553813618),(495,121510330515570),(496,711654513233231905),(498,50583642456090),(500,12175256455500821782538),(501,481935193277063238),(502,12175328519691929477130),(503,916183833466578105988018880562),(504,1116980129299365904),(505,544988887400054809),(506,1058466323049865370),(508,14161174642),(509,208915598770268),(510,8634062630277010899082),(511,12080996520),(512,208915598835820),(516,2176904969476343283734),(518,1585320401323032608),(520,7890052946971171092316472484290583),(522,130305953980587),(523,100063209275446),(524,123708883837042),(525,53199082445646305766228104),(526,16711540905),(527,878288799226003489),(534,1504246261309063182),(535,1504246261309030414),(536,1504245711217672206),(540,1585320401323098192),(541,8080606234080112173199),(551,67707889516590669115113504),(554,15101190289),(559,6715330995445109481526),(562,463902101391925262),(565,8892141388778314014750),(566,1585381974309830744),(568,8264843990136363687960),(570,436897547668365329),(571,1522266157712302098),(572,616566683415326498249984049267),(574,208915598835804),(575,16711852213),(576,136905641074802),(577,17594266599438),(579,120410080493682),(580,1135044010866016371),(581,53332488683552),(586,123157852962846),(588,9298276030116244635762),(598,11745435801),(600,30790016974870),(603,5801323809674264364125649811922976),(607,297135835857880420980431011864),(609,30239925518358),(610,8634058098081557733406),(611,1558296054712647706),(612,1558296054712582170),(613,1558295504352788506),(615,121510196109427),(617,1053963273782313099),(624,117269494288334069109948482),(628,15503441950),(633,113810125037703),(634,13318999609771288756258),(641,123709756645490),(642,8264825971883792146456),(644,8264852999535111446558),(646,9335169523761758765171),(647,10201333784),(649,139100435169308),(650,517946396431867933),(651,132506587021390),(653,579414578187675272741955616882),(654,14698070130),(657,68727262158939),(659,29319845686869884500394006),(660,12765628834750780792858),(661,1121528264047370354),(662,14295416946),(666,1139547611030405333),(668,1013393482733314071),(669,413),(670,66528238829624),(671,113652309244507546731610184),(674,1466515),(676,132503365599286),(679,194620672491619),(680,432),(681,416),(682,8634062628074497925258),(683,716158662616424472),(684,123709689544818),(700,428),(701,424),(702,481935743771099215),(703,1080985421301915744),(704,5801308950768048777645503533146144),(706,1080965076914143279),(707,124259646742642),(708,107214598815896),(712,1621353597059530792),(713,1621361843598065704),(714,76170591758938245439946782),(716,5534437603311664840718),(718,774711505421729808),(719,17594266632214),(720,940939013525403965817992208413),(721,136904366006386),(722,67706487500997273770532895),(723,8043618173089700036754),(727,940939013525403961419945697309),(730,127008224387187),(732,94909310753744476157894682),(734,6715326495144419672203),(737,9150593952648576835612),(739,124259512238194),(740,9298212975317508284491),(741,7600878292668978028559),(742,12987052816778656350240),(743,9335169526510470668403),(744,9187564039927443767453),(746,14698463346),(747,138554573168844),(759,124258908258418),(760,139104932823154),(761,1121520016233529459),(762,67707889381477186628796509),(764,116004651491354),(765,1228871),(766,1135044009322422387),(772,1116992774958547096),(773,86446239720617418101612566),(774,1139547610090717298),(775,119860794826867),(776,119860660609139),(777,113812943560818),(782,549957784193497929607120731413282958934050),(784,13651153627726985224245),(787,13724936101522781667380),(789,124259512262770),(790,53332220182560),(791,1139547606802047090),(792,126037084298727963754733594),(793,1080966725577695366),(794,1121520564580032626),(796,6899902032168378056819),(797,6899902034917157068915),(798,138554908508275),(799,517972787932479526),(800,1135043461982617780),(803,63779392733266),(804,708174244735740890132368449568),(805,1139547610090455154),(806,1098984973653106802),(807,9297807598024261525520),(808,436899746691670033),(810,134155586986098),(811,1135039055613829235),(815,138555109695602),(816,68727262249052),(817,8338874179505261527154),(818,120407999996018),(819,3959832602),(820,6567603902872359231514),(821,8265123215508995792923),(822,58827831918639),(823,139104932528242),(824,3959832618),(825,1008905284121591904),(826,7158178969948368552070),(827,26391433527334),(828,463901001410535438),(829,355810211233259542),(830,355801964828868625),(831,14351864145614343323654),(832,13651153631026661179442),(833,14499438098204019736582),(834,10671571097),(835,871584748658467005220858331168),(836,14315123789751604543522),(837,14942159955973048975366),(838,15089733908562725388294),(839,2028404386284037923462673126735878),(841,106394622792095407274688544),(842,3481903),(843,63225878470682),(844,3547451),(845,1859759),(850,3449113),(851,3514649),(852,126457931768014),(854,8043483010116975058958),(855,3383583),(858,76171477058551796005568664),(859,8486488675487908905074),(860,3547423),(861,708167596529302768272017711126),(862,1135030814645649522),(866,120407194837127),(867,7140032177226632345236223594078240),(868,916151800548483178192161366066),(869,463901001343385614),(870,66527433523256),(871,3547439),(873,13355924648406880313355),(876,510087517066062468189822115862),(877,8855139800491848597592),(879,3547447),(880,409860003831472150),(881,124255217016946),(883,120960977551474),(884,70730204155700334916419614),(885,13872496542762679066649),(886,80273610948709),(887,15101141137),(889,107214867447922),(890,12986944727088460570656),(891,747786514375157185341655736334),(892,14942313105852063088706),(893,15052993570294320398402),(895,16711590002),(896,1630361895557636173),(898,9335174021861546049650),(899,1135041810433212531),(900,3481935),(901,3514703),(902,517946396431958042),(903,3187027),(906,10671562894),(907,3383643),(908,66801010747487710352638086),(909,409845160357371918),(910,3514715),(912,117581687070618017579352148),(913,711649014735487006),(915,2892057),(916,3514721),(917,1035908187906162790),(918,58830449360938),(919,132503701987442),(922,2028481148238286038349670804348957),(923,3449191),(924,3481959),(926,878300895263424657),(927,131951194357894),(930,927837190414786698),(931,3416427),(932,16926990787607296603275286),(934,17044175241230),(935,9187460449436949430387),(936,9187564039927443865800),(937,702641815480746012),(938,563016481593032760),(939,1135009373095297180),(940,63779392602162),(941,3449203),(942,113810125045895),(944,1116972981198831736),(947,1053922586415644778),(949,15705358563),(954,1121520566325100658),(956,11812544649),(957,10551803340134145040406),(958,563003285842886688),(959,1139547609687761010),(960,995408780903792754),(964,481917599077490714),(965,16980386011),(970,827020116169976890161529176111),(982,120407194738827),(983,409860003831472142),(984,1966134),(987,8276094665860160089353458796740640),(988,1507377),(990,3800385095994014294027),(992,58827831894042),(997,74961555222845776997793906),(1001,102266997989527),(1014,70730425516595134570651674),(1018,14094327955),(1019,1843293),(1022,16711999657),(1032,247607957310063220878708228110),(1035,950359589014364275),(1038,69518621698681120282239015),(1040,1507501),(1041,1022437525694963826),(1042,120406120915058),(1043,82469546844186),(1045,927821796849270862),(1047,981864992377716826),(1050,1121530463741853896),(1053,4612167953620597448730),(1055,1080987619453108368),(1057,8634062628074497851506),(1059,517946396499173398),(1061,128654538793098),(1063,1135006073687965820),(1064,517973337956999210),(1065,139103925256220),(1067,113810125013137),(1069,8265127720761850642528),(1070,623994323613861535828511416337),(1071,70730646787462470421659686),(1073,13208413748962376736809),(1074,7342811701979354568379362254905374),(1075,86321931640968),(1076,7261682063565781206096727329161263),(1077,856730678146176996341057290266),(1078,8264857503684092895328),(1090,67707889516590669651984416),(1102,8633787881006215995425),(1108,4243233054552609906714),(1110,8633918497494601515146),(1111,8634062628076712738963),(1119,129207449108594),(1120,15503638582),(1121,563016481593106461),(1129,34758794277445106609111062),(1155,986375740038717468),(1156,85219869155383),(1160,716154811841994807),(1167,1008926723725729888),(1170,1008893736967520352),(1179,8043618171440365453455),(1180,1117024664016846937),(1181,8264979067335235330075),(1182,8486484160886587252763),(1183,9298140911124588765262),(1186,91282754872004453815599118),(1187,10551947467966604615705),(1188,72538648572195291275821096),(1195,1080983767806124125),(1196,1080977163420950543),(1197,68727597850716),(1198,1080977169931051089),(1199,16711549081),(1201,2039977),(1204,1008893188151312417),(1205,1135043461982617785),(1208,85222285762590),(1209,10551974489564368805902),(1212,102816753590396),(1214,1135044011469906035),(1216,86871955701790),(1218,1080977170870165519),(1219,16175079625),(1220,10551803352778528759833),(1221,3449143),(1223,12765561280206010277919),(1224,12987052816778924785689),(1225,3416379),(1227,1134987379708313724),(1228,1008886590141939808),(1229,837749804301860922),(1230,6862904954082770862138),(1231,1135009373028253852),(1236,544988887132012576),(1244,2547999),(1245,819735405792378934),(1247,1053962723153666195),(1248,3416445),(1249,3514655),(1253,113812004135051),(1255,56523997397979358288265270),(1256,14315123807345938333762),(1258,96217939001483),(1259,87421510426771),(1260,102815008759955),(1263,842260551895662682),(1264,1597590),(1269,14698143891),(1270,3416411),(1273,23879015370789649801011222),(1278,14832279698),(1279,954862087452139666),(1281,37782879876059936313393181),(1282,12349505681),(1283,8633787858466026315806),(1285,8265123215508995563547),(1290,1135030266030686301),(1294,7637699726526800527495),(1296,8486484158686758821927),(1298,8634062628076712550547),(1303,10551947470165694996502),(1305,2170465435547780508135207559380998),(1307,9298275992726473170974),(1308,3416435),(1309,11142315338119445266446),(1310,873796744672108682),(1311,15772418144),(1314,7748434236364347834515),(1316,2089335797133173826439968242941962),(1317,15503835214),(1318,990912328639144095),(1319,11437445227251558113302),(1321,1072112596985051201050039861270),(1323,13208332681418425950255),(1324,10551749296388726538257),(1325,113810125013127),(1326,14020088509751603503133),(1331,3481963),(1332,11437499272096421175334),(1333,12765709902292852490266),(1334,94018915745931),(1335,29922832695026112912244742),(1337,1414193508872806426),(1339,47153494062834282639663137),(1340,9298280529867581235350),(1341,10551893412126692392977),(1342,14698438810),(1346,9298086821201158496334),(1348,13893181590),(1351,11208409223),(1352,1008903084829810784),(1353,120407194755214),(1356,8486511180284925698087),(1361,1035935120370294823),(1362,1302663),(1363,195),(1364,87421510361227),(1365,15101214927),(1368,12987070831177165439005),(1370,131953543463056),(1372,62871522033746114272919691),(1373,1843405),(1379,1974318),(1380,15100879001),(1384,6715398548333900587023),(1386,120410617782426),(1389,563003285641101341),(1392,563003285842837578),(1394,8634067138824709456076),(1398,101715027345545),(1404,16175079569),(1407,120407194837134),(1408,12987052816778052313120),(1410,12349415569),(1411,10671570967),(1414,1008905832937685025),(1417,1711436585662947419),(1419,126457931743432),(1421,515044718053547159299254501514),(1422,1441849),(1423,10551803340134145040398),(1432,247607957310063223079140941863),(1433,12765561280205473407005),(1435,1085495067505197165),(1437,986403780672577675),(1443,10671538315),(1445,1925166),(1446,10551893412126692425745),(1448,990879339733221515),(1449,104576695564619044209549341),(1456,702645114417979425),(1458,981886983818403975),(1463,114360820310152),(1464,12322906976431257542670),(1465,62266321312731443424788495),(1466,9150638968851158327395),(1470,679959),(1472,16980385949),(1474,1666466566462398514),(1478,1080965077316993168),(1482,1228883),(1483,16711614581),(1484,11745345566),(1485,12765709898993713274909),(1487,10551749296938616569873),(1488,1080987619452698768),(1489,14094033031),(1491,1765467133854670854),(1492,12987070831177367224352),(1493,15503450247),(1495,680007),(1496,901329760961706433388141428779),(1497,14094164121),(1500,34458075586179676921987090),(1501,16712007833),(1502,12765583798203610259485),(1505,16712081577),(1510,8892141386029535010846),(1513,1711436585998639196),(1515,127007687123079),(1516,16174743697),(1517,563003285104230429),(1518,8043618172539943247899),(1522,126458669998286),(1524,1080950782457741345),(1526,1950089428668301334),(1527,1080983769818849307),(1529,74960116147105199498666038),(1530,1058448728716075162),(1531,10671472775),(1533,123615100291544634567647238),(1534,122407096840658888262115334),(1536,819754099772031030),(1537,11812544665),(1538,11342651537),(1539,100066833702966),(1541,9150269686871960772624),(1543,1013431425616298014),(1544,13892829214),(1546,1008893188419747873),(1547,13892763783),(1549,873796744135131270),(1550,13651113095330338922551),(1551,70730240837512706336538730),(1553,87421711663243),(1555,927828394320977935),(1559,9298167906338033598497),(1561,981872140075745370),(1563,7600896314770914394139),(1564,1080966175754780699),(1569,837768498281513018),(1570,986391134678106271),(1571,96217938993287),(1573,810742502202261534),(1575,120409812025491),(1576,1008900885806555232),(1577,10067452039),(1578,12322780866295170981919),(1580,1135026963334570077),(1581,8264857502583775559738),(1584,8486484144393913065499),(1585,10403102867),(1587,9150287705671201398812),(1589,9298167939323516395550),(1590,1302675),(1592,1080987069696835665),(1593,12349448337),(1595,102815814115470),(1598,1121520016502046865),(1600,1974499),(1601,12349464721),(1602,1135030815786959004),(1604,8634112154473641828406),(1606,828755250840281223),(1607,11745353863),(1608,6789199049178161004692),(1609,1135028616763613340),(1610,1135030815786868892),(1611,16711549097),(1617,1139534415615557660),(1620,13355929156955920621615),(1621,9298140884736309698590),(1627,8043618185727237677083),(1631,1080981022584717456),(1635,8892267489019131265169),(1637,15101141129),(1640,92369581219870),(1642,8892344068353730928655),(1644,563013732344275036),(1645,8634112156672665083962),(1649,15101288605),(1650,7600878300365559554063),(1652,87421443252359),(1657,7600761199081552486428),(1659,66194555391158202903085084),(1660,136903225057464),(1662,9335174031760170967212),(1663,1116991675178483832),(1664,1116980128896860280),(1665,13355924648408021327914),(1668,10671562779),(1669,5866744738157469376545),(1671,124806650757288),(1676,6862977012776253407290),(1677,563003285842821152),(1678,9150404784419448447030),(1681,1058466323049701515),(1684,900821090208653446),(1689,11437499272096421175318),(1692,810742502202212376),(1693,1053941280395296874),(1696,927840490828922958),(1697,8486430115490425069607),(1710,1035926881885814886),(1711,9150620988537844391975),(1712,13651108582381641228307),(1716,10671571079),(1718,8634112112688173015079),(1724,87421711753363),(1725,96217939001489),(1727,87421711687819),(1728,1522279352187379730),(1729,117570471193471488694116358),(1734,117570471175457090184601610),(1736,123323642009937538569273382),(1738,11437526291494759424041),(1739,6288294709540321106910483858055195),(1746,122406174417886809864421391),(1748,16712106137),(1753,1414189110826254383),(1758,86441553765684210439553055),(1764,8043708210992957235217),(1769,9298140877039728304144),(1770,1080983767805583387),(1772,123314123386407213708361757),(1773,128651182932074),(1780,136905372786872),(1788,995412625906122888),(1790,131953476337832),(1791,9298212975316300472413),(1793,6862891410292029530143),(1794,108203104088588605979025455),(1799,16980402344),(1810,7600896314764337471503),(1816,6862891436128740794384),(1820,981883686357368922),(1823,711654513232846881),(1825,9150566947541339070491),(1826,9150422813660022513722),(1828,810742502202146832),(1829,54408008319310178454085665),(1830,9298275989428407902297),(1835,16711491729),(1842,76170370100764090078830625),(1844,1080949682677227553),(1846,927838841628008529),(1849,119858043002970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1432215c76b05ed 0x17c46ff4415882a 0x185c119443389ba 0xe846c684e0886f) (w 0x18b424589c3088e 0xfaa21ec37f0af2 0xdfc29884e10782 0x1a0c2238ba68783)) (q (w 0x1c2c08f842d0862 0xfae1bf85790906 0xc4e18989b90385 0x1faa218c3651251) (w 0x9340ac444786c6 0x1cfa126c10510ce 0x226a225c195032e 0xbc44181951212))) (q (q (w 0x113407780f4889b 0x23cc12487a081df 0x1fac40781d903ae 0x203c4f98b4a81eb) (w 0x3d40ee857e889b 0xff41d2844d101e 0x1cc30984a711a2 0x3c43e482ef0942)) (q (w 0x14740888135024a 0xf7456a800b0026 0xf5407784d709b6 0xb3c336889a87ab) (w 0xf5401c802f1106 0x3bc24283f5123a 0x22b2226c5eb1136 0xfd42f5800b0a8a)))) (q (q (q (w 0xfd624280ef089a 0x234440782eb0cf5 0x276408742eb87ea 0x3ec18384a3036a) (w 0x3bc1758135149a 0x1e8456a804c81f7 0x39a40f08a4d11e6 0xd8c6fe87eb01ea)) (q (w 0x1363e4835f06c2 0x1344ec836301e9 0x136077801301f6 0x13401c8bf507f9) (w 0x121407783f50016 0x153448e404d8a8a 0xd0419d8dfc81f7 0x19246418038821f))) (q (q (w 0xc9c03888f303ba 0x91c25887eb0f42 0x203c3e481191312 0x220c16785791386) (w 0x41461c8666836b 0x220c16781b5148a 0x23440778013005e 0xf54026889b07ea)) (q (w 0x1364f584850a8a 0x2eca077c0b7039d 0xd42082c9d701ee 0x1c20dac9571cd2) (w 0x332c02842eb8026 0xbac0928867049a 0x19f44684051800a 0x220c29c80130192))))) (q (q (q (q (w 0x1f243d081db005e 0x1c4636880f00a2 0x37542cf40518026 0x134636880f00a2) (w 0x203c4c2874c849b 0xbac5a5891c85d7 0x24a422a88d11076 0x9340eb87a1030a)) (q (w 0x37543f588e30026 0x134636880f00a2 0x4440848546849b 0x23438d4307849a) (w 0x234418387a103ae 0x13402887eb11c6 0x209a183cc6d101e 0x444471892909ce))) (q (q (w 0x1446ea87eb00f6 0x9340098307009a 0x119a028cc6d101e 0x33e424080d10166) (w 0xd146d485471576 0xf8c5d88d0281a3 0x14424588f2849b 0xfd61ba8928860f)) (q (w 0x238c183895709c6 0xc1e02888f3009a 0xdc40ea810f1609 0x7643e487a10fd6) (w 0x203c18381dd03be 0x43e02888f318da 0x24e4183c1250955 0x43e1fc8051021e)))) (q (q (q (w 0x2ee44f684030991 0x70c04085270d62 0x77425a84bb09c6 0x49404387c91252) (w 0x35c255811101e2 0x31b440788e31206 0x1341fc805111e6 0x2ea41fa4081821e)) (q (w 0xaf435787eb0e4a 0x21e0ee81190386 0x20404383070f91 0x238c017888307f2) (w 0x23cc636880f009a 0xdfc519408180a2 0x61bf8000810f 0x1a3206bc37f0d15))) (q (q (w 0xdfc37c40f186fe 0xaf61bf89d0821f 0x19fa1fac37f0df5 0xdfc34143f986fe) (w 0x11361bf8bfc8807 0x98a228c37f17f5 0xdfc524426386fe 0x11661bf8da488af)) (q (w 0x1a3a22ec37f1b19 0xdfc6c1446186fe 0x11ce1bf8b3088d3 0x5e2240c37f1bb1) (w 0xdfc16b417986fe 0x123e1bf84be85af 0x1eda24bc37f0e69 0xdfc0d5449d86fe)))))) (q (q (q (q (q (w 0xefe1bf83be8357 0x204204ac37f0129 0xdfc153449f86fe 0x128e1bf84e0854f) (w 0xb12091c37f0245 0xdfc06d42c586fe 0xdfe5f6855081b7 0x1296441803904a2)) (q (w 0x249c37f87fd05b1 0x2c1c25842d9865e 0xbc44182d90c66 0x12ee1b18dd485b3) (w 0xbac33d80f51ba9 0x234445c85e90072 0x14740168111101e 0xb9c1dc81f70896))) (q (q (w 0xe2016c3b51172 0xf8c62a80f58bd2 0x15e4385802d11c6 0x247440788d1074a) (w 0xee416c402d876a 0xed434287c8876b 0xee42f0802d0c66 0xb643e4402d8586)) (q (w 0xc16186330d0a 0x1994016835c85b3 0xb616e84a70896 0xe42a181d90651) (w 0xdc6ea82eb0b3e 0x1243f58387005a 0xb6088880f0016 0x1cfc02684bb0101)))) (q (q (q (w 0xb6407802d009b 0x206225866506b9 0xd9449486310aa5 0x1fac04088e31baa) (w 0x203c026800b0092 0xc9c50287a08103 0x37542cf84b103ae 0x12416182df0fd6)) (q (w 0x6e402680810016 0xbae088802f1106 0x154419387b914a5 0xbc44184a504a2) (w 0x29b41ae43878072 0x31b439f863305b2 0xe1e055838685b3 0xe1a1dac06b039d))) (q (q (w 0xb66088863305b2 0x2f942908ac91bf9 0x5041b2836107ee 0x112c59d84d715aa) (w 0xb7c173804905ba 0xb4040804d05d6 0xb601782d9101e 0x151c2a1843504e9)) (q (w 0x255c1f2404d895e 0xd8c5ca88e31baa 0x22e4026c04d11e6 0x111a040c02d0a3a) (w 0x73440742d9928e 0x203a016c02d0102 0xb601686330102 0x14001819b01fa))))) (q (q (q (q (w 0x2061b181b9005a 0x10c20cdc9390369 0x2e8c23783e509ce 0x1fac09d815f03a2) (w 0x203c0c988e306c6 0x203a040c02d0102 0x22e4342812f009a 0x203a026c02d0102)) (q (w 0x15e44e18d6905b2 0x220c471804d0f92 0x3f4040802d005e 0x354258402d805a) (w 0xbc603404d8a7a 0x3560dc823e8103 0x1220dac1b917b9 0x35428440498016))) (q (q (w 0x8fe017810081ab 0x9ca16cc02f0c71 0x17442a1427388a6 0xb9e0ec849685bf) (w 0x1b620f7c45303dd 0xbc35a42eb8372 0x4fe1a5813e870f 0x226a1dcca890279)) (q (w 0x11401d87a110ba 0x22c2218441075e 0xcdc24d85eb0072 0x136426e84db002e) (w 0x245201dc3f70bba 0x195c493404581f6 0x3ec53c830481f7 0x5c26c849b0bba)))) (q (q (q (w 0xd941fb84db0bce 0x178c01d80450c8e 0x136c2f3846f0bba 0xfdc26d82dd07ee) (w 0x23cc0ef880e8077 0xcdc2ee803b0f42 0xee41fb84db002e 0xfdc26d84d9002e)) (q (w 0x256c493403b801e 0x29417e84dd1252 0x17741fb84d90bce 0xebc10640a5801e) (w 0xfdc00780a50732 0xee1fb84870076 0x12ba052c0d30a8d 0x136c00b803b087e))) (q (q (w 0x18fc3ce403b87ee 0x1e3a069c79f05c6 0x2e7c568879f1152 0xe42bc89c3038a) (w 0x65c2f1842a81f7 0x16e20efc02f0076 0x65c2a8869902be 0xe42f1802f0076)) (q (w 0x22a444d420d8bd6 0xb8c34b889885c7 0xe40af81df041a 0x65c2f185dd0bd6) (w 0x135a01dc5e70076 0xce417b41df85ba 0xb8e2fd842e841b 0x340c2d8827d04c5))))))) (q (q (q (q (q (q (w 0x2942a1426387c6 0xcde1f386d284fb 0x249a125c24b0029 0x79c1978c0b17b2) (w 0x2cdc1fd43af864e 0xfe434443b98886 0x10c61b8859c87ef 0x27820aec34702b9)) (q (w 0x10d618b83478222 0x212a21fc02f10e5 0x10d2220c5e10bd2 0x10d60d8898b0436) (w 0x7e41c583570bdd 0x10a4149444783ea 0x1942a685b71172 0x1cac2bd8a670ece))) (q (q (w 0x178c63b82ca8527 0xc2c36580830526 0xe4220872b04a6 0x7d421f81f5088e) (w 0xa4c2ef873e8527 0xa4c2f282768527 0xb2e01786f284ef 0xbc4dd82cf0869)) (q (w 0x266c13b80390596 0x110439581f50526 0x81e1038a7c84ef 0xe84580845d0945) (w 0x213448789c30e52 0x3c404a429389c6 0x45c089881b10f6 0x270c1d0867b010a)))) (q (q (q (w 0x5b407841138af2 0x3fc241859f0132 0xe8440d887b012a 0x39207fc5791386) (w 0x1c2c222842d080a 0x100c09041178af2 0xaf4259848a8243 0x10f425982bc8597)) (q (w 0x15e44e183a108ba 0x1016167822a8617 0x204a21ace030ff5 0x260221fc7cd03ba) (w 0xcbc71f81dd0eaa 0xbba220c02f0186 0x203a1ddc2dd0776 0xbc1dd444783ba))) (q (q (w 0x31ac1dc89908777 0x1db430b858b0776 0xc7436684470e4a 0x260466882b90a76) (w 0xb6c197844106ea 0x14bc4b48e3f087e 0xb6e01780c303ba 0x4041dccc810381)) (q (w 0xeee01783b306da 0x2d8421fc2bf070d 0x86c18843bb8776 0x7043f382c3075e) (w 0x1dac01c83630e5e 0x17641dd85db0156 0x154436f82db03c6 0x1b6a1d7c02f0186))))) (q (q (q (q (w 0xeee2978c67142a 0x25746bf831b0e7d 0x20ba21cc3b30872 0x35fc18d899709c6) (w 0xfc2220c3b31ba6 0xeec2208439097a 0xb6c0f181e7075e 0x7e21d7c53b0e4a)) (q (w 0xd8c26d82f700d6 0xbc0c08aff0d8a 0x33da1ddc9eb05ba 0x27ac1dd8b610636) (w 0xebe16d81e3075e 0x73c01c815f0355 0x169c04f864d0222 0x1f8c3ed8753047e))) (q (q (w 0xae41b2828f0fb2 0xdbc18e8e4b0c2e 0x1fbc18d8373120e 0x30c0f18b6118ce) (w 0xdd416d83af005e 0x12f418e41ab875e 0xfc63d2864f075f 0x265c25e86190639)) (q (w 0xfc418d8d7f0452 0xbc06183b306ea 0xfc60d582db03ce 0x34cc21cc1111221) (w 0x1fc436f83650fb2 0x1fbc19787550aa2 0xb6c0d583f118ce 0x6ae01780c303c6)))) (q (q (q (w 0x15443f386df149d 0x4442f580390bce 0x2d843f78857065e 0x30c0f1852f01aa) (w 0x13216dc1ab005e 0x5c25e832f108e 0x215c114899b0222 0x9ac1d9836b0636)) (q (w 0x546858a5a809b 0x79c1d9826b009a 0x3042026c02f0186 0x6ac16d804d03ba) (w 0x29a40a28316809b 0x36471f4145859e 0xd7c72540d992d2 0x6ae72b87d906c2))) (q (q (w 0xdb41b883631885 0x13472b81e30356 0x84c13f84608357 0xfec18a82950432) (w 0x1b3c36f8177069a 0x1544258849f0eda 0x20bc22081778a76 0xdec19388470776)) (q (w 0xe41ba899705ca 0x73c6bd81110106 0xecc6bf86ed039a 0x1a5c2f742298636) (w 0xbc06183e508de 0xa541ba8440852b 0x8a40af8181105e 0xdc46bf80bb1a1e)))))) (q (q (q (q (q (w 0xbc061836d0766 0x6ac72b831b03ce 0x11b45b74295809a 0x4d40bb8aed028e) (w 0x20c05387530072 0x1f43f88a15064e 0xacc1b9837b00a6 0xadc392838f050e)) (q (w 0x14bc01780c30a76 0x1340d58e570636 0x78c48387df0fc6 0x308c6854177852a) (w 0x2f0c72441ab83a2 0x258c21841e386e2 0x1340bb8b61050f 0x86c0a2417783ce))) (q (q (w 0x5dc06c41e78dbe 0x13629781dd009a 0x36601782c50185 0x1341b185050f69) (w 0x5de29789691c7e 0xa56297847116c1 0xdd43e78e6512b5 0x258c03742b78f9a)) (q (w 0x60c15b80310496 0x155c0d583b30a5e 0xade0bb804d052a 0x2c613580b10495) (w 0x19c5a8810b094d 0x10bc12583a500c2 0x11242bc870b0062 0xadc05887bb006e)))) (q (q (q (w 0x155c3c181ab0106 0x60c0bb82950766 0x21b2026c52f009a 0xaec47940618766) (w 0xd8c0268a3f0163 0x316c55489988217 0x5de18d834b0482 0x1f8427386970cd1)) (q (w 0x60e448866b11b2 0x19cc0c1836f11f1 0x14a0c1c2b90566 0x18c08081830196) (w 0x30c005809f039e 0x5dc48f831b005e 0x42c3f081e10f32 0xc6c492804d0a1e))) (q (q (w 0x42c3f081e10f32 0x318a029c04d0a1e 0x6e414681a112e2 0x1cac0f385508197) (w 0xbdc45487670bc2 0x30c4f5818d03f2 0x1a5c20c410b82be 0x42c065899d08aa)) (q (w 0x143c01780c302be 0x32e18d8053009a 0x1cf2054c0a90ab1 0xdb41bd807106e2) (w 0x12c40b483270ea6 0x30cc05482cf0d2e 0x4d418d899b0222 0x1d8406285f28153))))) (q (q (q (q (w 0x12c4193832f06f6 0x266c05482f7059e 0x73c088813503f2 0xbc06180cb039a) (w 0xc6c029804d0a1e 0x31653e8a3c8153 0x32e0c98c45039a 0xe541b283631909)) (q (w 0xd740e680cb147a 0x42e18d824104ee 0x1d9c23785e1162d 0x20ac273883b07ca) (w 0xd944cb8455192a 0x90413b80cb105e 0x42c09c817f02be 0x2a602980a90636))) (q (q (w 0x150c01b86971135 0x18c64a8ab908c6 0x61422a815f031e 0x3c6bf87ad1552) (w 0x14c01780c30152 0x1e3c0f087d880c7 0xf7c05985468153 0x2a434b8543006e)) (q (w 0x30c0af817d0322 0x18c026850f005e 0x14c005823f001e 0x14c3c085428017) (w 0x2c0e7806b015a 0x1e5c1048324815b 0x12c40b483271816 0x2a405682cf0d2e)))) (q (q (q (w 0xbc06181a503c2 0x18c145804d0a1e 0x2c0e68111001e 0xa1c605410b80a6) (w 0x1f9c6f48b8c826b 0x5143f7821b12c6 0x12c436f8327065e 0xa2c05482cf0aa2)) (q (w 0x2452054c02f0186 0x53a0a2c9450436 0x151c0b4c4fd0c1e 0x42c05680a90a86) (w 0x3c031804d0a1e 0x2c02981cd0222 0x1e840f087ea8017 0x13428785dd0153))) (q (q (w 0x256c3d240ad80c6 0x2d946b4410b8f4e 0x2a4104828d016e 0x14c026850f015a) (w 0x2b600580630516 0x2b43c981e10fb5 0x2b6031804d0a1e 0x12a40e9895b1a01)) (q (w 0x2e403c83cf08f2 0x142c0a783d909fa 0x150c2a38b8109ba 0x2b41d98aa70192) (w 0x2e03180530016 0x1e63d381e10fe1 0x18c00583630151 0x32a054c04d0a1e)))))))) (q (q (q (q (q (q (q (w 0x2b60c98d6904ee 0x1a403582d90f01 0x73c2a180ad0076 0x1e2034c2410326) (w 0xdc26e836312b6 0x3c4e581a30a86 0x35a4077406b80d2 0x2e61458744815b)) (q (w 0x4ec00a81e10271 0xa2c05680b903a2 0x2a403585dd0482 0x2c031804d0a1e) (w 0x7843d2401580a6 0x1d44233406b8fde 0x151c1b282731926 0x143c03585431576))) (q (q (w 0x2c0348063009a 0x2c1b1801500a6 0x5a41ec400b954e 0x3242a180158a8e) (w 0x17f43a8847880c7 0x1a44ad806a80d3 0x18c13a806d00f2 0x151c026850f154e)) (q (w 0x17ac029854309ba 0x8c2035c00b0072 0x1c40c287570506 0xc6c64182af014e) (w 0xe40558aa700d6 0x2e01780530016 0x115437785e9033d 0x2842a140538a86)))) (q (q (q (w 0x1ffc0ed879280d7 0x12c416183bc80db 0x1e3c1bd869b108e 0xd8c1ba82ad192e) (w 0x76c08c81350862 0x134287802f0186 0x1e6005805307c2 0x10643aa8147108d)) (q (w 0x325c1bd8089064e 0x260466887fb055a 0x1b4064807906c6 0xbc061805307c2) (w 0xca4005804d0a1e 0x1345484079809a 0xb0c1dc88f28113 0xdd444888470cda))) (q (q (w 0xe4193834306c6 0x81428788050232 0xbc061837b11e2 0x22403c800b009a) (w 0x29e22c81fa8113 0xdfa054ca990985 0xc9c01785e11532 0x201408c808906f6)) (q (w 0x134287802f0186 0x1e603c80390016 0x1e4044caa700e1 0xbc2c4807080f3) (w 0x1e415c82b318a2 0x67a03cc00b009a 0x303a056c5430dde 0x2fa205cc5430dde))))) (q (q (q (q (w 0x2c03c80d515f2 0x1b4064801480f3 0x25a41f0804d0a1e 0x1bf200ac00b00f2) (w 0x542a1404d8806 0x2e005807912d2 0x560a7860f07b1 0x1e82036caa700c5)) (q (w 0x324c60787eb03ae 0x1e60368543009e 0x2052065c1d70215 0x1fac065881312b6) (w 0x151c03c80a500d2 0x150c027841f09ba 0x176c0cf404f80da 0x150c02785dd130e))) (q (q (w 0x9d40148aaa809f 0x13c014c5470a86 0x6da027c06d083e 0x1d3203cc24906c2) (w 0x6d407a88d31c4a 0x7405c8ac900f2 0x44422a819f0492 0x1bbc2a385430212)) (q (w 0x2c0278aa7003b 0x13c044802f0186 0x1e6602800a809f 0x2261b68371109d) (w 0xa72052c07906ea 0x13c0528e7309c6 0x1d5467f40a580f2 0x14cc1bd8327068a)))) (q (q (q (w 0x224687867305ee 0x2941ba836d06e2 0x1e4027800b005e 0x1b7c58e8d32814b) (w 0x2f4c11587730376 0xbdc167895f19fe 0x33440448d0f1886 0x2c1ba836d06e2)) (q (w 0x29403c802f0186 0x17e420285ee8197 0xdec687834519fe 0x2c4a06acc4302e6) (w 0x1a643b68a73086e 0x343c4c7871f0e2e 0x222077cc4302e6 0x754739810101aa))) (q (q (w 0xdd41b6837119a2 0xbc06180a50196 0x2961b180790016 0xbc06182c505ed) (w 0x340f48d0f1886 0x17ba065c0070022 0x36407780d588de 0x32c0f48e3909c6)) (q (w 0x310c68780070ce6 0x1bc0ea81010112 0xd8c1ba836d19a2 0x29415782b30072) (w 0x13c01780c300f2 0x312c0ec86728113 0x320440740a5871e 0x10d4113880305ee)))))) (q (q (q (q (q (w 0xd8461788c30fa2 0xd14052881306e6 0x2014005802f0682 0x32e04487d1009e) (w 0xbbc08081250a39 0x200c23e82dd0c2e 0x36629d82270eda 0x312a077c0cb18e5)) (q (w 0x32e06580ef160a 0x13c04480790149 0x3be44e88f080f3 0x10d4167866d158d) (w 0x1f82080c02f0186 0x3bc08081098582 0x32c2ec802f0186 0x1e4044804f06c2))) (q (q (w 0x4060ec87ea81df 0x42407780cb0112 0xbc061807906c2 0x1e60658089009e) (w 0x23ca077cc050149 0x32c0448101009e 0xd840c380a48197 0x14b43e983b8814b)) (q (w 0x2f644af804b02a2 0x29415f8079035e 0xdcc144800b0196 0x2c0778089009e) (w 0x2f62025c04f0112 0x1e6005804b0676 0x204c27888c301b1 0x29640287d10ff6)))) (q (q (q (w 0x18c417782dd11b1 0x22440b085530d2e 0x30c05281010fc2 0x13c617800b005e) (w 0xdbc18482fb0cb2 0x1e4005804b0676 0x12e025835f0112 0x1a03cc04f161a)) (q (w 0x11e09781bd008e 0x2c09280490549 0x226027804b182a 0xdc41a085a519a1) (w 0x3415240a5982a 0x4bc04440cb800e 0x374c03f40898016 0x12bc1e98d2880ff))) (q (q (w 0x12c005808902b6 0x224005815b18a6 0x12c03c800b014a 0xdd40f2404b809e) (w 0x432027c4ad0652 0x1e6002804706ea 0x179c3b586e30e7d 0x1e405b85dd0bc6)) (q (w 0xa41b9836f009e 0x19c095852d13c2 0x2c02586850e2a 0xd9434b899a809f) (w 0x300c1a08c9080f3 0x1e2044c0e90022 0x57c38a806709e6 0x323400340798d0a))))) (q (q (q (q (w 0x22403c80b7037a 0x1a1438a80670256 0xdbc01780c306e6 0x13e027800b0096) (w 0x68453b878b10b5 0xdcc623808906ea 0x19c095804f0156 0x12c1b786850e2a)) (q (w 0x171c099404f8016 0x7e44cd82e90d2e 0xc6c1b283730112 0xbc061836f009e) (w 0x57c38a80670256 0x13e005804b0d0a 0x1e60fc80d507c9 0x26642e38e3909c6))) (q (q (w 0x7e44cb81f703fa 0x1a140af80670112 0x1c544f082110636 0xa3c0ff40a58256) (w 0x1a1403380a501ab 0x4ac38a831b13c2 0x7e40fb81c0814b 0xdc41b081a081b3)) (q (w 0x1a140338825000a 0x27fc02340e98e2a 0x14b4342800501d2 0x6b40ac40478256) (w 0x25ac2fc82f881d3 0x79427180e9068a 0x7f44cc85c71c72 0x2240fc899703ee)))) (q (q (q (w 0x1a140af871500ce 0x278405280290a5a 0x12c02780470256 0x19c02380d50016) (w 0x4ac4f086850e2a 0x6a2052c00b0096 0x2c19d804b0256 0xdda052c0a501ab)) (q (w 0x80c0fe82411af2 0x3be342871500ce 0x1cac0cc85db0181 0xe4273867912b6) (w 0x1d4c1bb80ab13be 0x3bc07489970d0a 0x1c54033808313c2 0xdec14280890546))) (q (q (w 0x2a044c6850256 0x2662074c04b020a 0x2ecc26785430a46 0x3be30c8067105e) (w 0x3bc0c981810ead 0x3a44cb876103fe 0x4ac044834513c2 0x12c342871500ce)) (q (w 0x30c052804f0016 0x1c5401880d5005e 0x1bda005c00b0096 0x542a1404b8546) (w 0xa8401c40158192 0x5600a8546809f 0x1e2044c0c51889 0x604417815f047e))))))) (q (q (q (q (q (q (w 0x1e618d8d7f0766 0x1e2052c20101b1 0x60434b83750882 0x26ec05f822902be) (w 0xc6c1d9899b00ae 0xd8c03080579afe 0x139400580e480c3 0x3dc3b3407991c2)) (q (w 0x2ecc342803100ce 0x208469d40c38e2a 0x3161a2833f0ffa 0xbdc10681970ecd) (w 0x226206ac0fd07a2 0x263c3f480e986c6 0x1c74247848d1736 0x15e433083c50816))) (q (q (w 0x2c47f877d1a36 0x10cc061880d0286 0x3143b580d511c2 0x190c017866f1246) (w 0xd1432c86171776 0x167c5be83e4818b 0x248c278847c81ab 0xd9429d876d0c2e)) (q (w 0xd1432c83630fd2 0x1d9c02487e881df 0xd408881250ef6 0xb3c3ac846f0956) (w 0x15e44e180ef1132 0xd1432c8617018a 0x203401788810016 0x1243b340c58186)))) (q (q (q (w 0x1262558035024a 0x11bc34083751245 0xb3c2a98a390092 0x1fa401788811132) (w 0xbc44088990a2a 0x31449080c3101a 0x248a077c3630093 0x31449088c306ca)) (q (w 0x12607787e90092 0x37fc3f4818905ed 0x2c2458adb09ba 0x1dac024802f1246) (w 0x2384272885281df 0x3bc245836505ee 0x1dac024802f0016 0x2384173885281df))) (q (q (w 0x23fc41e889905ee 0x124061880d005e 0xaf207bc76b06ca 0xb0c6cb81170822) (w 0x27433d86cf0dbe 0x86c2a881c1042a 0x177401c872f119e 0x2c47f883d0bbe)) (q (w 0x30c406802f1102 0x12e4489876b0092 0x31449080ef0966 0x5cc06a40c581ee) (w 0x226417b88e11bfe 0xbc00580f7018a 0x1dac02480c3101a 0x1bd41854049923a))))) (q (q (q (q (w 0x30e29d87250dc2 0x12648e85db0091 0xe2062c5db1239 0x177c48e40ef84c2) (w 0x40604c845081ef 0x129c19383a50599 0x4260888017062a 0x4c2085c5dd1239)) (q (w 0x4960e5810d8732 0x11243cf80a3183d 0xd8c3f48ddb17b6 0x15e44e18085101a) (w 0xbc440800b115e 0x233c32180490f8e 0x21607b80390216 0x524078849d1bb5))) (q (q (w 0x29a418b811b022a 0xbdc10d87bd059e 0x23fc41e876b1226 0x1f1c01788810016) (w 0x226446786430092 0x1b7c29d8725010a 0x3dc01c810b0aa2 0x1f43cf4085818a)) (q (w 0x1fa403c84491cda 0x44c406820300de 0x1f1c017808511c2 0x2c08588cf0092) (w 0x2472051c0f70072 0x28c69d80c59786 0x376c5cb847c8147 0xcf41b687e909ca)))) (q (q (q (w 0x238429d876d0c86 0xad4663412f810a 0x112448e8d3b0f3e 0x21403c80c50886) (w 0x4bc08588cf0092 0x112409d82e280f3 0xecc3cf8767011e 0x28c03c87e900c2)) (q (w 0x44c385880d025e 0x233c04288e10af2 0xbc005852f0216 0x3dc01c80490f8e) (w 0xdd43be892280c3 0x18449084bd0016 0x1e63f480490f8e 0xc4c3a484730811))) (q (q (w 0x2482042c119065e 0xbc4408061075e 0x1a8a047c0490f8e 0x1a7c081814b0a76) (w 0x2c41e809708d2 0x12f419780f70072 0x220408c80611242 0x5ac02487c7005e)) (q (w 0xd4400c80da8147 0x1c940a683150b9a 0x1acc35786a51316 0x28a00cc4bd065e) (w 0x248c04786250c46 0x2140b78019038e 0x18449080f70072 0x203408c883d11fe)))))) (q (q (q (q (q (w 0x1243e3802f1102 0x3a43f483750016 0x18640ef40198fd2 0x1d8c1a886eb09ba) (w 0xdd4491853b0e4a 0x1e447080190302 0x12f401788810016 0x1243e380611242)) (q (w 0x96c1a940198fd2 0x3c41b2889902ce 0xf1c24089231326 0x1b342458adb0aa6) (w 0x2c47f883d1352 0x12f419780f70072 0x46c00c80611242 0x1f1c0178881022a))) (q (q (w 0xbd425840798092 0x216087875f0c4e 0xf3419987270299 0xcbc3668085078e) (w 0x1844908079097a 0xbc44080490f8e 0x13bc27588ff0016 0x12f418e801909e2)) (q (w 0x1243e380611242 0x12f4245802f1102 0x1243e380611242 0xfcc49040858016) (w 0x2c02487c700c2 0x52c0d38a72811f 0x1b7436b86a71326 0xd9444c40a39a66)))) (q (q (q (w 0x23c27889230146 0x12f400c8079010a 0x1f1c0308921065e 0x2c01788810092) (w 0x1260b6859e8033 0x8600f80210c7d 0x17e02e805f0e59 0x1dd203cc2670071)) (q (w 0x1844784085874e 0x88406b86c280c3 0x28e49d88d8811f 0x100c049816f0e99) (w 0xc5c19682210d82 0x154436f82cf1a66 0x7b40f58298818b 0x32e00880ca81b7))) (q (q (w 0x1322074c0f10e65 0xc2a07bc0e5084a 0x224c44f886f1602 0x40e2bc87290dea) (w 0x248421e845d0781 0x270c1d0890b110e 0x93447f410b8af2 0x2222087c74b0aba)) (q (w 0x3dc0aa84e30526 0x15e44e181c50b3e 0x45608188908227 0xaf41f1809b07f1) (w 0x270c1d0887b1102 0x1174087411b8af2 0x137c580811b0186 0x1ca437a80f70216))))) (q (q (q (q (w 0x2642cf83a103e2 0x30e2bc89c3038a 0x103207bc071184d 0x5ea085c44509da) (w 0x15442bc86b90e16 0x12cc24e410f8892 0x46e0858b0107ea 0x71a097c7c10071)) (q (w 0x4042cf4133823e 0x47407841018906 0xbaa080c101023e 0x270c0dc81c701ee) (w 0x13e409840f78af2 0x1fb446c413589ee 0x1c740b980c28287 0x24c0e240c38af2))) (q (q (w 0x1c740b98112828f 0x17142d941138af2 0x134c0fb414984b2 0x138c06a414b8bde) (w 0x223c68d88a0829b 0x26604c8132829f 0x22843be8d8115c1 0x264000871107b6)) (q (w 0xf8c4e1809b0742 0x223443788990af2 0xe5c086409b903e 0x4ce23d8b16821b) (w 0x1ae2da8aa700d5 0x2aec00a849b0a3d 0x2a9c08884ab0a86 0x54400a860a82a3)))) (q (q (q (w 0x1ac2bc89c3154e 0x222437780a0802b 0x1c2035c5cb0a86 0x542ac4155914a) (w 0x150c1d8813c802b 0x4f65538111095e 0x23e11a81eb011d 0x34cc18b809302d6)) (q (w 0x4f407b84830b3e 0x262c167856d154e 0x15e44e180990362 0x338c61b4093802a) (w 0x24c0dc813d0b3e 0x3dc07a4093802a 0x24c00a813d1116 0x2c7c12485ca8127))) (q (q (w 0x15e43eb89c301ef 0x24c083887310de 0x150a049c015005e 0x5600a8093026a) (w 0x1f72049cce305d5 0x49209ec8cf0b5e 0x39ca092c2dd0a06 0x28bc30587971cae)) (q (w 0x1c143bf8cfc82b7 0x226a0b3c02f06aa 0x2fc0ad41698bb6 0x2fe2bc89c3027e) (w 0x43c03f834518e5 0xc8446c82451c72 0x1bfc3fe84ab08de 0x4442bc871d005e))))))))) (q (q (q (q (q (q (q (q (w 0x235c271898e80ff 0x1fc23788c5118e 0x4442f080610956 0x5a42bc871d017e) (w 0x18600a803702ce 0x231403fc67b01e9 0x1fc446415b8dc2 0xca401c415b82b6)) (q (w 0x51a0bbc4b702cf 0x23a408d810108a2 0x44c473882d11b6 0x15e44e1853b0e4a) (w 0x2741ba83348203 0x5dc08085e90072 0x270c08f81b9005e 0xdd446b41018af2))) (q (q (w 0xc7c173814d0fba 0x231446488c71052 0x18400a81b90202 0x454446410182b6) (w 0x56c080881f111e 0x1860308015005e 0x21d465b821501e9 0x532030c02f00c2)) (q (w 0x9143df87cf02e6 0x180c30b8659068a 0x1d6c01784ab08de 0x3d2080c1110362) (w 0x238c2bc89c31b7a 0xb3c08c810106fa 0x40418f86968203 0x18400a81b9017e)))) (q (q (q (w 0x25413087b4817f 0x29ec01c80f10f1e 0x207c449867b0092 0x2562bc89c30742) (w 0x12ac0ac80ed0e9d 0x44408c87b5068a 0x223c4468099012a 0x270c00a80bf1122)) (q (w 0x31204ac0610af2 0xc7c0b5882d003e 0x1b8435d83171c86 0x270c0dc84830b3e) (w 0xb3c0d8898b0af2 0x3b60b98696817f 0xfd4259861b0a7d 0x85408b84510e86))) (q (q (w 0x2c042f48039013a 0x20b446d88d9118a 0x2fc08f80ed11ce 0x1d8c39280150ada) (w 0x18604a80610a76 0x1241fc84a30595 0x1bd404c83a1022a 0x2244447888d1602)) (q (w 0x184449881f113e 0x15e439289c3012a 0x12600a802f0a76 0x124030c02f1181) (w 0xb3c5ca86808093 0x2c7c1ba87e0812b 0x23e42f48039013a 0x2564488111012a))))) (q (q (q (q (w 0x167c01f816b0189 0x270c3ad8099012a 0x224441885790362 0x25600a856d11ee) (w 0x1c0c1f5866d07d9 0x85408b845102de 0x1b3c07a809d01b6 0x13042b682cf0aa2)) (q (w 0x5a408f811d017f 0xe7204ac049012a 0x31625584af08f6 0x3a204ac09500fd) (w 0x19c4300854f04b6 0xb3c41480550cda 0x187202ac1b10eb6 0x714454825508b2))) (q (q (w 0x1d6c2bc89c30e1a 0xb3c0d8898b1b2a 0x3a41ba8c3681d3 0x47c2f4803900aa) (w 0x23542b681b9023a 0x254414888d1192 0x8841ba805481d3 0xcb400f84030d82)) (q (w 0xc5c02c816b186e 0x3a4241859f0962 0x20a416781b11316 0x6e404a88d5111a) (w 0x147402440558ada 0x1fc04ac11100aa 0x2b54280813081d3 0x57c61b82dd03be)))) (q (q (q (w 0x25407481b90b3e 0x12aa02ac04900aa 0x2561a28659170a 0x3a644887bf059e) (w 0x15e44e18099017d 0xd146f4889a817f 0x46407480bf0f6a 0x12400a8111023a)) (q (w 0x5602a81b10eb6 0x34cc0b5808f062d 0x5403f408f859e 0x46404a87ba802b) (w 0x1fe44682cf0222 0x7c0478291069d 0x120c2cf831700b2 0x5444682cf00fe))) (q (q (w 0x15444c5875b0d32 0x5602a856d0362 0x120c00a83850091 0x292c2f48039013a) (w 0x4f200ac5e700c2 0x7e4e089ed1326 0xabc1558b0d0195 0x52024c37b055a)) (q (w 0x6447840158016 0xbc107888280ab 0xbc17b408f80aa 0x5405fc76b012b) (w 0x238a047c039011e 0x1f02065c929029a 0x23c01c805517de 0x18042488476811f)))))) (q (q (q (q (q (w 0x87c00040e98c0a 0x185c24884770e22 0x1b242a686050c02 0x262c16789151082) (w 0x540d8875b0e6e 0xbdc0b5816f02e6 0x1ec402a876b005e 0xbda000cbef002a)) (q (w 0x246a076c02f0d2e 0x32a080c8df029a 0xca43b5800101da 0x600a87b1011e) (w 0x32e0dc83751871 0x1c1447180c311a1 0x32c07686970bd6 0x154c3a380010cba))) (q (q (w 0x543b5802f0f62 0x34e2000c08f0652 0xd141a1833d042e 0x2024c1b90092) (w 0x23e2f280018016 0x3152061c0cf196d 0x114438183ed0bf6 0x47c03f80db022e)) (q (w 0x15e43858111037e 0x154436781b10eb6 0x350c18b407f82de 0xcac49340cb8cf6) (w 0x29a412a823914de 0x153c10d86cb0cf2 0x1fc399871301d2 0x5ac0df80db08a2)))) (q (q (q (w 0x1b3c3ad85ad02de 0x32c08f84c10aa2 0x262c16780010bc6 0x5404780390362) (w 0x119203fc697005e 0x288418b8a69037e 0xe40178173127a 0xb3c00a81b11316)) (q (w 0x23c03f86970197 0x19ec2f188d080ff 0x85446840e9870a 0x1fc0748bef0bc6) (w 0x23cc04780390002 0x14d438388348003 0x1fe1cc847f0956 0x1ec2047c02f019d))) (q (q (w 0x177c000c00b0002 0x30e01780c281d3 0x6fc1c286cb11bd 0xbc17b831e81db) (w 0x15e44e1803f0372 0x974107817301da 0x1dac3e085dd002a 0x339201fc039002a)) (q (w 0xbc51d80ed8bba 0x482089c0390372 0x222433d849d0246 0x1f5c381837507d2) (w 0x5cc0b7816b08a2 0x1c9440d887b02c2 0x21fc42884070a76 0x45600a802f04ba))))) (q (q (q (q (w 0x87408a82150a91 0x154439686cf0226 0x21fc01c825d1912 0x44e0178015007e) (w 0x1f04089803f0185 0x402a80e90072 0xfc2ec8000807f 0xca41078038807f)) (q (w 0x1764017887900aa 0x10aa061c001007e 0xfc06180a3002a 0x28e00085d9005e) (w 0xfc02a8329025d 0x2c00085d90146 0x47402683aa8003 0xbcc16b403f823e))) (q (q (w 0xc5404b8091009b 0x28e2cf8483062e 0x40a061c0011135 0x223c40f888d0136) (w 0x22442ee876b05ee 0x40618015005e 0x21bc44b821b0146 0xbc00081b11316)) (q (w 0x13418a409b802a 0x30c04d8ac6809b 0xefc2988b708137 0x17744468e25087a) (w 0x224440f88930372 0x30c2bc870b1132 0x26c017889710de 0x1942051c001002a)))) (q (q (q (w 0x3c436882a90902 0x95c208823b02f2 0x854365867900be 0x28c2ee888d1c4a) (w 0x86c434885f0786 0x225c40f88930372 0x6c439b88991122 0x5404d8cdb0186)) (q (w 0x4437811d023e 0x26e0618ac7005e 0x2b1c0dc85dd1c49 0x30c000809b0906) (w 0x13418b409b8016 0x13602c821b012e 0x17413d80d704c9 0x47c0df86cb0cf2))) (q (q (w 0x178c7124059823a 0x207c0dc8059038a 0x270c04d85ad112e 0xbc43780150af2) (w 0x17604d8b4b0002 0x26a03fc10900fd 0x38945a540a38bc6 0x6e402e84830146)) (q (w 0x600580010136 0x17601c80590429 0x1b7c0e1804d038d 0x179402e404d8d72) (w 0x5444b881f0b5a 0x2d2a00ac02f10de 0x178c44680150cf6 0x17613e8000802b))))))) (q (q (q (q (q (q (w 0x44400089e10051 0xf3c62783028137 0x2aec65f846707ae 0x14e4124806d0a8e) (w 0x1f5a051c1110002 0x28c08380c381ee 0x40dc802f040e 0x4412740e9802a)) (q (w 0x3de1b785110142 0x8542c080710039 0x27842f280390196 0x5400081b90a72) (w 0x15e44e180e90222 0x168403540718bc6 0x41c43b87d70d5a 0x1a64074807110e6))) (q (q (w 0x15443b689c30e3a 0x4017853b0af2 0x2035c5e3002a 0x1ac1c280718ab2) (w 0x24c5a5406b8bc6 0x5540da40938002 0x42cf86e1027e 0x542f1806b0126)) (q (w 0x7bc1cd40158bb2 0x56005801480d7 0x2049c0c90001 0x92471840cb99c6) (w 0x167c2418c37011a 0x32c02e80010372 0x28c061886e811b 0x15e44e180cb011a)))) (q (q (q (w 0x2c02e802f0002 0x236158838680bb 0x176000820900b9 0x3ea051c4550001) (w 0x542cf809b0bd6 0x17405181b5005e 0x2049c00b0126 0x7429c406d80da)) (q (w 0x6d400081b90b3e 0x14a204dc05d00da 0x21d42bc871d0fee 0xbc04d888110ee) (w 0x6d404980150002 0x3da04dc05d00da 0x12b465f851f06e6 0x3ec2a185471576))) (q (q (w 0x167c08880710a72 0x24c00a8001005e 0x26c02e806d036a 0x235a00ac02f1106) (w 0x5200fc8c5003e 0xac25440158016 0x321424d8df90e32 0x14e42a189870346)) (q (w 0x1b40da859f0222 0x26c000805d002a 0x21dc2e587ae8057 0xbc04d802b10de) (w 0x2c02e80150bba 0x1f6c27e84d4802b 0x57c0b98161114a 0x167a015c3890716))))) (q (q (q (q (w 0x2c445802b068e 0x135a000c001002a 0xb3c6d94015874e 0x86c1538a568057) (w 0x1cdc40588650a9a 0x201c2a987470362 0x304202ec25d0fe6 0x10e418b406d8002)) (q (w 0x177444d4071859e 0xe42f180550056 0x24e2a886990bd6 0x74437180170cc5) (w 0x20c0a24017839e 0xe43b585dd002e 0x1544367802f0bd6 0x1b604985e300da))) (q (q (w 0x192c30680f9047d 0x1b62f3806c8127 0xbc4a28083002d 0xc6200bc0390ed6) (w 0x1ec204dc5510d9e 0x203a036c06d0bba 0x86c03840a38002 0xbb2061c72b1336)) (q (w 0x32e3d6812d18e2 0x1eac1b8836d1799 0x28dc46186eb0fa2 0x205429d87631026) (w 0x2a9463680c281d3 0x20ba061c5510dbe 0xecc22489971a36 0x3de49f8c590882)))) (q (q (q (w 0x1c2061c0c30071 0x226c2a886df04a2 0x28c2f28039005e 0x223c510807081f3) (w 0x3ee2a886df005e 0x346a081c21b18c1 0x176407c41098892 0x121418340f98bc2)) (q (w 0x323c636873e8227 0x275208ac001101e 0xac01c81151212 0x203c2a886991136) (w 0x45607c800100aa 0x233446a8a8500ed 0x197402e8ac680ef 0x43fd880501d2))) (q (q (w 0x323c0c6405d80aa 0x191a074c9eb1a32 0x39432284dd03e6 0x1c8415e41178c5a) (w 0x39424986450e02 0x1d1c0d8875b0c5a 0xafc59b411b8aa6 0x1124211878f0b62)) (q (w 0x295c2c5811b0886 0x1304074803910d2 0x1d1c0d88737005e 0x336c44b88930aa6) (w 0x3a62bc87291602 0xaec2278375029d 0x109c02585f68237 0x295c2c5811b0886)))))) (q (q (q (q (q (w 0x17042ef803910d2 0x3a444783e30b62 0x15443678055005e 0x154c3a381b10e6e) (w 0x225c446805d0576 0x2b1a025c89f19b6 0x154025805d8056 0x1fea025c5510d32)) (q (w 0x122202ec00100ba 0x109c1df40e98266 0x3a4447814f09c6 0x21a452b858b12fa) (w 0x223444b8cdb1142 0x1cdc0178893103e 0x6c42ef803906fa 0xaec2ef80390056))) (q (q (w 0x154434c804b00ba 0x3e403685db00aa 0x1764051404b822a 0x1cfc4128bf680bb) (w 0x169a065c0cb07aa 0x3a6636812b06ea 0x3a607483750335 0x15e4394806d0196)) (q (w 0x31c402b87ea81f3 0x238c4948d1b044e 0x32c07c81159136 0x23cc02e804b00da) (w 0x16ec3e586e681f3 0xbc17b82dd13d6 0x383c3178c968237 0x2a940fc40938126)))) (q (q (q (w 0x172090c2f713d6 0x454036804b0196 0x3e4049805d00da 0x1762ec88f30096) (w 0x4ac57284dd0d25 0xbdc16e851d1046 0x32e01785790e52 0x8fc06583730339)) (q (w 0xdbc03680a3137e 0x3a2065c04b00ba 0x32c05185790e52 0x24e479804b0126) (w 0x134c3d6812b0645 0x1ca416e81210a3a 0x4017880f0af2 0x32e025805d00da))) (q (q (w 0xbdc16e8823073d 0x28c01780750776 0x24c025806d0196 0x15c638407580ba) (w 0x235c462801f1a36 0x29aa065c553111a 0x1df41f189391a12 0x1c74065892911c6)) (q (w 0x1540008579101e 0x1bc55280f68197 0x15c63880e512c6 0x24a42d787ea80df) (w 0x15e438e889b11c6 0x14ec3b685510d32 0x32c051805500de 0x1f6159807c80df))))) (q (q (q (q (w 0x174036807500dd 0x2c4402406f8126 0x1be02e800100de 0x1d601c821b0135) (w 0xdbc2ef8c431aba 0x2fa049c373030e 0x2ef416a40b18bb6 0x1fec4008803098a)) (q (w 0x391444240cb8002 0x26c08187c081d3 0x177c1ba803901d2 0x32c2ed809306fa) (w 0x15405885790e3a 0x415d88048127 0x1ba40ba822e8197 0x200c6558d1b0efa))) (q (q (w 0x1c74394810b0162 0x1fec40088150af2 0xcc2058c001100e 0x2c44df85db047e) (w 0x17403780cb0126 0x2da074c06d0096 0xdb402385df001a 0x15c36381870e2a)) (q (w 0x7c446404786e2 0x1a1449b8714803f 0x3dc21f86c681ef 0x15e43948047051e) (w 0x11e06580930162 0x350442781091c71 0xdc402b836d03c6 0x194c2fb40579786)))) (q (q (q (w 0xddc15a82890466 0x176c4cf823f0ed6 0x39422186ff051e 0x3a4023805718b2) (w 0x1bc06580930162 0x11e025806d00ba 0x15e2ec804b8f62 0xfbc01282d307f1)) (q (w 0x2fcc2b98571057a 0x18b408b84930e02 0x1cdc40d887b01ca 0x1ca458081b10eb6) (w 0x21fc43c88870af2 0x154c3a38c89066e 0xdd458d402590ea 0x1e3415f87ad08be))) (q (q (w 0xdcc01784430892 0x945f980c480bb 0x26fc2e7805d0c5a 0xdf402a887510f2) (w 0x2ef42894025805e 0x9402ec87707c6 0x21bc3d885790e3a 0x43fc887510f2)) (q (w 0x1b4023805700aa 0x35843c44025805e 0x26c164845705a6 0x322401c8149066e) (w 0x21ec2ed85df10fe 0x1d1c0d8875b005e 0x94444804b0aa6 0x43fc887510de)))))))) (q (q (q (q (q (w 0x1b4023805700aa 0x23c02e4025805e 0x21e443785790e3a 0x12e017805510ea) (w 0xbc0238025019d 0x73472b8bf280bb 0x1f5c0af878d0102 0x346c2d78a6b0892)) (q (w 0x17443b83e30efa 0x14ec38e86990eda 0x21e443785790aa2 0x15400087f910ea) (w 0x15c012804b1112 0x2a9c017804700da 0x179c551809a804b 0x1752023c5eb0072))) (q (q (w 0x11d43ee404b8b06 0x15e3d487850b86 0x15c72684f10d0d 0x974563403d807a) (w 0x15e4394803c80af 0x17645f8542807b 0x151c2a1860f033d 0x172036c78b0bc6)) (q (w 0x9403680a30236 0xac6b6807080bb 0x1b62a886990dbe 0xe4036888b00f5) (w 0x22d2037c0a30bd6 0x151a023c88b008e 0x1bc02380818416 0x183c05040478146)))) (q (q (q (w 0x1be2a185470f16 0x328a047c06d1135 0x150c1f184dd1666 0x222c45288a3116a) (w 0x1c743c5806f0722 0x1562037c0470af2 0x174023806f017e 0x11e41114047804a)) (q (w 0xb842a381850a86 0x172037c5e300bb 0x940238aa700f6 0x1adc27e86bc808f) (w 0x1aa42a3405d81ce 0x357c48d868108de 0x1c42f280390436 0x1b7c017889b059e))) (q (q (w 0x178c0d8875b0aa2 0x178c02e40938146 0x197c01280470126 0x24e01280470126) (w 0x227a050c12b1741 0x2c60388315065e 0x357c44b801b1235 0x4ac28780b10436)) (q (w 0x30c07d8b470222 0x14bc01785e50072 0x15642a886df0146 0x11c04980250bc6) (w 0x9dc2eb85be8037 0x3c00983890726 0x3072004c38d0012 0x1fec4058a07146e))))) (q (q (q (q (w 0x17ac0478038801f 0x6c43ad8001001e 0x24e017876b05ee 0x200c2d780c90fa1) (w 0x43fd8815101a 0x154434c85790e3a 0x24e049853b0eda 0x17ac01c808f0051)) (q (w 0xb3c36440938126 0x1d6c3b582f71136 0x2eca058c02f0362 0x1a142a18211099e) (w 0x325441f40a18142 0x23c01c805300c6 0x2c40008093101e 0x2c4049855880a7))) (q (q (w 0x9400d88b900a6 0x1c444d401b808e 0x179401c821b00a7 0x17405185510dbe) (w 0x150a031c9150bc6 0x2b4038c54708f2 0x18c2f185590bc6 0x1c405f40098012)) (q (w 0x18e004824904fa 0x1b7c3678053002d 0x1f9a00bc5eb0aa2 0x225c489891b0b5e) (w 0xe400b821b1442 0x1c7401780c90bd6 0x1db42a886990af2 0x18c05180090a76)))) (q (q (q (w 0x2403880ad0013 0x2600480630ab2 0x94023801b1172 0x6e01281a3002f) (w 0x17642ef80751169 0x11e3ff888b1166 0x6e00b80010036 0x1562029c5d9002d)) (q (w 0x1d6c00785dd012a 0x3e3b580010362 0x3c0d9810501ed 0xa0437b40638412) (w 0x10fc01c82a300da 0x6cc00f808d070e 0x1b3c2a98543006e 0xbc00785dd0aa2))) (w 0x9402980630412 0x4023801b002e 0xf802e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(3,98967590600839),(4,623997044287575776218242826295),(5,33),(6,98967590600843),(7,1117019163907776544),(8,98967590600851),(10,990912328840200306),(11,1080990366888812576),(12,15704342625),(14,68009235401678003683598391),(16,517972787932028935),(18,15033909280),(20,15101083762),(21,11585073251074577981487),(22,16107659378),(23,183),(24,1171591),(25,16644431992),(26,1720455),(27,121510666289266),(28,1425454),(29,14698537099),(30,5111781306087153155073773826482208),(31,193140409412957761349448032266),(34,1080992568865349731),(35,8892366578657165500446),(36,9187487451233369972760),(37,127008828514418),(38,8782565639842110285384908540207126),(39,792727004046802990),(40,16107970707),(42,15705309290),(43,132498332278827),(44,2150190451166623591223145204506647),(46,623992812678249722246073958514),(47,58830448975883),(48,1892406),(50,4746653354684074017435684610555951),(52,623997043734132912815021883507),(53,72846267147485090921594994),(55,9335174029561416171745),(56,9187559536326809354355),(57,116561924391106),(59,7505115550092805134704699698167858),(60,102815948431406),(61,139103322104002),(62,779210156911239307),(63,487335862066534817218844251585624603549734),(64,9335106467318789062770),(66,1121520566727778418),(67,264949393471234821048244518918),(68,66195588471883872850862218),(69,1080987062045900832),(76,10551893424771143294983),(77,716131168583802918),(80,8855450578559461220505),(81,16107651230),(82,76171477094560799264915570),(83,2028369720335754596056372753874959),(84,569520124632220564321810636822),(85,12550791327),(87,842266599142613106),(89,1013426478418354370),(92,123705662513182),(93,98968060395688),(96,9187559508286712832153),(99,7158147446950403104914),(100,123708951249053),(102,98967926202503),(103,120408737988662),(104,9187559536326004121714),(105,579425458335449234233570484240),(106,414381195644887066),(107,1823976541990764550),(108,623996740358795194363834056818),(109,166029410197518),(113,2028471242300489109506482273075206),(114,53332488618016),(117,1695790),(118,8892150385525228167183),(119,136899466502190),(120,1841990940500246534),(121,98967590625448),(122,1892398),(126,14697947250),(127,450639494108667310295430193177),(128,623991301077699336354522193946),(130,10671562899),(131,123707273224246),(133,12987070831176561827872),(134,127008291496050),(135,436892596711972881),(137,14698094739),(146,9187519003931035844722),(148,8301845566324644954248),(153,1035948325114331336),(154,1040455223813562482),(155,104576031414278396255363101),(156,842260551895662620),(161,70730425570698803507068954),(165,4746643462651248569659384772214898),(166,4612122917621169643546),(168,138553566380055),(169,65893357062023359596052636),(171,101716369547403),(174,1121489226216669320),(179,15033172014),(195,16174620825),(204,9150427321111833264248),(205,871584749913169902092168659041),(209,139104395993282),(216,420),(224,9298276030114096889970),(226,1288047087694594062),(227,1288047087694561294),(228,1085493969134788808),(229,75264155612640805295505522),(239,120960977158258),(244,80273610948643),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(253,14905419600110310195234),(254,873791246241448070),(255,873793445264703622),(256,873797843311214726),(260,132506252435650),(262,1017933924523991154),(263,517972784979566639),(266,355810211233259546),(274,29319845682389375690997777),(278,1035927981531660455),(280,55919534564749182701256838),(283,891425031574011810672575840326),(286,1612345298024603689),(287,12483715218),(289,132501754986526),(290,8043600154838469697559),(291,10551893411576533925905),(292,123709756555409),(296,1080990366620311591),(305,60149737269758787654810196241998233606),(314,8302030243599738224754),(315,94018043199622),(364,842266599142604915),(366,14698569842),(367,1121528813467484317),(376,15100739608),(382,76171514195260714602004595),(383,1139534415481421978),(384,7158178972145177116786),(386,76171514195260713998024819),(397,10671497351),(412,124257364500594),(436,711647911263723535),(444,113652235457531251960594505),(446,16980582641),(448,1693419988130267192),(449,123155905986590),(463,5111746643766533032005462230925468),(465,1013430876666085521),(470,14295490707),(474,111611101790347),(475,13892837511),(476,9298276038360434098290),(484,581890458266250536891381235826),(498,50583642456090),(505,544988887400054809),(507,247603725516224686323537100806),(510,8634062630277010899082),(511,12080996520),(512,208915598835820),(522,626472621396740794924316057715),(523,100063209275446),(525,53199082445646305766228104),(526,16711540905),(534,1504246261309063182),(541,8080606234080112173199),(550,14942272545964605792262),(558,14351814606019314769930),(559,6715330995445109481526),(560,247605841542286926641138581510),(565,8892141388778314014750),(571,1522266157712302098),(575,16711852213),(577,17594266599438),(579,120410080493682),(581,53332488683552),(586,123157852962846),(588,9298276030116244635762),(600,30790016974870),(610,8634058098081557733406),(611,1558296054712647706),(613,1558295504352788506),(617,1053963273782313099),(628,15503441950),(634,13318999609771288756258),(651,132506587021390),(653,579414578187675272741955616882),(654,14698070130),(661,1121528264047370354),(668,1013393482733314071),(669,413),(680,432),(681,416),(682,8634062628074497925258),(684,123709689544818),(700,428),(701,424),(702,481935743771099215),(706,1080965076914143279),(707,124259646742642),(712,1621353597059530792),(713,1621361843598065704),(714,76170591758938245439946782),(716,5534437603311664840718),(719,17594266632214),(720,940939013525403965817992208413),(721,136904366006386),(727,940939013525403961419945697309),(734,6715326495144419672203),(739,124259512238194),(740,9298212975317508284491),(741,7600878292668978028559),(746,14698463346),(759,124258908258418),(762,67707889381477186628796509),(765,1228871),(766,1135044009322422387),(772,1116992774958547096),(776,119860660609139),(784,13651153627726985224245),(789,124259512262770),(793,1080966725577695366),(794,1121520564580032626),(796,6899902032168378056819),(797,6899902034917157068915),(798,138554908508275),(799,517972787932479526),(800,1135043461982617780),(810,134155586986098),(811,1135039055613829235),(817,8338874179505261527154),(822,58827831918639),(826,7158178969948368552070),(827,26391433527334),(828,463901001410535438),(829,355810211233259542),(834,10671571097),(842,3481903),(844,3547451),(845,1859759),(860,3547423),(868,916151800548483178192161366066),(869,463901001343385614),(871,3547439),(879,3547447),(881,124255217016946),(899,1135041810433212531),(900,3481935),(901,3514703),(903,3187027),(906,10671562894),(909,409845160357371918),(910,3514715),(913,711649014735487006),(916,3514721),(917,1035908187906162790),(918,58830449360938),(919,132503701987442),(923,3449191),(924,3481959),(931,3416427),(938,563016481593032760),(940,63779392602162),(941,3449203),(942,113810125045895),(947,1053922586415644778),(949,15705358563),(956,11812544649),(965,16980386011),(970,827020116169976890161529176111),(1018,14094327955),(1022,16711999657),(1035,950359589014364275),(1038,69518621698681120282239015),(1045,927821796849270862),(1053,4612167953620597448730),(1057,8634062628074497851506),(1063,1135006073687965820),(1064,517973337956999210),(1073,13208413748962376736809),(1077,856730678146176996341057290266),(1110,8633918497494601515146),(1111,8634062628076712738963),(1120,15503638582),(1187,10551947467966604615705),(1188,72538648572195291275821096),(1196,1080977163420950543),(1197,68727597850716),(1209,10551974489564368805902),(1212,102816753590396),(1214,1135044011469906035),(1218,1080977170870165519),(1221,3449143),(1227,1134987379708313724),(1229,837749804301860922),(1247,1053962723153666195),(1249,3514655),(1253,113812004135051),(1255,56523997397979358288265270),(1263,842260551895662682),(1270,3416411),(1278,14832279698),(1281,37782879876059936313393181),(1283,8633787858466026315806),(1285,8265123215508995563547),(1290,1135030266030686301),(1294,7637699726526800527495),(1298,8634062628076712550547),(1307,9298275992726473170974),(1323,13208332681418425950255),(1324,10551749296388726538257),(1326,14020088509751603503133),(1331,3481963),(1334,94018915745931),(1351,11208409223),(1353,120407194755214),(1356,8486511180284925698087),(1362,1302663),(1363,195),(1368,12987070831177165439005),(1370,131953543463056),(1379,1974318),(1380,15100879001),(1386,120410617782426),(1408,12987052816778052313120),(1437,986403780672577675),(1445,1925166),(1446,10551893412126692425745),(1449,104576695564619044209549341),(1465,62266321312731443424788495),(1466,9150638968851158327395),(1484,11745345566),(1487,10551749296938616569873),(1493,15503450247),(1495,680007),(1500,34458075586179676921987090),(1505,16712081577),(1515,127007687123079),(1516,16174743697),(1517,563003285104230429),(1536,819754099772031030),(1537,11812544665),(1538,11342651537),(1544,13892829214),(1547,13892763783),(1549,873796744135131270),(1555,927828394320977935),(1569,837768498281513018),(1581,8264857502583775559738),(1590,1302675),(1592,1080987069696835665),(1598,1121520016502046865),(1604,8634112154473641828406),(1609,1135028616763613340),(1611,16711549097),(1620,13355929156955920621615),(1642,8892344068353730928655),(1644,563013732344275036),(1649,15101288605),(1652,87421443252359),(1657,7600761199081552486428),(1671,124806650757288),(1678,9150404784419448447030),(1681,1058466323049701515),(1696,927840490828922958),(1716,10671571079),(1736,123323642009937538569273382),(1748,16712106137),(1764,8043708210992957235217),(1770,1080983767805583387),(1790,131953476337832),(1794,108203104088588605979025455),(1835,16711491729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574694 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x150c1048c930391 0x11c00dc37d05be 0x940008017001e 0x3e145822c8003) (w 0x2da00bc26f0071 0x9b401c401f8516 0x14e1568038808f 0x2f2031c29f0071)) (q (w 0xa2c2f6406d8516 0x23614d803880eb 0x2ad2047c2ab0071 0x1a6c01c40938516) (w 0x2b631d8038812b 0xe2058c0c70071 0x8c401c40b7819a 0x2fe14588ac817b))) (q (q (w 0x302061c28b0a35 0xa2c45740c18516 0x31e5cc8038818b 0xe2065c3c90071) (w 0x19d401c40338066 0x2ae0558038819b 0xe2024c0490071 0x10c20d4039883a)) (q (w 0x96005802481cf 0x3a600585e70001 0x1784000c00b0001 0x310c03e899a81ef) (w 0xc6c63e847f075a 0x1f6074802500e2 0x207cc78b0049 0xac48e40fb81ea)))) (q (q (q (w 0x3dc2a8869901f6 0x3e42ac81039136 0x9207cc02501d2 0x3ea084c0f90346) (w 0x222c45a86630056 0x4241c6838b0026 0xbc07b85510d32 0xae07b891c8027)) (q (w 0x9e42b083e708c1 0x32a439688d10cda 0x24c0e0854b06ee 0x4c2a987470492) (w 0x3a44df823f19c6 0x26c109821904ba 0x226c07b80a30056 0x40c012800101ea))) (q (q (w 0x9407485588027 0x42ed80130206 0x4c2ed88b88027 0x9403880018002) (w 0x24124812501d2 0x4e07c80250002 0x150c6d484a10c79 0x400487fd00fa)) (q (w 0x156407c80250146 0x1f601280e90026 0x3a407a820f0ab1 0x9400080f90012) (w 0x26015801300fa 0x9400485db0035 0x172000caa70002 0x4441400990e6))))) (q (q (q (q (w 0x6e2ec8013805e 0x1ec43b813710e9 0x13744ad88890f16 0x41c3eb88730a86) (w 0x68a015c02f1102 0x4017802510e6 0x22242d7841680bb 0x1a64015801300ba)) (q (w 0x15e42a8876d0e3a 0x221c00d88810a76 0x9408387d710de 0x9200dc02f0002) (w 0x1a2015c01b00de 0x168443b85e30492 0x15443b6871d0d32 0x14ec2a185470af2))) (q (q (w 0x41c3eb887310de 0xac444801b004a 0x2202ec02f0002 0x1742f18559005e) (w 0x176401280010056 0x15c50188768013 0xdf410488751112 0x2444080130bba)) (q (w 0x1f5c439886f0036 0x940178001020e 0x42ed80128003 0x150c2fe82fc8003) (w 0x4cc03940098a8e 0x13d42c9401392fa 0x962e289488037 0xae29580370745)))) (q (q (q (w 0x201bc34b0001 0xd94000402d805a 0x1761b1800080af 0x92034c1d9018d) (w 0x218c1638a5d0966 0x195c0858b011562 0x245449480450d92 0x1db4392888311a2)) (q (w 0x1d6c2bd87390a76 0x1fac03489270362 0x1540b380eb00ba 0x122012cb4b00ae) (w 0x25cc3e4404983ba 0x2f6c638842501de 0x24a402287eb0e5a 0x15c02e888311a2))) (q (q (w 0x1542a886b904a6 0xe0c5a581670092 0x1a601b80eb004a 0xd74056881707f9) (w 0x1e82037c00106be 0x4645a687c901de 0x57c2cf888311a2 0x124075806900de)) (q (w 0x154435c838302ce 0x9601b80251696 0x2024c35f0001 0x9c4000406984d2) (w 0x5e00b800080f7 0x203ec3010001 0x6540004093832e 0x28e0c980008137)))))) (q (q (q (q (q (w 0x2063c18f0001 0x5fc00040e986b2 0x3de0c5800081df 0x207cc35d0001) (w 0x11c000407980f2 0x3ee1b08000808f 0x2081c3570001 0xd6c000410786ce)) (q (w 0x42e4e780008213 0x208ac9df0001 0x2cec00040af815e 0x46e31a8000822f) (w 0x2090c2d90001 0xdc62d40ad815a 0x49669180008247 0x2095c4950001))) (q (q (w 0x4e4000412d8332 0x4c63198000825f 0x205fc0bf0001 0x54c00040c38186) (w 0x4de51280008267 0x209cc9790001 0x1cbc00040c5818a 0x4fe31c8000827b)) (q (w 0x20a2c3390001 0x33400040cb8196 0x2ae0558000819b 0x98a0a3c9cb0001) (w 0x2240004149806e 0x16601b80588003 0x181201bc0370099 0x47406e80df1912)))) (q (q (q (w 0x18ac01a80d8809b 0x134a044c2dd041a 0xb7404486410b0e 0x572044c62b0caa) (w 0x41c2ea80bb07a6 0x5044fe839f00e6 0x14740ef8ad50006 0x1f2001c2dd1086)) (q (w 0x214001809301fa 0x8342e3862b0112 0x945a580038ed6 0x2b1c017805701d6) (w 0x222468e85fe804b 0x2dd448c40739912 0x37608181c081b3 0x117401f873b046d))) (q (q (w 0x247404c814881bf 0x5b40b8804511a2 0x154435c8b4b029a 0x24a4471857b14ce) (w 0x3ac016880f1106 0x59c005802500ae 0x158466c4025958e 0xbc01240458ac6)) (q (w 0x45441d882a804b 0x3dc063815f025e 0x9605580248133 0x41e00b85550199) (w 0x2b40838b4b00dd 0x105426c406f81d6 0x39c3d0410789f6 0x300c1788539048e))))) (q (q (q (q (w 0x234073c049000e 0x23444078ce300c6 0x1d6c0838073158e 0x6c4237847b1386) (w 0x5c03c83fd0af2 0x3ac0378005027e 0x52037c025015a 0x494065401589ee)) (q (w 0xbfc01a84990ed6 0x1bc012801505ba 0x71c38d8244802b 0x2da037c5791386) (w 0x144066408d8092 0x14e43eb4051804a 0x1465638050816f 0x1e402e80e71105))) (q (q (w 0x2342bc89c3008e 0x11e031880f11a2 0x270c0e3806f016d 0x2b1c02340638af2) (w 0x11e01280eb00a2 0x42028c0bd06f5 0x23c029813f0092 0x3014031405180a2)) (q (w 0x12402e80b50022 0x20c07d80ad027e 0x1409f401180a2 0x11c075880f0022) (w 0x465638015004a 0x44024805701b9 0x12c200bc0170ed6 0x21d2023c151065e)))) (q (q (q (w 0x22043eb888916a6 0x300c178804710ee 0x12402e80fb0266 0x15e438e80f90586) (w 0x12405780250162 0x15c40780f901d6 0x5c01980151696 0x424008cac70022)) (q (w 0x2b240248b72802b 0x5e0e285390492 0x7fc1428a8f009d 0x7140418883002e) (w 0x57c012859f0222 0x15e44e1809b0126 0x203c008801501d6 0x5442cf4015958e))) (q (q (w 0x54008815f004a 0x46563880f00ae 0x132c23780e90bdd 0x564008803098a) (w 0x3ca008c00b0021 0x5e03c80490072 0x4456380570011 0x325c05d4033804a)) (q (w 0x2bc07c80fb0162 0x440198049002e 0x71429c85ca802f 0xe62bc89c30b3e) (w 0x11e2cf8539019d 0x34402380fd0e45 0x25404986e302be 0x440198ac7002e))))))) (q (q (q (q (q (q (w 0xac01c4047804a 0x57c2bc871d002a 0x25456380d101d6 0x2d2c0238017004a) (w 0x2ac00580110066 0x24c3954011805e 0x3d400840158136 0x5e0b180d48023)) (q (w 0x394385842d118d 0x94414c40258af2 0xae2bd8695184e 0xce03687790835) (w 0x17402180310835 0xac15c807b04ee 0x3cc00882530bc6 0x174019403180d2))) (q (q (w 0xac15c8031000a 0x1ec03485e301e6 0x1e82002c2530022 0x251c52c87c9180a) (w 0xec00688e302c6 0x17405f80fb0fd6 0x15e44e1880f1106 0x4400280750206)) (q (w 0x3e440b87f4800b 0x712002c005027e 0x12006c48300b2 0x36c006402b8bb2) (w 0x15ec34a85791386 0xb1c1958310801b 0x218c2af81fa8063 0x95c2a68e0501ae)))) (q (q (q (w 0x34026811f04be 0x1a5424180db0d96 0xc43ad857b0e72 0xce0d8898b0436) (w 0x19dc13f8829014d 0xb44431808710a2 0x233c03b88c90a9a 0xcc04b809d0bba)) (q (w 0x262c2bd87390062 0x4410d81b10eb6 0x97c0788d908067 0x1b2c026811f0476) (w 0x6c43ad84830cf2 0x15ec39c821b0ae6 0x2742ee88d48073 0x212406c89210072))) (q (q (w 0x11da019c0110066 0x1cec3a0870f089a 0x1d6424683cb0b22 0xc3418787550702) (w 0x186429d87630426 0x8ec1c04043823e 0xa5c14c8087065a 0x47c021c0430062)) (q (w 0x270c24181c5009a 0x1a5429d87630af2 0x6c43ad898b0af6 0x186448988fb1072) (w 0x13604e8516808f 0xcc48c891b008e 0x16c1fb40338022 0x214439680210b8a))))) (q (q (q (q (w 0xea412140218d96 0xc41688021010e 0x86c4318a570c02 0x204c4068815140e) (w 0x1fcc403880b146e 0x262c2bd87390066 0xc600881b10eb6 0x256c200840f01c5)) (q (w 0x874011863e8067 0x120c0e2805f0066 0xde43b685791386 0x14ec3b1857b0e72) (w 0x221c68e888101da 0x1fe403988891912 0xc440d887b10fe 0x4401581b10eb6))) (q (q (w 0x1652011c057000a 0xe2009ccd50026 0x1a5406d800d0a9a 0x21c01040318af6) (w 0xc5c07082f3047a 0xf0c06f859f062a 0x20a42a68e050c7e 0x177446788d71192)) (q (w 0xc404b809d0122 0x15ec39c86430436 0x8600881b11316 0x1f1425587071b51) (w 0x8424181110232 0x860088021009a 0x1b2c11d82570035 0x116c009401b8cf2)))) (q (q (q (w 0x109c2d885c10bee 0x309c400846b0852 0xf0c310801b0bba 0x281c7028a570b16) (w 0x201c405880d102a 0x299c3ad80210fe6 0xac2bd81b10e72 0x8c32180570022)) (q (w 0x2f0c6004013800a 0x14011801301f6 0xfa002c0490016 0x3ec6a040138786) (w 0x2612011ce570043 0x15e44e181c50bc6 0x44002815f0bb2 0x2012015c5d9101e))) (q (q (w 0x3c50e40318172 0x72007c041180a 0x5408088ef0192 0x23343ce87c5001e) (w 0x4640888b9f042a 0x270c0e280830b3e 0x3e0af80110af2 0x38141e181e9007d)) (q (w 0x15ec39c876700ca 0x85404d8093182e 0x714048859f0222 0x560af85791386) (w 0x54402a85fb0c7d 0x167c00a821b0222 0x14015800f02be 0x4c31f40158022)))))) (q (q (q (q (q (w 0x5446788291c0a 0x15ec39c800f0436 0x714048859f042a 0x57c01585791386) (w 0x21a007c011000a 0x1864431860105a2 0x1d6c31086cb0036 0x86c31f83c30362)) (q (w 0x4e2bd87391c0a 0x1f4200ac00f1821 0x109c018805d17b6 0x201c3f9801306d2) (w 0x4410d863f0752 0x205450380151002 0x3c405802b101a 0x1774441400f80ae))) (q (q (w 0x1fe410a88750027 0x44002815f001e 0xffa007c5e1000b 0x5606281210092) (w 0x1ff400a805d1ba9 0x15e44e181c502be 0x560088005001e 0x309c04e80490045)) (q (w 0x10a00ac011002a 0x240c48e89270cae 0x14ec3b186df1252 0x154436780db0ada) (w 0x714241811f023a 0x256400885791386 0x3c02b8005002a 0x203c00285db0022)))) (q (q (q (w 0x142f380050bb6 0x3c4608004801f 0x4fa002c00b005e 0x10ec549400f83ea) (w 0xec60d80be802b 0x29b4007401b8022 0x3e01780050242 0x7601782bf0c11)) (q (w 0x8e6388a150115 0x117c04f881d0629 0x7340e783270222 0xae01782bf06f6) (w 0x35a40028c6d001d 0x176400c400f800a 0x15c42781310132 0x48c0fe820103fe))) (q (q (w 0x1400780f7018e 0x15c2ec80228033 0xc6c00780a301de 0x3722018c0050032) (w 0xe9423780d307ca 0x50c07284af0956 0xc6c0188057142a 0xbc0088bab0276)) (q (w 0x3c05180ef02be 0x178c00cc019000a 0x2fc00a81f68063 0x1d74008803b0036) (w 0x245403f8304802b 0x6c439b85510dbe 0xbc44182510c22 0x6c0cd88f28037))))) (q (q (q (q (w 0x15c00a85790e52 0xc434280110bce 0x6e002801900ba 0x6e00d85dd0031) (w 0x17d40328baf07c9 0x3bc063815f022a 0xedc2f380a301ee 0x14008801b0062)) (q (w 0x660058019005e 0x265a004c5d90011 0x3dc06387670132 0x178400480188037) (w 0x1a018c0570013 0x1a019cbc301f6 0x1c402480fb1cae 0x3c02b80310036))) (q (q (w 0x6c01980050032 0x1400780490062 0x746fe403180ae 0x3dc06381fd0402) (w 0x1407d8031001e 0x161200ec0050636 0x7f410083490bb2 0x3c07b80c70022)) (q (w 0x740188005005e 0x6a00ec005154a 0x3c02b801d154a 0x68c050401d800a) (w 0xc600e80050032 0x139c4ad40098012 0x4540978997025a 0x1400780f7018e)))) (q (q (q (w 0x4a2004c0090062 0x9e09381d1004e 0x124002800f0012 0x6a004c019003a) (w 0x1240188009004e 0x140078019003a 0x14098800e8013 0x662ee8008801f)) (q (w 0x1400c83b7001d 0x19ec00840058012 0x4dc2de40098232 0x2007c51d1086) (w 0x1474092813b04ee 0x605182dd18da 0x28c24383b51085 0x1409a81de8033))) (q (q (w 0x9e002806a803b 0x154433d80371199 0x1784018c011000a 0xce2ec880f0232) (w 0x1eec3e2809d0019 0x17842d6880f0066 0xbc44185d90022 0x464018400d8bb2)) (q (w 0x176c00488d08063 0x13a444185db0f92 0x171a004c02f0bb6 0x3e017800f01d2) (w 0x1efc27183e30b31 0x44408c82450f9e 0x15c017800f0cf6 0x274004876b000a)))))))) (q (q (q (q (q (q (w 0xce00680550022 0x1403a800f004d 0xcc007c76b0022 0x1eea013c009001a) (w 0x9e00480270062 0xbc20b802f01fd 0xc400788788063 0xbc01388750f66)) (q (w 0x9e00680050012 0x24013800f0255 0x176c0164009801a 0x179c004400d800a) (w 0x46401b8914801f 0x1f242a880050022 0x203c004800f0bba 0xbc00980090bba))) (q (q (w 0x1404440098012 0x1774016400f80ae 0x72a013c0050027 0x1408682dd15aa) (w 0x42ac40318146 0xb2000c0050bc6 0x1e52019c0050bb2 0x6201bc8d70b92)) (q (w 0x5600280a3002a 0x2ee200cc31b0055 0x15f441d84b502ca 0x112422287970f06) (w 0x114010802b878a 0x2f0c00c803719e6 0x394245898b0e12 0x46c02a81b10af6)))) (q (q (q (w 0x15c00a8a15028a 0x1d4004805d0ed6 0xcc008800d000a 0xac26388c48043) (w 0x21ac679846f008a 0x6c4f6831b006a 0x57c2a980e50916 0x285402a80210037)) (q (w 0x1740198057002a 0x2a2010c0050012 0x12ac2f781110586 0x231c46c857d08de) (w 0x4402a802f0042 0x1dac02b8015142a 0x2402e8033001a 0x560028013000a))) (q (q (w 0x3a010c0050059 0xcbc188400f805e 0xae3df8a9911ee 0xac01e801b0031) (w 0x15c1dc8a150586 0xbc010813d001e 0x1540d8898b00ba 0x343b581450022)) (q (w 0x1401980150012 0x1562006c0050026 0x4e00285e70062 0x168c2a180b304e9) (w 0x4c3b580050a8e 0x28c00e40138002 0x5600285e70ab2 0x1dac002800f0ab1))))) (q (q (q (q (w 0x660028080801f 0x51c00c83b70149 0x31b400a8001001e 0x240068013000a) (w 0x42ec88828003 0x395c600400d805e 0x892007c02f01f6 0xb42ee887507c6)) (q (w 0x4408d800f0f1a 0x21e4067887709ca 0xbc002805d0fae 0x3c1f98886801f) (w 0x18400680550ed6 0x1ecc067887709ca 0x21e4002805d0fae 0x1562006c001005e))) (q (q (w 0x340028001019e 0xedc085400d805e 0xbc636800d0842 0x600580090002) (w 0x52c08b84130a41 0xb7408985c700fa 0x14042800101fa 0x1e5c00b87848013)) (q (w 0x22006c00b0f0e 0x15c002805d0096 0x3ec0248d0e8013 0x240448001180a) (w 0x17840028057005e 0x262f08008801f 0x45c26e83dd0049 0x2245eb81f909a6)))) (q (q (q (w 0xbc000800b05ba 0x309c2f080c500ae 0x176c0078c710022 0x140018009000a) (w 0xe01780570066 0x301402480fb0265 0x5c46240098002 0xc004400f942a)) (q (w 0x15c011400980ba 0x231c50582148027 0x28540728015900a 0x33cc087800e802f) (w 0x285400a8017001a 0xc008800900ba 0x11242ca400d80ae 0x3440287871002))) (q (q (w 0x2c00480570006 0x405186848007 0x30405240098006 0x1c54342806703fa) (w 0x33a408280050022 0x3600180570002 0x34004805d0025 0x26406140098016)) (q (w 0x17640ab813900aa 0x140088ce917b2 0xc000800901f6 0x4f4003801e8017) (w 0x443428715018e 0x407d8187000a 0x9c00180090016 0x55380050052)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574694 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3969,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z903 82),Z1905,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z298 u66 66),Z4045,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1103 82),Z2096,Z3318⟩,⟨⟨Z472,Z4144,Z472,Z472⟩,(R u94 (R u82 Z1325 82) 94),Z2362,Z3665⟩,⟨Z648,(R u34 (R u1 Z1666 1) 34),Z2630,Z3886⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3986,(R u1 Z101 1),(R u1 Z101 1)⟩,Z940,Z1958,Z2972⟩,⟨⟨Z330,Z4064,Z330,Z330⟩,(R Z1176 u95 95),(R u98 Z2160 98),Z3424⟩,⟨⟨(R Z536 u43 43),Z4160,(R Z536 u43 43),(R Z536 u43 43)⟩,(R (R Z1390 u95 95) u123 123),Z2381,Z3745⟩,⟨Z669,(R u98 Z1742 98),Z2692,(R Z3914 u56 56)⟩⟩,⟨⟨⟨Z172,(R Z4009 u56 56),Z172,Z172⟩,(R u82 Z998 82),(R Z2006 u111 111),Z3017⟩,⟨⟨Z385,Z4100,Z385,Z385⟩,Z1231,Z2276,Z3500⟩,⟨Z559,(R u96 Z1437 96),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3799⟩,⟨Z746,(R u34 Z1801 34),Z2753,Z3932⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4027,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1043,Z2056,Z3194⟩,⟨⟨(R u1 Z423 1),Z4128,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1273,Z2331,Z3589⟩,⟨Z621,(R u96 (R u94 Z1528 94) 96),(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨Z788,Z1855,(R u127 (R u119 Z2843 119) 127),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3974,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z910 82),(R u34 Z1916 34),Z2948⟩,⟨⟨Z307,Z4049,Z307,Z307⟩,(R u94 (R u82 Z1120 82) 94),Z2109,Z3323⟩,⟨⟨Z498,Z4148,Z498,Z498⟩,(R u94 (R u82 Z1332 82) 94),Z2367,Z3684⟩,⟨Z654,(R u98 (R u65 Z1692 65) 98),(R Z2644 u123 123),Z3899⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3993,(R u65 Z116 65),(R u65 Z116 65)⟩,Z963,Z1971,Z2991⟩,⟨⟨Z335,Z4086,Z335,Z335⟩,(R (R Z1208 u32 32) u56 56),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3445⟩,⟨⟨Z544,(R Z4164 u56 56),Z544,Z544⟩,Z1397,(R u63 Z2396 63),Z3762⟩,⟨(R Z694 u30 30),Z1765,Z2697,Z3918⟩⟩,⟨⟨⟨Z184,Z4013,Z184,Z184⟩,(R u82 Z1008 82),Z2020,Z3089⟩,⟨⟨Z398,Z4106,Z398,Z398⟩,Z1242,(R Z2300 u61 61),Z3539⟩,⟨Z575,Z1444,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3806⟩,⟨(R Z750 u31 31),(R u34 Z1812 34),(R Z2776 u56 56),(R Z3936 u56 56)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4031,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1058,Z2061,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1282,Z2341,Z3595⟩,⟨Z628,(R u94 Z1535 94),(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨Z830,Z1874,(R u127 (R u119 Z2850 119) 127),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3978,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z314,Z4056,Z314,Z314⟩,Z1141,(R u34 Z2125 34),Z3331⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,(R (R Z1363 u31 31) u59 59),Z2371,Z3703⟩,⟨Z659,(R u98 Z1730 98),(R Z2670 u56 56),Z3904⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3999,(R u65 Z127 65),(R u65 Z127 65)⟩,Z967,(R Z1984 u55 55),Z2997⟩,⟨⟨Z344,Z4091,Z344,Z344⟩,(R u96 Z1217 96),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3462⟩,⟨(R u107 Z548 107),(R u96 Z1421 96),Z2446,Z3773⟩,⟨(R u94 Z707 94),(R u107 Z1780 107),(R (R Z2721 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4017,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1012 82),Z2044,(R Z3096 u59 59)⟩,⟨⟨(R Z403 u80 80),(R Z4110 u56 56),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1251,Z2320,Z3545⟩,⟨Z594,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2512,Z3817⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1828 98),Z2794,Z3940⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4036,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1069,Z2070,(R u94 Z3223 94)⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,Z2345,Z3632⟩,⟨Z633,(R u96 (R u94 Z1540 94) 96),(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),Z1882,(R u119 Z2892 119),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3982,(R u1 Z91 1),(R u1 Z91 1)⟩,Z934,(R u98 Z1942 98),Z2966⟩,⟨⟨Z318,Z4060,Z318,Z318⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2137 34),Z3339⟩,⟨⟨Z518,Z4156,Z518,Z518⟩,Z1370,Z2377,Z3735⟩,⟨Z665,(R u98 Z1736 98),Z2682,Z3909⟩⟩,⟨⟨⟨Z139,Z4005,Z139,Z139⟩,(R u18 Z981 18),(R u119 Z1996 119),Z3007⟩,⟨⟨Z350,(R Z4096 u56 56),Z350,Z350⟩,(R u96 Z1225 96),Z2240,Z3467⟩,⟨Z555,(R u96 Z1427 96),Z2457,Z3789⟩,⟨Z724,(R u107 Z1792 107),Z2736,Z3927⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4022,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1032,Z2052,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4124,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1262,(R (R Z2326 u111 111) u125 125),Z3575⟩,⟨(R (R Z614 u80 80) u108 108),(R u94 Z1479 94),Z2539,Z3835⟩,⟨Z781,(R u98 Z1841 98),(R u127 (R u119 Z2834 119) 127),Z3945⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4041,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1076,(R Z2088 u43 43),(R u63 Z3265 63)⟩,⟨⟨(R u65 Z452 65),Z4140,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1316 82),Z2357,Z3639⟩,⟨Z643,(R u96 (R u94 Z1643 94) 96),(R u119 Z2621 119),Z3882⟩,⟨(R u82 (R u65 Z866 65) 82),Z1898,Z2912,Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3971,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z906 82),(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z300,(R Z4046 u56 56),Z300,Z300⟩,(R u94 (R u82 Z1107 82) 94),(R u107 Z2102 107),Z3319⟩,⟨⟨(R Z484 u2 2),(R Z4145 u56 56),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1328 82),Z2363,Z3670⟩,⟨Z651,(R u34 (R u1 Z1668 1) 34),(R u119 Z2632 119),Z3895⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3990,(R u1 Z103 1),(R u1 Z103 1)⟩,Z948,Z1959,Z2977⟩,⟨⟨Z331,Z4080,Z331,Z331⟩,Z1182,(R u98 Z2161 98),Z3432⟩,⟨⟨Z539,Z4161,Z539,Z539⟩,(R (R Z1392 u95 95) u123 123),(R u63 Z2385 63),Z3756⟩,⟨Z670,(R u98 (R Z1745 u66 66) 98),Z2693,Z3915⟩⟩,⟨⟨⟨Z173,(R Z4010 u56 56),Z173,Z173⟩,(R u82 Z999 82),Z2011,Z3071⟩,⟨⟨Z386,Z4102,Z386,Z386⟩,Z1235,Z2283,Z3505⟩,⟨Z565,(R u96 Z1438 96),(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3800⟩,⟨(R Z747 u31 31),(R u34 Z1802 34),Z2761,Z3933⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4028,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1044,Z2057,(R Z3198 u61 61)⟩,⟨⟨(R u1 Z424 1),(R Z4129 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1274,Z2332,Z3591⟩,⟨Z622,(R u96 (R u94 Z1529 94) 96),(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨Z790,Z1866,(R u127 (R u119 Z2846 119) 127),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3975,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z912 82),(R u34 Z1917 34),Z2958⟩,⟨⟨Z308,Z4052,Z308,Z308⟩,Z1129,Z2115,Z3325⟩,⟨⟨(R Z509 u66 66),Z4149,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1341,Z2368,Z3686⟩,⟨Z656,(R u98 (R u65 Z1694 65) 98),Z2647,Z3900⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3994,(R u65 Z118 65),(R u65 Z118 65)⟩,Z964,(R Z1979 u55 55),Z2992⟩,⟨⟨Z340,Z4088,Z340,Z340⟩,(R u96 Z1210 96),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3452⟩,⟨⟨(R u107 Z545 107),Z4165,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1398,(R u63 Z2398 63),Z3763⟩,⟨(R Z695 u30 30),(R Z1768 u43 43),Z2699,Z3919⟩⟩,⟨⟨⟨Z185,Z4014,Z185,Z185⟩,(R u82 Z1009 82),Z2039,(R Z3092 u59 59)⟩,⟨⟨(R Z400 u80 80),Z4107,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1245,(R Z2302 u61 61),Z3540⟩,⟨Z588,Z1447,Z2488,Z3810⟩,⟨Z761,(R u34 Z1813 34),(R Z2779 u56 56),Z3937⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4032,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1059,Z2062,Z3220⟩,⟨⟨(R u65 Z440 65),Z4133,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1283,Z2342,Z3596⟩,⟨Z630,(R u94 Z1536 94),(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),Z1875,(R u127 (R u119 Z2852 119) 127),(R Z3957 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3979,(R u65 Z32 65),(R u65 Z32 65)⟩,Z922,(R u98 Z1936 98),(R Z2963 u125 125)⟩,⟨⟨Z315,Z4057,Z315,Z315⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),Z3333⟩,⟨⟨Z513,Z4153,Z513,Z513⟩,(R (R Z1364 u31 31) u59 59),Z2374,Z3706⟩,⟨Z660,(R u98 Z1731 98),(R Z2673 u56 56),Z3905⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4000,(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,(R u119 Z1987 119),Z2998⟩,⟨⟨Z346,Z4092,Z346,Z346⟩,(R u96 Z1222 96),Z2235,Z3463⟩,⟨Z550,Z1423,Z2448,Z3774⟩,⟨(R u94 Z714 94),(R u107 Z1781 107),(R (R Z2722 u55 55) u61 61),Z3923⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4018,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1023,Z2045,Z3112⟩,⟨⟨(R Z404 u80 80),Z4111,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1254,(R (R Z2323 u111 111) u125 125),Z3559⟩,⟨Z599,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2513,Z3823⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1829 98),Z2802,Z3942⟩⟩,⟨⟨⟨Z244,Z4037,Z244,Z244⟩,Z1071,Z2074,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4137 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1290 18),Z2349,Z3633⟩,⟨Z634,(R u96 (R u94 Z1541 94) 96),(R (R Z2616 u55 55) u59 59),Z3879⟩,⟨(R u82 (R u65 Z859 65) 82),Z1887,(R u119 Z2895 119),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3983,(R u1 Z92 1),(R u1 Z92 1)⟩,Z935,(R u98 Z1944 98),Z2968⟩,⟨⟨Z319,(R Z4061 u56 56),Z319,Z319⟩,(R u119 Z1159 119),(R u98 Z2148 98),Z3341⟩,⟨⟨Z520,Z4157,Z520,Z520⟩,Z1375,Z2378,Z3738⟩,⟨Z666,(R u98 Z1737 98),Z2683,Z3911⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,(R u18 Z983 18),Z1997,Z3013⟩,⟨⟨Z351,Z4097,Z351,Z351⟩,(R u96 Z1226 96),Z2241,Z3488⟩,⟨(R u107 Z556 107),(R u96 Z1432 96),Z2458,Z3793⟩,⟨Z725,Z1795,(R u119 Z2738 119),Z3928⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4024,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1037,Z2053,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4125,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1265,(R (R Z2328 u111 111) u125 125),Z3577⟩,⟨(R (R Z616 u80 80) u108 108),(R u94 Z1481 94),Z2541,Z3837⟩,⟨Z782,(R Z1850 u108 108),(R u127 (R u119 Z2837 119) 127),Z3948⟩⟩,⟨⟨⟨Z275,Z4042,Z275,Z275⟩,(R u18 Z1077 18),(R u107 Z2091 107),(R u63 Z3267 63)⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,(R u94 (R u82 Z1319 82) 94),Z2358,Z3641⟩,⟨Z645,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2623,Z3883⟩,⟨(R u18 (R Z900 u2 2) 18),Z1900,Z2920,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z907 82),(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z303,Z4047,Z303,Z303⟩,(R u94 (R u82 Z1113 82) 94),(R u107 Z2103 107),Z3320⟩,⟨⟨Z486,(R Z4146 u56 56),Z486,Z486⟩,(R u82 Z1329 82),Z2364,Z3680⟩,⟨Z652,(R u34 (R u1 Z1669 1) 34),(R u119 Z2633 119),Z3896⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3991,(R u1 Z104 1),(R u1 Z104 1)⟩,Z951,Z1962,Z2978⟩,⟨⟨Z333,Z4084,Z333,Z333⟩,Z1185,(R u107 Z2211 107),Z3434⟩,⟨⟨(R u107 Z542 107),(R Z4162 u56 56),(R u107 Z542 107),(R u107 Z542 107)⟩,(R (R Z1393 u95 95) u123 123),(R u63 Z2390 63),Z3758⟩,⟨Z671,Z1746,Z2695,Z3916⟩⟩,⟨⟨⟨Z174,Z4011,Z174,Z174⟩,(R u82 Z1000 82),Z2013,Z3085⟩,⟨⟨Z389,Z4104,Z389,Z389⟩,Z1236,(R Z2297 u61 61),Z3524⟩,⟨Z571,(R u96 Z1439 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3801⟩,⟨(R Z748 u31 31),(R u34 Z1810 34),Z2762,Z3934⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4029,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1048,Z2059,(R (R Z3199 u30 30) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1277,Z2333,Z3593⟩,⟨Z625,(R u96 (R u94 Z1530 94) 96),(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨Z792,Z1867,(R u127 (R u119 Z2847 119) 127),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3976,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z914 82),(R u34 Z1918 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z309,Z4053,Z309,Z309⟩,Z1130,(R u34 Z2119 34),Z3327⟩,⟨⟨(R Z510 u66 66),Z4150,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1349,Z2369,Z3688⟩,⟨Z657,(R u98 (R u65 Z1695 65) 98),Z2655,Z3901⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3997,(R u65 Z125 65),(R u65 Z125 65)⟩,Z965,(R Z1982 u55 55),Z2994⟩,⟨⟨Z341,Z4089,Z341,Z341⟩,(R u96 Z1213 96),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3456⟩,⟨⟨Z546,Z4166,Z546,Z546⟩,Z1403,(R u63 Z2402 63),Z3764⟩,⟨(R u94 Z703 94),(R Z1770 u43 43),Z2700,Z3920⟩⟩,⟨⟨⟨Z186,Z4015,Z186,Z186⟩,(R u82 Z1010 82),Z2041,(R Z3093 u59 59)⟩,⟨⟨(R Z401 u80 80),Z4108,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1247,Z2307,Z3542⟩,⟨Z590,Z1464,Z2499,Z3813⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u34 Z1815 34),Z2781,Z3938⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4033,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1063,Z2063,(R u94 Z3221 94)⟩,⟨⟨(R u65 Z441 65),Z4134,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1285,Z2343,Z3613⟩,⟨Z631,(R u96 (R u94 Z1538 94) 96),Z2594,Z3873⟩,⟨(R u18 (R u1 Z836 1) 18),Z1877,(R u119 Z2855 119),Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3980,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z924,(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z316,Z4058,Z316,Z316⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2131 34),Z3335⟩,⟨⟨Z515,(R Z4154 u56 56),Z515,Z515⟩,(R (R Z1366 u31 31) u59 59),Z2375,Z3726⟩,⟨Z663,(R u98 Z1732 98),Z2678,Z3906⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z972 18),(R u119 Z1990 119),Z3003⟩,⟨⟨Z348,Z4094,Z348,Z348⟩,(R u96 Z1223 96),Z2236,Z3464⟩,⟨(R u107 Z551 107),(R u96 Z1425 96),Z2450,Z3786⟩,⟨(R u94 Z716 94),(R u107 Z1789 107),(R (R Z2724 u55 55) u61 61),Z3924⟩⟩,⟨⟨⟨Z194,Z4020,Z194,Z194⟩,Z1025,Z2046,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z405 u80 80),Z4112,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1256,(R Z2324 u111 111),Z3560⟩,⟨(R Z612 u80 80),(R (R Z1473 u31 31) u61 61),Z2537,Z3830⟩,⟨Z778,(R u98 Z1837 98),Z2804,Z3943⟩⟩,⟨⟨⟨Z249,Z4038,Z249,Z249⟩,Z1072,Z2083,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z449 65),Z4138,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1297 18),Z2354,Z3635⟩,⟨Z637,(R u96 (R u94 Z1542 94) 96),(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨(R u82 (R u65 Z862 65) 82),Z1892,Z2897,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3984,(R u1 Z99 1),(R u1 Z99 1)⟩,Z936,(R u98 Z1948 98),Z2969⟩,⟨⟨Z320,Z4062,Z320,Z320⟩,(R u119 Z1162 119),(R u98 Z2151 98),Z3372⟩,⟨⟨Z524,(R Z4158 u56 56),Z524,Z524⟩,Z1381,Z2379,Z3739⟩,⟨Z667,(R u98 Z1739 98),Z2690,Z3912⟩⟩,⟨⟨⟨Z146,Z4007,Z146,Z146⟩,(R u18 Z985 18),(R u119 Z2000 119),Z3015⟩,⟨⟨Z352,Z4098,Z352,Z352⟩,Z1227,Z2242,Z3495⟩,⟨(R u107 Z557 107),(R u96 Z1433 96),Z2459,Z3794⟩,⟨Z726,Z1799,(R u119 Z2739 119),Z3930⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4025,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1038,Z2054,Z3177⟩,⟨⟨(R u1 Z420 1),Z4126,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1267,Z2329,Z3578⟩,⟨(R (R Z617 u80 80) u108 108),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨Z784,Z1852,(R u127 (R u119 Z2840 119) 127),Z3949⟩⟩,⟨⟨⟨Z276,Z4043,Z276,Z276⟩,(R u18 Z1083 18),(R u107 Z2093 107),(R u63 Z3270 63)⟩,⟨⟨Z460,Z4142,Z460,Z460⟩,(R u82 Z1322 82),Z2359,Z3644⟩,⟨Z646,Z1659,(R u119 Z2626 119),Z3884⟩,⟨(R u82 Z901 82),Z1901,Z2922,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z909 82),(R u34 Z1911 34),Z2946⟩,⟨⟨Z306,Z4048,Z306,Z306⟩,(R u94 (R u82 Z1119 82) 94),(R u107 Z2106 107),Z3321⟩,⟨⟨Z497,Z4147,Z497,Z497⟩,(R u94 (R u82 Z1331 82) 94),Z2365,Z3682⟩,⟨Z653,(R u98 (R u65 Z1689 65) 98),(R u119 Z2639 119),Z3897⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R u65 Z115 65),(R u65 Z115 65)⟩,Z952,Z1965,Z2990⟩,⟨⟨Z334,Z4085,Z334,Z334⟩,Z1188,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3437⟩,⟨⟨Z543,(R Z4163 u56 56),Z543,Z543⟩,Z1394,(R u63 Z2392 63),Z3760⟩,⟨Z678,Z1752,Z2696,Z3917⟩⟩,⟨⟨⟨Z175,Z4012,Z175,Z175⟩,(R u82 Z1007 82),Z2016,Z3088⟩,⟨⟨Z395,Z4105,Z395,Z395⟩,Z1239,(R Z2299 u61 61),Z3538⟩,⟨Z572,Z1440,(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3803⟩,⟨(R Z749 u31 31),(R u34 Z1811 34),Z2763,Z3935⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4030 u56 56),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1051,Z2060,(R (R Z3200 u30 30) u61 61)⟩,⟨⟨(R u65 Z434 65),Z4131,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1280,Z2339,Z3594⟩,⟨Z626,(R u94 Z1534 94),(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨Z795,Z1868,(R u127 (R u119 Z2849 119) 127),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3977 u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1922 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z310,Z4055,Z310,Z310⟩,Z1132,(R u34 Z2122 34),Z3328⟩,⟨⟨(R Z511 u66 66),Z4151,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1355,Z2370,Z3697⟩,⟨Z658,(R u34 (R Z1729 u2 2) 34),Z2656,Z3902⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R u65 Z126 65),(R u65 Z126 65)⟩,Z966,(R Z1983 u55 55),Z2995⟩,⟨⟨Z343,Z4090,Z343,Z343⟩,(R u96 Z1216 96),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3460⟩,⟨⟨(R u107 Z547 107),Z4167,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1404,Z2435,Z3765⟩,⟨Z704,(R u107 Z1777 107),Z2710,Z3921⟩⟩,⟨⟨⟨Z187,Z4016,Z187,Z187⟩,(R u82 Z1011 82),Z2042,(R Z3094 u59 59)⟩,⟨⟨Z402,Z4109,Z402,Z402⟩,Z1248,Z2309,Z3543⟩,⟨Z593,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2511,Z3816⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1826 98),Z2793,Z3939⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4034,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1064,Z2064,(R u94 Z3222 94)⟩,⟨⟨(R u65 Z443 65),Z4135,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1286,Z2344,Z3620⟩,⟨Z632,(R u96 (R u94 Z1539 94) 96),Z2597,Z3874⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,(R u119 Z2891 119),Z3959⟩⟩⟩,⟨⟨⟨⟨Z88,Z3981,Z88,Z88⟩,Z926,(R u98 Z1938 98),Z2965⟩,⟨⟨Z317,Z4059,Z317,Z317⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2135 34),Z3337⟩,⟨⟨Z517,Z4155,Z517,Z517⟩,(R (R Z1367 u31 31) u59 59),Z2376,Z3733⟩,⟨Z664,(R u98 Z1735 98),Z2681,Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z974 18),(R u119 Z1994 119),Z3004⟩,⟨⟨Z349,(R Z4095 u56 56),Z349,Z349⟩,Z1224,Z2239,Z3465⟩,⟨(R u107 Z554 107),(R u96 Z1426 96),Z2456,Z3787⟩,⟨(R Z719 u80 80),(R u107 Z1790 107),(R (R Z2726 u55 55) u61 61),Z3926⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4021,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1027,Z2051,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z406,Z4113,Z406,Z406⟩,Z1260,(R (R Z2325 u111 111) u125 125),Z3574⟩,⟨(R (R Z613 u80 80) u108 108),(R u94 Z1478 94),Z2538,Z3833⟩,⟨Z779,(R u98 Z1838 98),Z2805,Z3944⟩⟩,⟨⟨⟨Z261,Z4040,Z261,Z261⟩,Z1074,(R Z2086 u43 43),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z450 65),Z4139,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1303 18),Z2356,Z3637⟩,⟨Z638,(R u94 Z1551 94),(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨(R u82 (R u65 Z864 65) 82),Z1893,(R Z2911 u128 128),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3985,(R u1 Z100 1),(R u1 Z100 1)⟩,Z937,(R u98 Z1949 98),Z2971⟩,⟨⟨Z328,Z4063,Z328,Z328⟩,(R u119 Z1171 119),(R u98 Z2152 98),Z3412⟩,⟨⟨Z529,Z4159,Z529,Z529⟩,(R (R Z1389 u95 95) u123 123),Z2380,Z3741⟩,⟨Z668,(R u98 Z1740 98),Z2691,Z3913⟩⟩,⟨⟨⟨Z159,Z4008,Z159,Z159⟩,(R u82 Z997 82),(R u119 Z2003 119),Z3016⟩,⟨⟨Z353,Z4099,Z353,Z353⟩,(R u96 Z1228 96),(R Z2247 u43 43),Z3496⟩,⟨(R u107 Z558 107),Z1436,Z2460,Z3795⟩,⟨Z735,(R u34 Z1800 34),(R Z2751 u125 125),Z3931⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4026,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1039,Z2055,Z3188⟩,⟨⟨(R u1 Z421 1),Z4127,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1268,Z2330,Z3579⟩,⟨Z618,(R u96 (R u94 Z1527 94) 96),(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨Z786,Z1854,(R u127 (R u119 Z2841 119) 127),Z3951⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4044,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1089 18),(R u107 Z2094 107),Z3317⟩,⟨⟨Z471,Z4143,Z471,Z471⟩,(R u82 Z1323 82),Z2361,Z3661⟩,⟨Z647,(R u34 (R u1 Z1663 1) 34),(R u119 Z2627 119),Z3885⟩,⟨(R u82 Z902 82),Z1903,(R (R Z2933 u59 59) u61 61),Z3968⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
