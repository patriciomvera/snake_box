import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 66524816023607) (lf 136904768684216) (lf 141838208024582)) (node (lf 97316510998665) (lf 14564335817) (lf 131953610063926) (lf 97316510998665)) (node (lf 102264984453258) (lf 16443416725) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548429) (lf 136355549880520) (lf 1548429) (lf 1548429))) (node (node (lf 84122371432583) (lf 32438948806682) (lf 8658034801) (lf 84122371432583)) (node (lf 12013723795) (lf 15906480331) (lf 136352327729216) (lf 12013723795)) (node (lf 2214830097) (lf 122059885166742) (lf 2214830097) (lf 2214830097)) (node (lf 96218677297294) (lf 16175177933) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 9731940491) (lf 106115557187741) (lf 100065222246416) (lf 9731940491)) (node (lf 12282175639) (lf 999913480378728646) (lf 131957099724906) (lf 12282175639)) (node (lf 30239724199943) (lf 14832795852) (lf 30239724199943) (lf 30239724199943)) (node (lf 1466419) (lf 134706483716307) (lf 1466419) (lf 1466419))) (node (node (lf 113809185431691) (lf 1745101) (lf 100066027552796) (lf 113809185431691)) (node (lf 6789122479188201341064) (lf 1080978823360118928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11745452171) (lf 127008828350631) (lf 11745452171) (lf 11745452171)) (node (lf 65424633258007) (lf 16645005524) (lf 65424633258007) (lf 65424633258007)))) (node (node (node (lf 9799024774) (lf 106115288719513) (lf 138004951548090) (lf 9799024774)) (node (lf 114910844559497) (lf 15638012041) (lf 113262180548666) (lf 114910844559497)) (node (lf 6936696433977169445004) (lf 14967054535) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1433647) (lf 58830449360938) (lf 1433647) (lf 1433647))) (node (node (lf 1138699) (lf 846779546229620890) (lf 3293443) (lf 1138699)) (node (lf 14161436819) (lf 14027432077) (lf 131955220676686) (lf 14161436819)) (node (lf 4362346513) (lf 14564270233) (lf 4362346513) (lf 4362346513)) (node (lf 62125695688721) (lf 132507057856721) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 13758472331) (lf 576496490458316848) (lf 1179664) (lf 13758472331)) (node (lf 84122774184073) (lf 999912930287337614) (lf 84122774184073) (lf 84122774184073)) (node (lf 127005338427527) (lf 1859683) (lf 127005338427527) (lf 127005338427527)) (node (lf 11289920813158069854226) (lf 138005018599603) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 113811198697607) (lf 15503794375) (lf 1277980) (lf 113811198697607)) (node (lf 7969822190145161576584) (lf 16309199059) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 15771984011) (lf 127558852591782) (lf 15771984011) (lf 15771984011)) (node (lf 531455546046595094) (lf 7986896999) (lf 531455546046595094) (lf 531455546046595094)))) (node (node (node (lf 13355786375) (lf 105565532897432) (lf 70375992688700) (lf 13355786375)) (node (lf 7674638247921714299016) (lf 129206509478091) (lf 131953878499386) (lf 7674638247921714299016)) (node (lf 8117414155484147122316) (lf 14967005335) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 26391433494542) (lf 1062978719843958954) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 10403045515) (lf 1126002723126591642) (lf 3326251) (lf 10403045515)) (node (lf 116558434312338) (lf 1695823) (lf 1917034) (lf 116558434312338)) (node (lf 106113677861009) (lf 1117012018828214424) (lf 106113677861009) (lf 106113677861009)) (node (lf 16174686383) (lf 132506990543024) (lf 16174686383) (lf 16174686383))) (node (node (lf 13758603405) (lf 106115557171361) (lf 136349106503696) (lf 13758603405)) (node (lf 119307817394327) (lf 114912858316945) (lf 119307817394327) (lf 119307817394327)) (node (lf 126455515504774) (lf 15705358563) (lf 126455515504774) (lf 126455515504774)) (node (lf 133603213598867) (lf 1126034063570518194) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 927837190414786694) (lf 127007486173319) (lf 1425454) (lf 927837190414786694)) (node (lf 237595) (lf 14564368595) (lf 237595) (lf 237595)) (node (lf 129205167022219) (lf 13282196222757367775272) (lf 129205167022219) (lf 129205167022219)) (node (lf 100617327796375) (lf 66528440393785) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 11208417415) (lf 1531963) (lf 2048222) (lf 11208417415)) (node (lf 3422740499) (lf 128656552321162) (lf 126456722931776) (lf 3422740499)) (node (lf 2147663886) (lf 999917878626533526) (lf 2147663886) (lf 2147663886)) (node (lf 792729753094504590) (lf 7584194667) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 13624369291) (lf 4362575931) (lf 3342691) (lf 13624369291)) (node (lf 100615582834835) (lf 43435675926542) (lf 128658296356966) (lf 100615582834835)) (node (lf 105563922038928) (lf 6174621722) (lf 105563922038928) (lf 105563922038928)) (node (lf 12953460881) (lf 531488535422320690) (lf 12953460881) (lf 12953460881))) (node (node (lf 43433863553039) (lf 106115489988768) (lf 105563317338136) (lf 43433863553039)) (node (lf 119307817394325) (lf 132505178579089) (lf 119307817394325) (lf 119307817394325)) (node (lf 58827831894059) (lf 531481937547378726) (lf 58827831894059) (lf 58827831894059)) (node (lf 4094107701) (lf 2007157) (lf 4094107701) (lf 4094107701))) (node (node (lf 88520417992845) (lf 14027399367) (lf 113261912113206) (lf 88520417992845)) (node (lf 102814874558603) (lf 16443449557) (lf 102814874558603) (lf 102814874558603)) (node (lf 1941675) (lf 136905372803273) (lf 1941675) (lf 1941675)) (node (lf 101167352037526) (lf 136904835801273) (lf 101167352037526) (lf 101167352037526))))) (node (node (node (node (lf 1138823) (lf 66524279136281) (lf 16846315755) (lf 1138823)) (node (lf 114910844559501) (lf 15638077641) (lf 133053121708086) (lf 114910844559501)) (node (lf 121506840682651) (lf 14967054547) (lf 121506840682651) (lf 121506840682651)) (node (lf 1941693) (lf 59380809351242) (lf 1941693) (lf 1941693))) (node (node (lf 110511187435657) (lf 103916399648939) (lf 8658034753) (lf 110511187435657)) (node (lf 14161207443) (lf 13758980237) (lf 1687630) (lf 14161207443)) (node (lf 4362346525) (lf 16711885013) (lf 4362346525) (lf 4362346525)) (node (lf 1450033) (lf 576522881959002160) (lf 1450033) (lf 1450033))) (node (node (lf 112709673787531) (lf 12685107357) (lf 102264245534736) (lf 112709673787531)) (node (lf 12282159251) (lf 936862535504150670) (lf 136355146301546) (lf 12282159251)) (node (lf 56628540203047) (lf 14832795804) (lf 56628540203047) (lf 56628540203047)) (node (lf 63225610018867) (lf 134706483716275) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 96216999387271) (lf 14228750536) (lf 102265050841116) (lf 96216999387271)) (node (lf 7969714099905612644488) (lf 1080978823360086160) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15772016811) (lf 127558852821190) (lf 15772016811) (lf 15772016811)) (node (lf 65424633159703) (lf 8121147507) (lf 65424633159703) (lf 65424633159703)))) (node (node (node (lf 1543626759) (lf 136902151184567) (lf 70376529690716) (lf 1543626759)) (node (lf 114910844690577) (lf 8560262142083443769480) (lf 1523770) (lf 114910844690577)) (node (lf 8117288054694580748428) (lf 14967054487) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 26941189349391) (lf 138004481728683) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 9597722763) (lf 1126003273486450858) (lf 3350935) (lf 9597722763)) (node (lf 7748434236364146507923) (lf 15906611405) (lf 133054732320846) (lf 7748434236364146507923)) (node (lf 88521223381137) (lf 16711884953) (lf 88521223381137) (lf 88521223381137)) (node (lf 62126769446929) (lf 132506789224625) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 10537279629) (lf 576496490458316832) (lf 126453501706256) (lf 10537279629)) (node (lf 101715094462613) (lf 1712209) (lf 101715094462613) (lf 101715094462613)) (node (lf 127005875298439) (lf 63229100089443) (lf 127005875298439) (lf 127005875298439)) (node (lf 102816619585683) (lf 138005018468531) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 783705509597364358) (lf 13490512007) (lf 126454307012636) (lf 783705509597364358)) (node (lf 7969822190145161560200) (lf 14295916691) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 102816082649227) (lf 127008761233574) (lf 102816082649227) (lf 102816082649227)) (node (lf 101717107957927) (lf 7986896951) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 10134610055) (lf 136352328261814) (lf 1056887) (lf 10134610055)) (node (lf 7674638256168252850316) (lf 113813212455051) (lf 136351925076026) (lf 7674638256168252850316)) (node (lf 8117414157133615890572) (lf 14161600663) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 25841342136334) (lf 1126029664986939562) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 11476787339) (lf 1548349) (lf 3309875) (lf 11476787339)) (node (lf 116558702747794) (lf 43985767317574) (lf 1966192) (lf 116558702747794)) (node (lf 88521156264080) (lf 6241804315) (lf 88521156264080) (lf 88521156264080)) (node (lf 106114751783057) (lf 132506722107568) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 1171471) (lf 106115288670369) (lf 85772107743256) (lf 1171471)) (node (lf 119307280507017) (lf 132505178595529) (lf 119307280507017) (lf 119307280507017)) (node (lf 126456052375686) (lf 16242229475) (lf 126456052375686) (lf 126456052375686)) (node (lf 102266796662930) (lf 1126034063570387122) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 927837190347636870) (lf 15503777927) (lf 131953073193006) (lf 927837190347636870)) (node (lf 3959660571) (lf 14832804051) (lf 3959660571) (lf 3959660571)) (node (lf 1450155) (lf 136905372803303) (lf 1450155) (lf 1450155)) (node (lf 101167352135846) (lf 136905641238745) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 13355901063) (lf 32989308665898) (lf 1056889) (lf 13355901063)) (node (lf 10403094675) (lf 128656686538890) (lf 128655746220096) (lf 10403094675)) (node (lf 1745010702) (lf 122060287918230) (lf 1745010702) (lf 1745010702)) (node (lf 96768768688294) (lf 132507057873101) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 13624500363) (lf 4094124061) (lf 3342697) (lf 13624500363)) (node (lf 10268893331) (lf 114912858300615) (lf 131956831289446) (lf 10268893331)) (node (lf 19596214312) (lf 5503533082) (lf 19596214312) (lf 19596214312)) (node (lf 16174817457) (lf 138005152948451) (lf 16174817457) (lf 16174817457))) (node (node (lf 3154239499) (lf 106115221553312) (lf 113259898847256) (lf 3154239499)) (node (lf 101715094446217) (lf 132505178546321) (lf 101715094446217) (lf 101715094446217)) (node (lf 58827026554891) (lf 128108608643271) (lf 58827026554891) (lf 58827026554891)) (node (lf 1499191) (lf 8121131123) (lf 1499191) (lf 1499191))) (node (node (lf 88520417992841) (lf 14564270279) (lf 1490998) (lf 88520417992841)) (node (lf 85772310036618) (lf 14564368533) (lf 85772310036618) (lf 85772310036618)) (node (lf 1548465) (lf 136355549880550) (lf 1548465) (lf 1548465)) (node (lf 100617260679318) (lf 136905574121688) (lf 100617260679318) (lf 100617260679318))))) (node (node (node (node (lf 1204359) (lf 66524816023605) (lf 16846315707) (lf 1204359)) (node (lf 97317584773257) (lf 14027399305) (lf 136351656640566) (lf 97317584773257)) (node (lf 103914654638221) (lf 14564352199) (lf 103914654638221) (lf 103914654638221)) (node (lf 1941645) (lf 59380809351210) (lf 1941645) (lf 1941645))) (node (node (lf 109960827576454) (lf 103916399648923) (lf 8657969217) (lf 109960827576454)) (node (lf 12013756563) (lf 14832771277) (lf 126457662455886) (lf 12013756563)) (node (lf 2214797329) (lf 14564368537) (lf 2214797329) (lf 2214797329)) (node (lf 35737416622097) (lf 576522881958805552) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 10537246859) (lf 12953559197) (lf 105562780467216) (lf 10537246859)) (node (lf 12282159239) (lf 999913480378728590) (lf 136355548954736) (lf 12282159239)) (node (lf 100617059360903) (lf 14832730268) (lf 100617059360903) (lf 100617059360903)) (node (lf 63225878470707) (lf 134706483585203) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 113809185431687) (lf 1630279) (lf 105563585773596) (lf 113809185431687)) (node (lf 7969822190145161576596) (lf 1080978823225868432) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550758539) (lf 127558852821158) (lf 12550758539) (lf 12550758539)) (node (lf 531455546046693414) (lf 8121147495) (lf 531455546046693414) (lf 531455546046693414)))) (node (node (node (lf 9597689991) (lf 136901614297241) (lf 70376529690684) (lf 9597689991)) (node (lf 6493974569610265067656) (lf 1663051) (lf 126456320278586) (lf 6493974569610265067656)) (node (lf 8117414157133615939732) (lf 14564253847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 26391433527334) (lf 1126029664987136202) (lf 26391433527334) (lf 26391433527334))) (node (node (lf 10403029131) (lf 1126003273486450842) (lf 3178789) (lf 10403029131)) (node (lf 86321931657363) (lf 14832738445) (lf 136353267253326) (lf 86321931657363)) (node (lf 106113677893785) (lf 136903762026649) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953460911) (lf 132506990739664) (lf 12953460911) (lf 12953460911))) (node (node (lf 112710479126669) (lf 576496490458251296) (lf 128652524994576) (lf 112710479126669)) (node (lf 119307280507029) (lf 62127843434513) (lf 119307280507029) (lf 119307280507029)) (node (lf 100067236438150) (lf 194621209362531) (lf 100067236438150) (lf 100067236438150)) (node (lf 133603213631667) (lf 133605898215603) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 927820697673220230) (lf 15503843527) (lf 136349911810076) (lf 927820697673220230)) (node (lf 1269787) (lf 16309182611) (lf 1269787) (lf 1269787)) (node (lf 129205167055019) (lf 1908841) (lf 129205167055019) (lf 129205167055019)) (node (lf 101717107957911) (lf 7986798647) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 11208351879) (lf 136351858475160) (lf 1048694) (lf 11208351879)) (node (lf 7674638256168252850312) (lf 129206509461643) (lf 113262583201856) (lf 7674638256168252850312)) (node (lf 2147696662) (lf 14966907031) (lf 2147696662) (lf 2147696662)) (node (lf 97318524510375) (lf 1126029114627145898) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 13624270987) (lf 35738222026805) (lf 3350935) (lf 13624270987)) (node (lf 1237015) (lf 43985767317518) (lf 1982578) (lf 1237015)) (node (lf 105563922071704) (lf 6174687306) (lf 105563922071704) (lf 105563922071704)) (node (lf 132504104607919) (lf 1085497268139327664) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 3154255887) (lf 106115490054320) (lf 100065759117336) (lf 3154255887)) (node (lf 119309428007063) (lf 114912858284177) (lf 119309428007063) (lf 119309428007063)) (node (lf 7046897705) (lf 16242262243) (lf 7046897705) (lf 7046897705)) (node (lf 133053122240658) (lf 1099011914909499570) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 44532435656719) (lf 1035941177416278150) (lf 102266795671606) (lf 44532435656719)) (node (lf 483355) (lf 16443416787) (lf 483355) (lf 483355)) (node (lf 1548459) (lf 132506789404873) (lf 1548459) (lf 1548459)) (node (lf 101167352135830) (lf 136905641238713) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 13356032135) (lf 32989308665882) (lf 1056881) (lf 13356032135)) (node (lf 12013707411) (lf 14027432139) (lf 131954281152576) (lf 12013707411)) (node (lf 1318945) (lf 118761350283414) (lf 1318945) (lf 1318945)) (node (lf 96768768688270) (lf 16175177963) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 7453250302387237781643) (lf 4362575901) (lf 3187075) (lf 7453250302387237781643)) (node (lf 100615582834823) (lf 114912858300559) (lf 133056342933606) (lf 100615582834823)) (node (lf 1368103) (lf 1810525) (lf 1368103) (lf 1368103)) (node (lf 16174686353) (lf 138005152948435) (lf 16174686353) (lf 16174686353))) (node (node (lf 5301985295) (lf 1679561) (lf 1245208) (lf 5301985295)) (node (lf 119307280490633) (lf 1080978823360118984) (lf 119307280490633) (lf 119307280490633)) (node (lf 1342104577880973322) (lf 128108608643239) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 65424767508519) (lf 136905641320661) (lf 65424767508519) (lf 65424767508519))) (node (node (lf 114908697059465) (lf 15638012103) (lf 126456051843126) (lf 114908697059465)) (node (lf 102265051635858) (lf 16443482325) (lf 102265051635858) (lf 102265051635858)) (node (lf 1450125) (lf 131957033582792) (lf 1450125) (lf 1450125)) (node (lf 1515577) (lf 136905574121656) (lf 1515577) (lf 1515577))))) (node (node (node (node (lf 1204363) (lf 66524816023577) (lf 16846250171) (lf 1204363)) (node (lf 114909770817673) (lf 15638143177) (lf 105565599039546) (lf 114909770817673)) (node (lf 121508719763613) (lf 14564352151) (lf 121508719763613) (lf 121508719763613)) (node (lf 1062952877965000844) (lf 59380809154602) (lf 1062952877965000844) (lf 1062952877965000844))) (node (node (lf 109961364447366) (lf 138001394393267) (lf 3162371) (lf 109961364447366)) (node (lf 14161240211) (lf 15906513101) (lf 128656685744206) (lf 14161240211)) (node (lf 4362346521) (lf 16711885001) (lf 4362346521) (lf 4362346521)) (node (lf 62126769446959) (lf 576522881690370096) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 112710479093899) (lf 105565801365660) (lf 113259361976336) (lf 112710479093899)) (node (lf 819738705199775878) (lf 999913480378695822) (lf 136355683172466) (lf 819738705199775878)) (node (lf 127005875364007) (lf 1827023) (lf 127005875364007) (lf 127005875364007)) (node (lf 63225610002451) (lf 138005018599635) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 113811198697611) (lf 13893181639) (lf 113260167282716) (lf 113811198697611)) (node (lf 7969822186296669536392) (lf 1728595) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15772115115) (lf 1044962122311188646) (lf 15772115115) (lf 15772115115)) (node (lf 531455546046693398) (lf 8121147447) (lf 531455546046693398) (lf 531455546046693398)))) (node (node (node (lf 11208302727) (lf 136902151184537) (lf 70376529559612) (lf 11208302727)) (node (lf 7674566190327676371080) (lf 7181295691) (lf 128655343566906) (lf 7674566190327676371080)) (node (lf 8117414157133615939724) (lf 14967005383) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 26391433527310) (lf 1126029664987136170) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 13624254603) (lf 1126003273486385306) (lf 3326245) (lf 13624254603)) (node (lf 117108525703317) (lf 8707854109071898132620) (lf 1884262) (lf 117108525703317)) (node (lf 106113677893777) (lf 136903761928345) (lf 106113677893777) (lf 106113677893777)) (node (lf 11879702673) (lf 132506990739632) (lf 11879702673) (lf 11879702673))) (node (node (lf 13758505101) (lf 576496490189815840) (lf 131951059927056) (lf 13758505101)) (node (lf 101715631349911) (lf 132505178595533) (lf 101715631349911) (lf 101715631349911)) (node (lf 126456052433063) (lf 133606435250403) (lf 126456052433063) (lf 126456052433063)) (node (lf 133602945163411) (lf 1126034063570518226) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 927837190414786698) (lf 13893165191) (lf 105564793733166) (lf 927837190414786698)) (node (lf 3959660571) (lf 133055135768722) (lf 3959660571) (lf 3959660571)) (node (lf 129204361715851) (lf 66528037642343) (lf 129204361715851) (lf 129204361715851)) (node (lf 101717107859607) (lf 2039929) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 13355835527) (lf 136352328261784) (lf 2056415) (lf 13355835527)) (node (lf 7674638256168252833928) (lf 113263389532298) (lf 1572928) (lf 7674638256168252833928)) (node (lf 2147696654) (lf 122060287918278) (lf 2147696654) (lf 2147696654)) (node (lf 96218744414351) (lf 1941613) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 11476885643) (lf 35738222026781) (lf 3318163) (lf 11476885643)) (node (lf 3691192343) (lf 43985767284750) (lf 2031736) (lf 3691192343)) (node (lf 105563922071696) (lf 6174687258) (lf 105563922071696) (lf 105563922071696)) (node (lf 132503030849681) (lf 1990771) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 5301739535) (lf 106115490054304) (lf 102264782405656) (lf 5301739535)) (node (lf 101715631349909) (lf 132505178595473) (lf 101715631349909) (lf 101715631349909)) (node (lf 1400875) (lf 1892455) (lf 1400875) (lf 1400875)) (node (lf 133053390676114) (lf 1126033512673722546) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 44533509529617) (lf 7047094345) (lf 105565330604086) (lf 44533509529617)) (node (lf 102814874558611) (lf 14832836821) (lf 102814874558611) (lf 102814874558611)) (node (lf 1400973) (lf 136904835915977) (lf 1400973) (lf 1400973)) (node (lf 828762948696850582) (lf 136905641107641) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 7305658333200028598407) (lf 32989308600346) (lf 1056833) (lf 7305658333200028598407)) (node (lf 10403111059) (lf 14832738507) (lf 133053792796736) (lf 10403111059)) (node (lf 2214830105) (lf 122060287819926) (lf 2214830105) (lf 2214830105)) (node (lf 96768768655502) (lf 15906726093) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 86321394720907) (lf 12953559227) (lf 95667175669776) (lf 86321394720907)) (node (lf 10268893319) (lf 122609573945487) (lf 136354877866086) (lf 10268893319)) (node (lf 30239724216359) (lf 761885) (lf 30239724216359) (lf 30239724216359)) (node (lf 132504104607889) (lf 138005152948403) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 96216999387275) (lf 1745097) (lf 136349643374616) (lf 96216999387275)) (node (lf 119309428007061) (lf 941365585509941392) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550791339) (lf 128108608413863) (lf 12550791339) (lf 12550791339)) (node (lf 65424767508503) (lf 16443654356) (lf 65424767508503) (lf 65424767508503))) (node (node (lf 114909770817679) (lf 13490512009) (lf 128655075131446) (lf 114909770817679)) (node (lf 102265051635850) (lf 14832803989) (lf 102265051635850) (lf 102265051635850)) (node (lf 1941681) (lf 136355080093896) (lf 1941681) (lf 1941681)) (node (lf 35737953558553) (lf 136905573990584) (lf 35737953558553) (lf 35737953558553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132622481a908e1 0x6ae0d481ab08dd 0x6ac21f81a70889 0x10fe14082628357) (w 0x132e16482790589 0x452266c1a5049d 0x3d424544cf81ea 0x134e1a7836289a3)) (q (w 0x123226ac32904c5 0x7f40fa44d781ea 0x136e14e843e89b3 0xb5413144dd858e) (w 0xabc13144df85a2 0x138e0b681a089c3 0x93a0c6c1430319 0x2fc18f44e5834e))) (q (q (w 0x13a607a811689cf 0x11f226ec4dd0591 0x12fa275c3e507ce 0x13ae275848507da) (w 0x1122276c159031d 0x74400444ef8252 0x13ce14982c089e3 0xeba27ac2390491)) (q (w 0xc7a27bc3b3054e 0x13ca27cc2790502 0xb3c13144f3882e 0x46227dc27904ea) (w 0x8e412544fd816e 0x1406195840089ff 0x140e07b80f90011 0x95c282c17b04b5)))) (q (q (q (w 0x142613682c08a0f 0x3f226ac32509a9 0x11e207ec0ff000e 0x67207fc4ad07ce) (w 0x6b412c450b82c2 0x143e0a381fa8a1b 0x12da288c32b07fd 0x144e23d84970402)) (q (w 0x10ae09d842b085d 0x8aa217c0310341 0xe4a28ac22d006e 0x127a28bc40702da) (w 0x12da24fc4a107c6 0x146e23d851987ce 0xe3a28ec1b504a9 0x106c25b451f869e))) (q (q (w 0x148e21084b68a43 0x108e24b8423096d 0xda2292c1bb04b1 0x51c0d04527828e) (w 0x5ac217822e8a53 0xd2c258442f882e 0x14b607884688a57 0x13da297c16b0339)) (q (w 0xbac18d44f78362 0xdfa298c32505d7 0x14ce1d883af0506 0x12ca29ac3bf03ad) (w 0x72c0fa45238a46 0xa1c1d945378172 0xcfc23445398502 0x5d40c183928a77))))) (q (q (q (q (w 0x14fe11e824a8a7b 0x150611d8159043d 0xe122a1c1c50439 0x5640c945458732) (w 0x10b421e84268a8f 0x4ee0ad813b0002 0x10420adc1a5031d 0xf6420644278732)) (q (w 0x10b61ed83b8881b 0x10f60ce8157043d 0x1526119811d0495 0x117a2a5c2330495) (w 0x98a100c1ff0402 0xe41ca445f85a6 0xd41ca454d806e 0x7140f2454f8066))) (q (q (w 0x15460a1819083cb 0xc622a9c0b703cd 0x67218cc4d50176 0x113a2aac17502f6) (w 0x6240d38473034a 0x80e10184a088e7 0xb222abc3990749 0xbdc131455984da)) (q (w 0x15761bf83ac8ab7 0x98a2afc26f0641 0xf7c1fd456185e6 0xaee15d83168ac7) (w 0x7ea2b2c37d07f5 0x914084456782a2 0x85412b4569808a 0x15b60e681fa8ad7)))) (q (q (q (w 0x8ba2b7c1cd0461 0xf642074571847e 0x15d619f84108ae7 0xd0e1a182610689) (w 0xf3a1a2c4d509cd 0x7341eb44e785fa 0x8e410e4577880a 0x15ee1f184148af3)) (q (w 0x15f6141827906d1 0xe0a29fc41f0a7d 0x9fc013457f8732 0xdcc1d945818022) (w 0x161609682568b07 0xce22c3c0f50671 0xeb22c4c28f01e2 0x222c5c3b302fe))) (q (q (w 0x100c177458d82c2 0x164602b81168b1f 0x10622c9c0ef0229 0x340134595880a) (w 0xc822cbc0970126 0xb122ccc34704da 0x10522cdc0390062 0x7341e8459d87ca)) (q (w 0x16861f083ce8b3f 0x16122d1c1790729 0x100c20c45a58482 0xc5c00d831a8b4f) (w 0x16ae07a85788b53 0x16b616280170581 0x16be2d48275062d 0x7cc0fa801902a1)))))) (q (q (q (q (q (w 0x16ce05181f48b63 0x6e1b5801b03f5 0xfea2dac38106c5 0x3b419b45b786e6) (w 0x16e61fb81f4866f 0x452110c0f50441 0xdf420045bb816e 0x16fe1f083d28b7b)) (q (w 0xec22e0c2d90761 0x15c15a45c382e6 0x171e07983388b8b 0xe3c1c6803b052d) (w 0x172e13683168b93 0x640f945cd868e 0x82c1ff45cf83ea 0x174e04e80b28ba3))) (q (q (w 0x147a284c3470a11 0xbf41f0451f8806 0x14c605d85308bab 0x22afc3470abd) (w 0x10c2000c4370852 0x107c27a4429886a 0x10d60f681d28863 0xec221bc28f0669)) (q (w 0x5d411644f58556 0x8e412645d78462 0x139e17984e68bb3 0x176e1e882f507ad) (w 0xa622eec28f0afd 0xb1c16085df806a 0x15d611d85748bc3 0x9622f1c3dd0b6d)))) (q (q (q (w 0xcfc2c445e5848a 0x17a616685c48bcf 0x162a2f5c3e70829 0x70426c45ed86e6) (w 0x17be139832089b3 0xec22f8c3eb0829 0x222f9c411072e 0xa3c15945f5802a)) (q (w 0x6ec11f82588bef 0x17ee1ce83ae8bf3 0x102a2fec0170641 0x28c17745ff87b6) (w 0xd8a300c31f062e 0xd8a1bac26906ea 0xa0c1d7460384d2 0x52c1b546058762))) (q (q (w 0xd3c1c6460784e6 0x182e060831e8c13 0x10ea2f7c0c50bdd 0x174c073442b8856) (w 0xdac13e83648877 0x183e0fe824a8c1b 0xd3c304829f0b91 0x184e139831e8c23)) (q (w 0x8ba30ac1d50461 0x18660b8861781f2 0x8ba30dc4070831 0x180230ec23f02ce) (w 0x7ca30fc25f04d2 0x6fc12d4621839a 0x18962d1838c8c47 0x532313c20b04a9))))) (q (q (q (q (w 0x18a61b28363003a 0xe32315c2f109b5 0xde4131462d8736 0xc9c19182628c5f) (w 0xdde1bb86028c63 0xcb6197832d04c5 0x158a197c20f04b5 0xdcc2db860385fa)) (q (w 0xbdc152843e8c67 0x18d61078400887f 0x18de18f835f03f1 0x18e610680c10802) (w 0x8ac11780a503a9 0x97c14185628c77 0x18fe0e581fa8c7b 0x7e417a835f0639))) (q (q (w 0x834060840107fe 0x190e07a85908c83 0xec22dcc5b907a1 0xc1c0fa46458596) (w 0x19260e6822c8c8f 0x16c2325c23f04a9 0xd3c1bb464d839a 0x19461f684148c9f)) (q (w 0x542329c26d06c5 0x284116465586e6 0x97c13386008caf 0x196e01982c48cb3) (w 0x1662316c2910c59 0xf6c207465d8186 0x198609782568cbf 0x156a331c20b04ad)))) (q (q (q (w 0xa541624665853e 0xbb4061831a8ccf 0xba41ee83ce8cd3 0x142415083ac8cd7) (w 0x117a336c2cf06e6 0xde42c5445f859e 0xb1a169c26305a6 0x177e13685090bbe)) (q (w 0x15822f0c2670bc1 0x9c41b44561853e 0xbc417742718296 0xc7c05185ca8cdf) (w 0x16622e5c26d068e 0xffa338c0a7013e 0xa1c2da467383de 0x13c4116467586c6))) (q (q (w 0x98c15583ac8cef 0x19e617c83de875b 0xd241ac467b87fa 0x19f6143838086b3) (w 0x63a33fc26f063d 0x81c242468182ae 0x1a0e1a78394840f 0x9bc18f82f109b9)) (q (w 0x69c12646858abe 0xbe417883ce8d0f 0x1a2e031819e8d13 0x11d2344c34f0d11) (w 0x6c40ce468d899e 0x1a461a384188d1f 0x1a4e0cf81730341 0xa6234ac1b7033d))))))) (q (q (q (q (q (q (w 0xa8414b4697853a 0x179234cc395071e 0x26c08945e58372 0xa242cb469b821e) (w 0x294115469d812e 0xaac2ae469f845e 0x42c0c0810c8abb 0xce614783388d43)) (q (w 0xb1a351c0f1022d 0x642352c26f00ca 0x180c1fd46a7827a 0x158e1be85628c07) (w 0xb7a354c1b10a65 0x19bc18f46ab853a 0x1abe05080088d5b 0xb1a358c1d307ad))) (q (q (w 0x18ac18f46978d2e 0x9ec13a462b858e 0xffa359c3210636 0x51c0fc46b58c62) (w 0x1ae60a6836a8d6f 0x9bc2af82f1063d 0x12cc16b84488d77 0xdaa35ec1a7034a)) (q (w 0x6a422146bf84da 0x1b0e1b683a28d83 0x1662172c2a505c9 0x18ae13685590c56) (w 0xc7a362c1bb0c95 0x86a363c28704fa 0x5c1b546c982b2 0x4f40c946cb802a)))) (q (q (q (w 0x97427c85e08d9b 0x1b3e1b983648bc3 0xe52368c35f02a1 0x1052150c38f0542) (w 0x15422346d3883a 0xb341d346d580ba 0x1b6602e81188daf 0xe3a36dc23d08d1)) (q (w 0x13bc24b46dd873a 0xd1c01c829689df 0xe3c0c18419045e 0x74c0b382a1072a) (w 0x1b7e1e883cf0152 0x1b861c78183045d 0x66a371c05d0929 0xc42fa46e582ea))) (q (q (w 0x7522fac19d0336 0x1b9e1178229080a 0x1ba6117869f0be9 0x57c11746eb82be) (w 0xf442ed83e08ddb 0x84e0f582128ddf 0x1aca1bfc6c706fd 0x5140fd46c785da)) (q (w 0x172c1fc86528de3 0x8a405086e68de7 0x1bde1a483848deb 0x1be63658149033d) (w 0xb7237dc05f0011 0xea615382830752 0x1bf60098019033d 0x100c1a946ff8d5e))))) (q (q (q (q (w 0xdf2380c3930722 0x1c0e1fe83ff050e 0xf7c17c825f0b79 0x97417145bd8e06) (w 0x98416f42e185c2 0x5e40bf819a85bf 0x1c161e1835285c7 0xeba383c02301c5)) (q (w 0xd740cd470986e6 0x1c3636a818e8e17 0x9d2387c2db04c5 0x1c461778601000a) (w 0x134a33ec3f90cf9 0x1822269c28704f6 0x168e1a784030b46 0x192a389c0390201))) (q (q (w 0x107c24b47158416 0x1c6610581f28e2f 0x14ca38dc2830701 0x82c200471d8306) (w 0xf1405481d68e3f 0x66a391c1f50e43 0x2840eb47258066 0x96a393c1f903e6)) (q (w 0x1c940cf4729835a 0x1cae20186de8e4b 0x95a396c11f0b75 0x92397c20f0482) (w 0xa9c1c9473184fe 0x1cd607785408e67 0x1cde11d80ef0439 0x1872304c4030c11)))) (q (q (q (w 0x100c344461d880e 0x15661a385588d13 0x1862397c12d0e5d 0x107c2ec4619880e) (w 0x155e20e85568e73 0x1aea352c3470d49 0x106c32f46bb868e 0x109e20e84268cbf)) (q (w 0x1bc239dc1630d1d 0xd1c32c46f1818a 0x177e1a385de8cb3 0x18aa2f0c3470bc1) (w 0x106c2bd462b868e 0x190619186408e7b 0x103a308c4030c21 0xc038473f883e))) (q (q (w 0xc9c32c406f80de 0x19661a3868480e3 0x17f2272c42509c9 0x5e40cd45fd8026) (w 0x1d0614e82968d0b 0x1d0e0eb800502a1 0x14ca3a2c275063d 0x4c0fc4747828e)) (q (w 0x1d2e0a387028e93 0x16323a6c0a707ad 0x1d2c0fc474f839e 0x1d4e01b85f48ea3) (w 0xe023aac38b06a9 0xdc2306c3650c1a 0xdcc1fe43718856 0x1d5e0a280088857)))))) (q (q (q (q (q (w 0x1d6622482cd0945 0x66a3adc09f01f5 0xa24013475d82c6 0x1d8616b81328ebf) (w 0x7d23b1c1bb0e29 0x101411547658182 0x1da60e686ee8ecf 0x3ea3b5c2cd0aad)) (q (w 0x51c306476d800a 0x1dc60d6864a8edf 0x3ea3b9c2f507bd 0x1dd634f822f0072) (w 0x1ba22b1c2fd0ac5 0xcfc2134777835a 0x1dee121822e8ef3 0x7d23bec1cd0ecd))) (q (q (w 0x5cc12c477f8186 0x188400c81f48f03 0x101c1c74621839a 0xc8413d855a8f07) (w 0xd2c1c2427b8636 0xe1600a87488697 0x15522adc1cd07bd 0x66a3a4c2310062)) (q (w 0x1d2411547858362 0x1e1e0bd87248e93 0x7d23c4c1cb0efd 0xe3a3c5c231013e) (w 0x51c3c2478d82fe 0x1e460a381f28f1f 0x1c7a3c9c3470589 0x19e4200467b8cf6)))) (q (q (q (w 0xffa1fec3fd0cf3 0xdcc314471f8422 0x1e5e02a81908f2b 0x128a3ccc159070d) (w 0x50c0f2479b851e 0xfac0f2479d87da 0x1e7e078846283cb 0x1a8a3d0c1250891)) (q (w 0x1540c747a380aa 0x59c3be47a582b2 0x1ea617c83e08f4f 0x7fe0ff81270495) (w 0x1eae05d80bf0011 0x6423d6c05d0945 0x107425947af80ba 0x1ece1a384a28f63))) (q (q (w 0x923dac0550231 0x127203ec28500fa 0x9620d5c4730356 0x7341e944738366) (w 0x8d410282488f6f 0xcf408742058826 0x92602984e8846b 0x1d223dcc3b70e4d)) (q (w 0x5bc0ce474982d6 0x14be02f852e8f77 0x1a4a3dec0670339 0xfc412547bf80d2) (w 0x68c39c43f1881e 0x8e420f824a881f 0x1f0e0bc87088f83 0x1de23e2c0f50439))))) (q (q (q (q (w 0x178c131423b8476 0x160c16c82db065a 0x1f1e00a81528ef3 0xb123e4c425049d) (w 0x1cb2162c4cb05ca 0x69c39c42e581de 0x8e420f860e8997 0xe6414787988f97)) (q (w 0x14e415582628f9b 0x100c34145398762 0x1f3e05481d28d07 0x67a29cc2f70a71) (w 0x1f461248147081e 0xe4a1f8c3f10829 0x18ba3e9c17302fe 0x18be1d883b30742))) (q (q (w 0x18bc387c2d90e1d 0x1f5e02580928fab 0x1adc0f987250dfd 0x17427446ff828e) (w 0x1f6e02c818e8fb3 0x185a3eec00f01cd 0x105c2eb461782d6 0x60c0bc822e8fbf)) (q (w 0x1f8e121822c8fc3 0x69412647e5882e 0x1fa61a782a08fcf 0x1cfa3f5c39f0725) (w 0x5ec384473f87b2 0x6f43ea47ed8306 0x1fae0b387ea8fab 0x923f7c0690341)))) (q (q (q (w 0x5cc2b847f18512 0x14522b8c4170c96 0x6bc0ce4515882e 0x81c22a47f382be) (w 0x80c22c42078402 0x133422442018402 0x47436a81168407 0x26c059445581da)) (q (w 0x133612f802301ce 0x26e04d83010165 0x1dd40ea83c30729 0x2ce20b822b0d3e) (w 0xec41be835b0639 0x13340738087010a 0x3ec05380bb0256 0x14f40c18039071e))) (q (q (w 0x26c20b81670166 0x162425840858256 0xffc04284a308d2 0x4ac29d832b0a02) (w 0x2161a3847108aa 0x1b5424b815b0891 0x90c117847102ae 0x4dc0428347082e)) (q (w 0x21e02e86a2810b 0x1f8204dc3010ba5 0x1a8c23240b3882e 0x11a21adc6e302b7) (w 0x11c408e84a3010e 0x2161a380850256 0x11c408e8203092d 0x21e04281fd0e2e)))))))) (q (q (q (q (q (q (q (w 0x4ac24b853f08d1 0x47404281fd010e 0x21e13a831c810b 0x80e25b85eb08f5) (w 0x8f41f844558e2e 0x216042845487e3 0x542236c6a308d9 0xcac32080af0fba)) (q (w 0x133610680c103f2 0x4dc29fc3ff0ab6 0x21410687650656 0xd7c177831c8d3f) (w 0x39c01081510c82 0x7341ff81f90136 0x1d9419580c10a02 0x83429b869f0256))) (q (q (w 0xd3c377409b810a 0x15b40ab86cc8a6f 0x3dc00446418efa 0x1f940a585028d3f) (w 0xf940e6856d095e 0x12dc2bd8415096a 0x30432046cd8182 0x108c36680848c83)) (q (w 0x119a366c1370136 0xfc629d84ad07e2 0x19043b282330c1d 0x8f432f46e3839a) (w 0x11b437184b508d2 0x11b629d842300ba 0x12d21f8c42307e2 0x4741f846e38af6)))) (q (q (q (w 0x21404d8471068e 0x4ac1ad86cd0256 0x4741a384710d9a 0x26e0778116810b) (w 0x128a1f8c6a703f1 0x87a366c48b0fb2 0x474366418b8316 0x2161a3808508e2)) (q (w 0x1db23ebc1bd0fad 0xbec2e9476d8006 0x1dea3eec0e901c2 0x1f723f0c41702ca) (w 0x2f42e781f9001e 0x181435583b0817b 0xc00281008b9f 0x1f5e16b87d68d57))) (q (q (w 0x42a3eec0f508e9 0x1a6c38947e5809a 0x3e43f047f5855e 0x7760ee87ae8fc3) (w 0xf8c25547f7849e 0x3c368831c8957 0xffc0fc80e90e42 0xcac10685010eca)) (q (w 0x107c20a46d18182 0x1fee01f808e8ff3 0x11223fec7170829 0x69c0d284b30ef2) (w 0xe7425847798346 0x1ffe0ab8159030e 0xc723fbc7f70829 0x145428187ab04e6))))) (q (q (q (q (w 0x18a41e183c1045a 0x1eae195841707f6 0xe6425881670a3d 0xdcc25983a3072e) (w 0xfac25a87ab06da 0x90c23d83e7096e 0x1fdc09184690ffa 0x128c02e8551095e)) (q (w 0x1c5c23d8471068e 0x12bc3bc84b48f57 0xf9c1f683eb096e 0x59c1ce81868ef3) (w 0x1de420a47f78096 0x11ec23887170f56 0x156c1ff47ab8916 0x12dc195853e9003))) (q (q (w 0x7f425a822d07c6 0x93c320846901da 0x934119823d022e 0x128c02e8417082a) (w 0x1d9211ec471068e 0x83426683ff0ab6 0x140c3f144cd8656 0x12bc0e6856d0296)) (q (w 0x12dc1f183e5096a 0x48c2348415099a 0x30420b8717047a 0x7e40078654847b) (w 0x83428084b301d2 0x30421184250656 0x1eac11e848a8847 0x7e405e8654847b)))) (q (q (q (w 0x3041068501099a 0x12d41218640817b 0x174236841507c6 0x12dc24583470946) (w 0x3407c807288db 0xec404b80930166 0xd841a840b38096 0x7342b685db063a)) (q (w 0x135413184b505d2 0x2cc16c82db0af6 0x48c23482430fee 0x105c05e84b708da) (w 0x11240d18423068e 0x8f40d384b3034a 0x1eac060808508e2 0x1fd408740b38916))) (q (q (w 0x1824308829d017b 0x19ac131839f00a2 0xd3c1a384170c9e 0xb662898430847b) (w 0x8f436f853b0e7d 0xb642a184b5069e 0x105c23d8551095e 0x13b42588219010a)) (q (w 0xd1c251805d0472 0x8f623880b301ea 0x87425a81c10a6d 0x10541f284af07c6) (w 0x86420b86d1096e 0x17411c84ed0962 0x11c407a83470946 0x98c0ba82a085b7)))))) (q (q (q (q (q (w 0x12d4327834f0cd6 0x8f42a88543095e 0x12c416d847b05b2 0x174042841709da) (w 0x3d423883470946 0x8f605982390e2e 0x14ca16cc7790ff1 0x1ffc25881850a3e)) (q (w 0xb6e10f815702b2 0x14cc0ac851f0961 0xb6c0c18175043e 0x1b4425b857b096a) (w 0x69c25982d908f6 0x1c5c11c823d0346 0x3d410c8471010a 0x17ac25b40858166))) (q (q (w 0x8f63cd84b08167 0x18ea16cc4170d31 0xe6c2e042db882e 0x129c1cc84a88847) (w 0x11b638287028863 0xe3a266c183075d 0xf42289c41702ea 0x14de20b83cf0f9e)) (q (w 0x882042c085092d 0x73c004453f82b2 0xfac1f4847c8ab7 0x105c11f822c88fb) (w 0x182614785e88b83 0xc72275c4eb0829 0x392320c0bb05da 0x212327c3110606)))) (q (q (q (w 0x3bc2c846998a0e 0x22404082ae8da3 0x12440ac84c08103 0x2ce29080b28113) (w 0x13b236fc47b065e 0x6fc39fc44900b2 0x1de624586df0346 0x4c423486d50135)) (q (w 0x155a3d5c11d025a 0x68c0dc87cf8eb2 0x1eac3bc84b30dbe 0x128c23880850916) (w 0x1dac22446df8962 0x1eae0d181b90ef3 0x17e4259823f04b2 0x1b7c25884a3010a))) (q (q (w 0x4b42f384688dbf 0x21425184b10dbe 0x30421d87648dbf 0xfc606083f08877) (w 0xfc2311c1310c45 0x141a1f8c4710daa 0x1b0424847e3825a 0x6ec104864a8d83)) (q (w 0x12e61f484b88feb 0x111e25481a9088d 0x47409686d108d1 0x1fde0d184ec8da3) (w 0x112402c86d104b6 0x122a02cc2090c46 0x21423880590fea 0x1b4422440598962))))) (q (q (q (q (w 0x128c104825b0262 0x1cfc24581b90da3 0x21424586d10346 0x11c436f84a30962) (w 0x109e29d84268da3 0x2142d282550466 0x182630484488e7f 0x12cc36887ab0e7d)) (q (w 0x82425184b100b2 0x118a02cc0850dbe 0x173c29e46a38d46 0x1a8a2e7c417073a) (w 0x1b5408e86d189d2 0x1a64096813108e2 0x14841014699810a 0x1a6439fc20f0dbf))) (q (q (w 0xf9c2494699810a 0x4b412c47ab88ea 0x1a0c29947f58482 0x59c1ce82db0eea) (w 0x192c1078417047e 0x21402c81bb0fea 0x1dd43e947f98d32 0x169411f825502ce)) (q (w 0x1a640428059082e 0x12cc3ac82b28b4b 0x36c00f82650946 0x53c14f80bf0226) (w 0x1bc14682970012 0x1f4c07b82db0a3e 0x59c0be817f0372 0x4b430c87f50c3a)))) (q (q (q (w 0x1fe42d2823f082e 0x36e04280590d32 0x4c425185910891 0x1dd43e98259023a) (w 0x105c0b3861d01da 0x21402c823f01b6 0x5ec2e740db8d32 0x48609084688567)) (q (w 0x36c10486230565 0x1122159c08500b2 0xb6e25184b30bd2 0x96c098853d051a) (w 0x82420b82b302f6 0x166042805901b6 0xfc2159c6d50321 0x9540d182570262))) (q (q (w 0x21406d820900b2 0x216321844880b3 0x131202cc34700b1 0xec206dc48107ce) (w 0x10c420841318ec2 0x43c17f80b08413 0x133c24442ff8212 0x4c2b643f18db2)) (q (w 0xbe617c831a8823 0x91412a817d0221 0x131614f803c8903 0x9522d2c2450cc1) (w 0x4c22e7c1bb099a 0xd022f4c2450306 0x4bc2f24619854a 0x17841e385b48bcb))))))) (q (q (q (q (q (q (w 0x169c20c859904da 0x12341f28492878f 0x188e02080908bc3 0x45402a80f50885) (w 0x31400446438232 0x150423346618186 0xf8c1f284bc8a83 0x1a661f484c6897b)) (q (w 0x19ea228c3e308a1 0x187c2da467b8416 0x12fa30fc26d0cea 0x16f225ec4bd0d32) (w 0x12f420a44bf8416 0x12ae25584ac897b 0xc7a256c3e90975 0x914331467584da))) (q (q (w 0xd443b44699825e 0x47428347618f4e 0x141628286628ed3 0x740a84663823a) (w 0x16c43a187268eeb 0x10641e486ca8e87 0x24c14280268f4f 0x9142924285811a)) (q (w 0x1f6006807c8a4b 0x6aa3dbc4050f6d 0x10142cf41ab8312 0x1fae20387ea8b3f) (w 0x1ed23f3c1290fcd 0x101c37047f58252 0x187e1a3861e8dc3 0xb7a31ec2810c79)))) (q (q (q (w 0x5c35642df84be 0xe6425846ad8bfa 0x1ffe0d4876a8ff3 0x22401c4cf0915) (w 0x5b437448058396 0x48422446e9880e 0x1436122850c8243 0x6b40a386e504b1)) (q (w 0x6d438e851c900f 0x1bf43d381fa8e3b 0x1e9e0da8147033e 0x11a238ec71d08e1) (w 0xf942574809823e 0x203625b880b882a 0x952407c1630339 0x12c2408c245035a))) (q (q (w 0x1cd6234848b0e6a 0x1e8e23187a30885 0x169c2ca873508e1 0xf2430648138dc6) (w 0x7ea40ac14703e6 0x1dbc39283c90cc2 0x10640a3881504a6 0x205e40686e31026)) (q (w 0x1cd623885a70e69 0x9b41b481ef078d 0x205c4038812878f 0x13243b54813901a) (w 0x12c425184b30892 0x1de4259476b825e 0x9640d184b10946 0x1794120861b0ed6))))) (q (q (q (q (w 0x186c2ca83550c3e 0x12c23b5c813101a 0x12d42d387798f4a 0x12cc22484c90af6) (w 0x11c4409812f0916 0x1f3c258457b8ed6 0x1c6c12e85de8f9f 0xf1e2d383c70702)) (q (w 0x20342d385070f9e 0x6a43e6844c8bbf 0xf1c2ef86c1088e 0x11c440685a70a0e) (w 0x9640d187a48353 0x1244260844f048a 0x17942d384710352 0x204c3b5857b0dc6))) (q (q (w 0xe2c0d6819a8353 0x51c3b7841906aa 0x19821c5c1a9101a 0x201c12983c78e4a) (w 0xe2c1e4881503f6 0x6a40a384190ede 0x13a20d4c4b7101a 0x4bc245844900aa)) (q (w 0x111e37184b68717 0x1cd2226c4e70b41 0xe2e238811d0716 0x16541c585250e69) (w 0xf521c5c1a9088e 0x13e413182e905f2 0x7bc0f5837f0766 0xd4435483a10d0a)))) (q (q (q (w 0x62425e85a70e3a 0xbe60d4838b036a 0x1d5435f86cb00d9 0xbb432e437f8832) (w 0xdfc3d3800900da 0x5d41d8825900fe 0x66c0cf872502f2 0xe2c0da82f9028e)) (q (w 0x12415741a98352 0xbe62c8844a8093 0x1122079c0f30671 0x73c3bf43398fb6) (w 0xe2e02f87ba86ff 0x254048803f0269 0x25408280908767 0x72c0618566820b))) (q (q (w 0x8c63408230889f 0xf4a25ec0610ccd 0x8c04744c185d2 0x15be202856e89f3) (w 0x1d122bdc7a907a9 0x177e177825f05e2 0x1aca32dc03b0cb5 0x2a42d945df8bbe)) (q (w 0xb0622f82c08b67 0xd0232ec0a50e99 0x136410e466789ce 0x5143df44d98496) (w 0x1aa60af81a08d03 0x1435d82ef0abd 0x1ab600286ac8d83 0xf341b4867d03ed)))))) (q (q (q (q (q (w 0xd416341f78d7e 0x142e0d6850a8e37 0x1c760e782ed07ad 0x188a39ac7390911) (w 0x83421d4623837a 0x1d1613e82748877 0x10b22e5c5cb0011 0x158c2b2442d838a)) (q (w 0xa6614c82c88ac7 0x11da3a6c3e708fd 0x4c18f42018402 0x8ec24d4477802e) (w 0x118a11dc49d08ca 0x1626244848f0b12 0x161e258879b0b0d 0x161a3aac7a108b9))) (q (q (w 0x1dfe201876b867a 0x1e8624b812708b9 0x1dfe202877f0915 0x1162328c65108f5) (w 0x114a232c465023e 0x1d342614453824e 0x1d3605b84ce8987 0xd023d2c77f0831)) (q (w 0x17ca3d3c25d04be 0x1c5c19e87390346 0x7043e245f38472 0xd0417982fd07a6) (w 0x17ce11c85f3054a 0x17ca3d4c0170011 0x4413a45f38efe 0x199a3ddc31f01d2)))) (q (q (q (w 0x1846308834f0556 0x73c00480630e75 0xd0417982fd07a6 0x6de0db84230716) (w 0x1eea211c39d0761 0x6dc10680c100b2 0xf941f684b708f6 0x49c20a84af08ba)) (q (w 0x1e9c2f9811d09de 0x1dfc3b586110e2e 0xa9427a41b7892e 0x11361a4844c89eb) (w 0x17ce2f685e30c31 0x139c1a081bb09e9 0x474292461986a2 0x1576152855c8ccf))) (q (q (w 0xd0421185e505bd 0x6dc1a181bb09ea 0x1d3422e41b78ed6 0x2840434423825a) (w 0x15741a0473b800a 0xed4197869c8abb 0xaac15281bf025e 0x1cec0e943b5855a)) (q (w 0xbcc17e83d30ba2 0x12841f284988d3b 0x12dc291880a87cb 0x1dac0db877f0c22) (w 0x47409782f88943 0xcf4308858685f3 0xfb423c473b8efe 0x28421a44a5894a))))) (q (q (q (q (w 0x1d361068764886b 0x12842b2833d0ae5 0x15ce0db87a70e76 0x15ce2b98239092d) (w 0x107e20e841f0939 0x7d22b9c1b70ae6 0x105405a84a50416 0x9623b2c11d099e)) (q (w 0x1d943ddc2450fa6 0x82c40885b08ecb 0x10541f684408f7f 0x47407a82f90b22) (w 0x1d943dd87bf025e 0xa7c2c3838d0786 0x159434e82630556 0xcf439d83430f4e))) (q (q (w 0x15cc0db82190efe 0x6de0db87b10942 0x12ca17cc12308a5 0x1c5c40544418ff2) (w 0x6a428d4453896e 0x15ce32884ae8943 0x1432252c4a50829 0x18442294651825a)) (q (w 0xcc402c86510ed6 0x1e943d3877f0686 0x14e2229c1b705ee 0x1d4234ec43f0fa6) (w 0x7f423881f50e0a 0x1ce423d84ff034e 0x12cc11c812703fe 0x1c5c34e849708ba)))) (q (q (q (w 0x1844229832b0616 0x1dfc332876b071a 0x1e941a082ab0f4e 0x11c234ec1b705ee) (w 0x14e40d181b50e1a 0x11b40fa43b5876a 0x10742b9446d8416 0xed423685398966)) (q (w 0xe341c981570d3a 0xaac229876b0c22 0x1e9c1a0843f0cca 0x1dfc3d2830b0686) (w 0x11c20dbc1b705ee 0x9ac1a243b58fb2 0x3ce079846884d7 0x48e24b812308d1))) (q (q (w 0xc6c35880a107ad 0x114e30786b6868b 0x11b605680bb01c5 0x3ce25880f30945) (w 0x183e24b87c90965 0x167a239c12f08e5 0xbe4232469d87c2 0x1b540d5818e85f3)) (q (w 0x119602e84fc831f 0x102e1cc841d0815 0x122c08181070dd9 0x19de30b8676820f) (w 0x1bb2382c1b70915 0x524345470d8486 0x140c12186768d17 0x17b421f85f28e77))))))))) (q (q (q (q (q (q (q (q (w 0x1d9627885d68be7 0x1dae0a580c50ad9 0x1df432480370d3d 0x11543b582430f77) (w 0x1c141a1877f0f7f 0x1e9c2ae47c98be6 0x1f241a8877f09ce 0xd040d884f48abb)) (q (w 0x1dfc3e4835109ce 0x1f3e38b84a48f9b 0xbfa3edc7170ae5 0x1f243ed47f98272) (w 0x16e618385b88fb7 0x167c32683f50b15 0x1c141a082a50fb6 0xd44273855d0f9a))) (q (q (w 0x14322aec77f0f92 0x41e0db877f020e 0x192c08186490429 0x106402c81bb0a4a) (w 0x41c3bf87050482 0x1862083c3430aba 0x15743bf81070be6 0xb9c22685dc820f)) (q (w 0x12242478491086e 0xcdc116444d867a 0x185c34f86768abb 0x17ce188856c8b3f) (w 0xd0c08387bf0899 0x12ca226c77f036e 0x1aa230bc4b10bba 0x9cc0a4831d0026)))) (q (q (q (w 0x90c2ae46198e76 0xcf430c82e7079a 0x186602981168abb 0x6bc07681a109de) (w 0x524376815f030e 0xaac15682430b3e 0x1576245855d0c62 0x19de139814906d5)) (q (w 0x6dc245855d0e76 0x15763bf8343089a 0xcda30bc3490c2d 0x185c2514337867a) (w 0x1c5c1044617820e 0x1a7e3b587ba8413 0x13c239dc3c50e3d 0x140c116822f02ca))) (q (q (w 0x8b23e4c48b0f7f 0xb9c05f83370e76 0x122c3e485a90c26 0x122c121848b0d3e) (w 0x1cee28187648d3f 0xf142ebc3370bad 0x1c7c00c831d05ce 0x122c139876b06d6)) (q (w 0x1a7c02c87e10e76 0x119422e469f8916 0xbfc08e871f88f6 0x128c39d8503000e) (w 0x1cee19587bb08e2 0x125c22e81270e3d 0x1dac23884a30e3f 0xab619582ad0e76))))) (q (q (q (q (w 0x824195871f08e1 0x7342dc85768413 0x1a7c15682330412 0x185c27383410916) (w 0x1dfc19e844d0aba 0x8260838343036e 0x572156c2410f7d 0xbb421480090052)) (q (w 0x139c2d086770872 0x15fc1c38349069a 0x123c248828f0732 0x6241ab83b70912) (w 0x5241c083688053 0xa4120859f04e6 0x6dc156848a8053 0x5761a182090efe))) (q (q (w 0xc8417b80bf0661 0xb9c19b42ad8b52 0xcc63d38273055a 0xcc411683cd0b69) (w 0x1dfc0db848b0482 0xd0c3d38273055a 0xab60ae81070412 0x15ac08182150ae1)) (q (w 0x5743b582ad00b2 0x1e9c014848b0482 0x41c1a181b70efe 0x40c28640298412) (w 0xce20aec2410dda 0x8bc0ab84b30992 0xab61208103025e 0x1d54198c0ed022d)))) (q (q (q (w 0x9640b985e5045e 0x1cbc120805d055a 0x5760ae84710946 0x1dfc10480290916) (w 0xa60838343036e 0xcf42448437091d 0x82434e84ea8413 0xb9c0838523036e)) (q (w 0xd443bf84e70b42 0x107c2b942098052 0x175a156c1070052 0xab40e6857705ce) (w 0xa41a881b70916 0x6dc245815d0efe 0x8243bf81070686 0x18442f084148053))) (q (q (w 0x124c20d80290efe 0xa7c28b4107836e 0xbdc2d7415d8556 0x1484275420985e6) (w 0x1dfc0148611055b 0xce614f87ea866f 0xbf43db434d8682 0xa41a6c34d05e6)) (q (w 0x1592083c107066e 0x1e9c1a0863105fa 0x11c438f87ce866f 0x1f6c19b815d00b2) (w 0x184408381b70916 0x5763d2877f0052 0x40e30e81030a49 0x1c140818339066d)))))) (q (q (q (q (q (w 0x1844083834302ba 0x1c12081c77f0052 0xa60818029069a 0x12ca081c05d022d) (w 0x1df2083c4b10c12 0x1c420aec649006e 0x6de01485af0412 0x8261f383eb098d)) (q (w 0x82424183e30909 0xcde06180088413 0x19e219cc1fb0de2 0x10ba1a6c42b06e6) (w 0x1aa423843698f0e 0x106e0ce8470870f 0x171a20fc64707a9 0x6ec317433f867e))) (q (q (w 0x10ae05a81188853 0x67221bc7630e85 0x1e7a21cc19b0f8e 0x172a226c115099e) (w 0x142416880610c62 0x4c35644838ab2 0x123e0af8186890b 0x42a263c7730b6d)) (q (w 0x104c12744e7807e 0x145e078872c89d7 0x11c2292c28f0569 0x15760fe81a30dfe) (w 0x92a2b5c0530231 0x92e12686870aba 0xdaa2aec2f505dd 0x30c175457f86aa)))) (q (q (q (w 0x244025813485d7 0xd1c062867e8b3f 0x16e602e82b68b6b 0x123a024c3a10091) (w 0xb721d0c2430096 0x167c04a448f853a 0x171e1ce87088b3f 0xdc22ebc3470ce9)) (q (w 0x10fc075415582aa 0x3d408d40eb8216 0x20e041811286e3 0x1fea08dc05d0235) (w 0x1c3a9460980c2 0x42c06e80968c23 0x1b42aa4617809a 0x19d602f87f28c8f))) (q (q (w 0x1fbc33cc0670011 0x49609284588cff 0x116620b81cb0f15 0xada34ec6970591) (w 0x155411442b7859a 0x8ac0bd819a8d3f 0xb3616682b48d53 0x6a356c14706d5)) (q (w 0x1741c3401b8296 0xa3c19d438780a6 0x1c1608e81148ddb 0x1122388c2cb0bed) (w 0x684238471f8ef2 0x80610382008e5b 0x125a103c2cd0889 0x15408b42cd824e))))) (q (q (q (q (w 0x11ec0ff845c8e77 0xa623a9c717092e 0xa6632a801d0006 0x1d961c6829d0b91) (w 0x12a23bcc1b10dd5 0x6b40cf441d883a 0x1dfe20b87e88efb 0x19223c3c2d70761)) (q (w 0xeac3854649880a 0x1c2e056810a8757 0x13aa3c5c241045d 0x8fc3bb41dd83ba) (w 0x1fb43bc44eb82be 0x60c0bf86e88eef 0x75605481d48dd3 0xb623cfc5070e2d))) (q (q (w 0x3d424847a5869e 0x141610585048f4f 0x12d23dbc7b10829 0x27c32b47bb87d2) (w 0x1c1e09587068caf 0x1ee073807b01c9 0x20a072c0f70211 0x173425f40838116)) (q (w 0x1b140dc806f0ee6 0x7342e8864b0ee2 0x15fc25f408b83da 0x1ac018861d061a) (w 0x192c3b886c50372 0x7b400981f1039a 0x1eec20a408b8116 0x13bc029842a81cf)))) (q (q (q (w 0xa1c40044bf80be 0x7341fe837d04be 0x12fe04584be850f 0x96a2bfc0c51009) (w 0x4743aa87a10372 0x14ae29584ae8c3b 0x1cca3dfc7b50891 0x101c36e4733853a)) (q (w 0x1eee3dd84ae8dbb 0xd343b187c78ffa 0x6821a6c1ed039a 0x12fc2bf816b03e2) (w 0x20020b5c4710afe 0xfc08480af019a 0x187409184ef01f2 0x7b42bf811d04ae))) (q (q (w 0x44402c80b0897f 0x2d436c84a28c3b 0xffa25fc4bf02d6 0xd6a2aec66f0aba) (w 0x8cc09184b30d0e 0xd340b584bf0f62 0x89c3bd84bf047e 0x5ae25f8223044a)) (q (w 0x89625486870929 0x12ca1adc6db092d 0xa0c24744bf8eb2 0x156414a8354891f) (w 0x73414386db8d7e 0x15fc045816b069a 0x12ba045c1ed03e2 0x1afc3dd40e781ce))))))) (q (q (q (q (q (q (w 0x22c38b81f1082a 0x5ac30d81cd06aa 0x1b82045c16b068e 0x5ae20b81710a9a) (w 0x10600180410509 0x11241a385910945 0x95c0dc80ed023a 0x5c611f864b0ae2)) (q (w 0x82c29081cd088d 0x5b43c1434d82e2 0x5c61058170888f 0x1d84257834b0969) (w 0x140c29d434b882e 0xedc2ff83550036 0x17040b384b10696 0x8fc20b822b02ae))) (q (q (w 0x1bba00dc171069a 0x110400d84b50dee 0x8ac0b384b102ae 0x5c41a68417047e) (w 0xd74330856c8037 0x14cc37184170dde 0x5e428a801b075e 0x8fc20b822b02e6)) (q (w 0x5c4290834d02e2 0xa200dc171096e 0x26a0b8c4170d22 0x5e43a3434b80a6) (w 0xd2a1a6c77d033a 0x96c2aa8469023a 0x6b410586271022 0x202a1a5c01b0916)))) (q (q (q (w 0x6b40ba819b028e 0x14561a58523096e 0x20340a382490ef9 0x148c28a8259023a) (w 0xd2c00d848b035a 0xd360d6834c8a2b 0x148e25185250961 0x66c16582bf02c6)) (q (w 0x14c0d687470762 0x14961a58515069a 0x60c12c811d09d1 0x14c00d848b0a4a) (w 0x6b41a58515069a 0xe34146833e8697 0x164c234433f882e 0xe363ec87b2869b))) (q (q (w 0x145600d87c50915 0x82c12b811d0719 0x6c1a584710916 0x13243cb42578466) (w 0x4742c9438d8892 0x6e42f2825b08d2 0x6c2458471071a 0x7cc09e834b0966)) (q (w 0x14540e081f5016a 0x1cda12bc20b04ae 0x11a42d885158382 0x6ec12a82450fda) (w 0xd2c00d848b04ae 0x47c04d42578416 0x47e22e848b08d2 0x1f62292c4a300ba))))) (q (q (q (q (w 0x128c29285e50eaa 0xd1c23880590916 0x122a292c01b0696 0x1d6a079c53b01e6) (w 0x11c22b6c50f0e92 0x9dc0aa4571835e 0x9de1f9841e82ab 0x16f41df834b0831)) (q (w 0x82c0fa87510d6e 0x10343a5441f8352 0x169c21885150e32 0x9542de84670466) (w 0x82c0d688110dfe 0xcda206c4890352 0x95437e855500ce 0x10340d681a90416))) (q (q (w 0xa74163440d883e 0x13240c8441f8592 0x4bc22641918966 0x6a405a8505023a) (w 0x2d408e87be8863 0x82c28384710862 0x14540fa44318352 0x1414097848b08d2)) (q (w 0xe340d4820b0862 0x10c40fc813d0966 0x103423881a90416 0x3442f4438d8f62) (w 0x17440dd879f04aa 0x1c640fc80a10a6a 0x14841c684190416 0x10c60dd825a881b)))) (q (q (q (w 0x3440dd85e90c4d 0x106405085350ba2 0x1c640fc84310352 0xe3420681a90416) (w 0x169c167829881a3 0x195421b83b1070a 0x189c2e787ed0306 0x6a214cc1bb0416)) (q (w 0x34414c81a98a42 0x6a2068c4a3071a 0xf7422f42998416 0x1c0419685d10812) (w 0xec409882cf057a 0x20440ba85550306 0x1bfc28e81a90832 0x128c0da829904b6))) (q (q (w 0x346292838d01a2 0x4c610582870b61 0x19ea143c01b0831 0x8fc31381a30d86) (w 0x186c2208287080a 0x6c0d487b10966 0xd7c1be428781a2 0xaf604581f88533)) (q (w 0x3421c6c20b0e32 0x6c0d482870ec6 0x1c6c160401b81a2 0x30c19040d188be) (w 0x1042061c26d05da 0x5d42b74287802a 0x101432b80088583 0xb061608648881b)))))) (q (q (q (q (q (w 0x7ca208c7b50889 0x149438b41f3857a 0x576202815c857b 0x113a21bc1670db9) (w 0x104c250444f800a 0x145621286868943 0x9aa0aec15d0819 0x49c27e426b84ba)) (q (w 0x10363748446824f 0x92a21dc32b0875 0x4ac30b424b884a 0x7de0fb8598884b) (w 0x89213bc3f904ed 0xd741c84225883a 0x1a3c01a8701075e 0x6c40b1819b073a))) (q (q (w 0xfe6210859c8723 0x1a920fbc26d03ed 0x14c34e441d89be 0x111e09687808843) (w 0x6a22b7c3c1062d 0x17404d41a98a4a 0x17440784708137 0x3b411a452580a6)) (q (w 0xa6211ac33b066a 0xdb436b427d84fa 0xcd638a81a88533 0x1dd41e281f10641) (w 0x1c0c2de82570b62 0x14122bfc1a90416 0x2d436c8591823a 0x82c00d857f03f2)))) (q (q (q (w 0x11222bfc4710352 0x169c25887ff0d32 0x1cdc23482570e4e 0x1c641c681c10916) (w 0x12cc0d4820b0036 0x9f4190438d88e2 0x7c40e7867b04ae 0x95e0d4820b0b66)) (q (w 0x17408c85910351 0x2412b81f5016a 0x11c42bf838d0296 0x95e0d4820b0036) (w 0x1adc35783850d25 0x6a410581470f22 0x95c0d686fc84fb 0x240d4820b03f2))) (q (q (w 0x82c38c81f90142 0xcdc0fa43858352 0x51420c85bd077e 0x9f410583850e06) (w 0x95e0d482570696 0x6a13ec7210e05 0x1e6c2e24337810a 0xcdc245434b8562)) (q (w 0x11c436a8190866f 0x64609e801b0562 0x6a4105833703e6 0x6a410583370ee2) (w 0x4c609881a8866f 0xcdc09881b30669 0x95c02f850a8263 0x4bc1a641b3866e))))) (q (q (q (q (w 0x82c0fc8505016a 0x6cc0a8848b0352 0x95c00183370262 0x4c60d4820b0cc6) (w 0x82c1c681ad0dfd 0x6420d9c1310352 0x64609881b3028e 0x11c409e87af0035)) (q (w 0x95e09881b3028e 0x68c12d811d0135 0x11a4245801b04ae 0x6a410581910b4a) (w 0x4c40d9814708e2 0xcd40d187ae8137 0x4f40a384710136 0x26e00d81310366))) (q (q (w 0x4c604d87630351 0x6a0c8c05d0a8d 0x4c4245811d0fb2 0x6a4105809b0862) (w 0xb7c21d81328263 0x60c1d8807f00fa 0x6c15888110aaa 0x11c40da825b0a3a)) (q (w 0x26c0d4820b0262 0x8743f384428037 0x1c5c09c810b01da 0x125c02c85b10382) (w 0x13d403ec4710036 0x164058870f04c6 0x8cc29a83dd0832 0x60c0bd83b10302)))) (q (q (q (w 0x16c43a181cf048e 0xf3a04dc01b0fda 0x4ce20b81318606 0xd44380832309b5) (w 0xc402041338266 0x122c36484b08083 0x5d411981330b4e 0x60c0bd83b10382)) (q (w 0x1fb42d8874308e2 0x26e1bc809b07fe 0x1fb4326801b0f8d 0x60c0bd83af0136) (w 0x1c041a881308137 0xfcc0ba87ed09b6 0x5ec1d88419075e 0x17c2ad41318306))) (q (q (w 0x4c417882df07a6 0xfcc1d88419057e 0x4c60c1817b075e 0x12c4251834b0891) (w 0x5143f686b28267 0x19e40bd81750336 0x9dc0f881cf0796 0x4c420b840306a2)) (q (w 0x66c0a283af0fda 0x60c04d81750d1e 0x117c1d8413182f6 0x6ce387806c8353) (w 0x6ca105c1f107ad 0x6ce0a283ff07ba 0x1c8a105c20b0639 0x82e20b820b0622)))))))) (q (q (q (q (q (q (q (w 0x82c20c83bd0b5d 0x6cc1c8835107fe 0xffc1ee84fb0352 0x51430287ed0262) (w 0xec40ba868f0336 0x4c60bd81830136 0x101422c87490011 0x5140988595039a)) (q (w 0x26c0bd81750336 0x4c609c86a08137 0x13bc0d4c6d509d1 0x6c09186d08367) (w 0x876404845c8417 0x95e2a7878d0339 0x6c41d887410725 0x96e1ce81630722))) (q (q (w 0x1e9213bc2430dd5 0x1d942e142b182c6 0x1722150c2a10736 0x13a424542bf873a) (w 0x47408682f885bf 0xcd60a9842e85e3 0xcde24585ab092d 0x44a1a5c04b0221)) (q (w 0x3f608080fd005a 0x125a1a6c01b0405 0x122c07a834d0af2 0x19ac29085db0382) (w 0x19ac36f434d882e 0x105c2ed834d039a 0xf3c1f9831c869b 0x84c32785a086f3)))) (q (q (q (w 0x19d427585d3026e 0xd3420b87e106d2 0x19d4083413780b2 0x16409b840d0eee) (w 0x241a384a3082e 0x87408a410783a2 0x74400487e10a5a 0x11ec083845d016e)) (q (w 0x17941664107839a 0x145c36c84690eaa 0x11ec09bc45d016e 0x16423882138946) (w 0x7340838677059b 0x59c3d24107868e 0x12c21b4c4170a9a 0xda41c2c4a30dda))) (q (q (w 0xf5c17387df01da 0x41e1a38417020e 0x6bc0bf82e1055d 0x1ae40b0802d0bea) (w 0xda635587130202 0x58c0ba861d08d1 0x1dfc1cf833f0546 0x122c07a83850b46)) (q (w 0xfd413181f506d2 0x5c41a3837706e6 0xc441738107069a 0xc3c1b183d105da) (w 0x105c377841707ae 0x2440d487a2867f 0x5fc1d482f10222 0x5a4017851f0306))))) (q (q (q (q (w 0x6a62d1854d0a9e 0x44c01880910271 0xea407980918222 0x5c41a3817f030a) (w 0x3ca1b4c01b00b2 0x40c39a40f3868e 0xdc08e81870346 0xda4088811301da)) (q (w 0x11c424b8171068e 0xda607980450036 0x110a1c6c7d90921 0xe341d8870f0366) (w 0x128c12681a7034a 0x1d5402086a08367 0x60c0d98041823a 0x3cc1b4823302f6))) (q (q (w 0x1d7c0d48497057a 0x52c004834d0162 0xdac0a3805908e2 0xd8c17681d30036) (w 0x5c4083833f061e 0x7e2079c417068e 0xd941b583f5062a 0xc241af84008353)) (q (w 0xc561bc83628367 0x6a40f881eb0366 0xd341f08417079e 0x105c07983cf067e) (w 0x7ae20b83148353 0x91418ac053023d 0x1e40c343638aaa 0x122a03cc06d032e)))) (q (q (q (w 0x8842c441878436 0x55c0bb81110a76 0xd1c0b88079033a 0x674088831480f3) (w 0x96403c8179030a 0x5c410881ad06c6 0x13fc11d4079829a 0x1ec429d81230b12)) (q (w 0x4440958646832f 0x18d40cb80510d42 0x5340b8834700f2 0x6cc15884f703fa) (w 0xc241a3814d06be 0x1a8c11c815a80f3 0x1e0408582f1030e 0x66c03f815702ea))) (q (q (w 0x13c0d7807b055e 0xb8c349805300da 0x13e1a3829b02e2 0x47c02e8541094d) (w 0xd1c29d858901ea 0xb2c2dc822480f7 0x8cc08e817b020a 0x42c24081110272)) (q (w 0x1cc013807b00a2 0xd1c027805908e2 0x167c0c7404f82e2 0x11c40398255004e) (w 0x55c0b9817500b2 0x168c3d282b1091e 0xd941b983f5009e 0x7ac132830900f2)))))) (q (q (q (q (q (w 0x2842d0837704c6 0x14003865d013a 0x3cc1e781a90d62 0x105c083833f0382) (w 0x10e2027c34d068e 0x13c2b9407982c6 0xb6203fc7b100f7 0x63a050c16b02ce)) (q (w 0x172409a825d0b2e 0x5e408081110eca 0x5cc0ba816902ee 0x6c238817102ae) (w 0x1c7405080590162 0xd1c1a6807f082e 0x1b5429681168143 0xbc40888135050a))) (q (q (w 0x15342a7802f0306 0xe541c7878d0006 0x11c405880a105b2 0xd340b8834700b2) (w 0x1fc00d84170e3a 0x58c12b82d880ff 0x1fe1a3841700fe 0x105c03f82a1057d)) (q (w 0x3f4178407f868e 0x17cc2bb40a1823a 0x8cc28a84b281e7 0x10402282790122) (w 0x12ca048c00904ea 0x1a8408e810589ca 0xd1c24b80910d56 0x2c400d804f02e2)))) (q (q (q (w 0x160420b871d069a 0x1c943d4819e8123 0x65c18e809108e2 0xf3c2d083f7041a) (w 0x1c7403f834d068e 0x7f4079801b082e 0x4c4105409183f2 0x24080805300c6)) (q (w 0x6c0b88725033e 0x25c2a48110820f 0x14c037820b0096 0x5c41a386ab003e) (w 0x125c0fc81fd057a 0x104082401f8036 0x1bc3d6820a80df 0x11c424b801f0012))) (q (q (w 0xa2414180b1020e 0xd1c1fd8565041a 0x1c74027834d02e2 0x7e40fe801b082e) (w 0x244390830f0606 0x138200fc1fb01e6 0x5dc00682e10516 0x1a1414d800900c6)) (q (w 0x164392819f0336 0xc3c00f821706f6 0x5c41a380910606 0x6c03f804f069a) (w 0x360fc84170e3a 0x85c299868500b1 0x5dc088811e803f 0x66c080805302ea))))) (q (q (q (q (w 0x1b42031c725033e 0x13bc09c86d50d42 0x1be00d8171068e 0x82c350854b01f9) (w 0x1f5427781390daa 0x2c40318471092e 0xd1c006801f041a 0xaf4027834d02e2)) (q (w 0x3cc00d84170e3a 0x125a006c1f903fa 0x28400d82bd049e 0x68c00d81710162) (w 0xc4080401f82f6 0x43c06b811080c7 0x14c27780630da2 0x7c02c81a1035e))) (q (q (w 0x340be817b02e6 0xd340b881f903fa 0x3cc20b871d0036 0x6841f88470801b) (w 0x444080803700c6 0x1a8200fc01b0142 0x12c02281390202 0xecc020856a8123)) (q (w 0x66c141807d0d5e 0x26c0bd817506fa 0xd1c048801f0466 0x3cc00d804f02e2) (w 0x1d7c38e80b1016a 0xc2c1eb81ed0802 0x105c1a683110b42 0x7e00680c50182)))) (q (q (q (w 0x2d400f81230899 0x3600d80f3001a 0x105c0f8831107ad 0x68c2ec823a803f) (w 0x1634347819d0b12 0x11c2020c01b028a 0x82c02980410f5a 0x1c7415e807f068e)) (q (w 0x48c29d800d082e 0x70419b40418036 0x6c20b83d100fb 0xf143a2831c8137) (w 0x8343a6832b0a02 0x1640a2809b07c2 0x7c027834d068e 0x18c2aa401f801a))) (q (q (w 0x40204dc1130d42 0x15540ce811102c2 0x4e437d8091035e 0x6c04881450136) (w 0x47434384b28137 0x1f5408886a10466 0x54424b86ab00de 0x5c4048809b08e2)) (q (w 0x3400d82bd009e 0xd3400f80b10082 0x1bba006c4170e3a 0x6c20b800d00fa) (w 0xb9c0768384801b 0xd1c00685770582 0x7f4307400d80fe 0x18c418e83c507fe))))))) (q (q (q (q (q (q (w 0xc0c145401f89de 0x98c00f85a106f6 0x5fc11582e1055e 0x1fcc3bc81a302fa) (w 0x105c27586eb02be 0x7e2aa8171068e 0x106027800d0a71 0x18bc037c2cb0265)) (q (w 0xf8402081b10faa 0x7414d801f0a6e 0xc00c800f002a 0xd341a3814f02a6) (w 0x3e006807f009e 0x1b5400cc69308e1 0x3403d401d80a6 0x10601a829a803f))) (q (q (w 0x1b4402987ad0031 0x1ee00783470246 0x16410786e50a39 0x1f540dd801d023e) (w 0x66c0ba8254803b 0x1f602c820f035a 0x1df4238805d0949 0x1ec403e811f00a6)) (q (w 0x13c1a3807b003a 0x3429b83e1001e 0x1bc214401d869a 0xd1c03f804f0a72) (w 0x14dc1f0801d0bca 0x1b200ec34d001a 0x7a03dc005000e 0x1ec200ec01d0e2e)))) (q (q (q (w 0xad200fc7170bf2 0xb2c214407d870e 0x128c290823d00fa 0xd1c2b987170f62) (w 0x3403f804f069a 0x1d52006c01d001e 0x3d426c400f80b2 0x4740878122803b)) (q (w 0x3ec3b68334809f 0x2c409c811280fb 0x14840e6820280ff 0x3fc2ee84c28123) (w 0xb6a04dc41501b6 0x28625184b1051e 0xcac03f40f3835e 0xa5c12e82610aca))) (q (q (w 0xd3c3e9807d0072 0x1de40d7817d01e6 0x7441a386eb09d6 0x5c400683c3039a) (w 0x1f60488417045e 0x16423883470425 0xb3203ec1cd00fa 0x7341a3807d02be)) (q (w 0x1fe38b809a80fb 0xb8415784d507f6 0x541ae80090cea 0x1642aa819b0082) (w 0x7441a483470ea6 0x5ec1118233039a 0x5c41e181830302 0x341a8807d047e))))) (q (q (q (q (w 0x24602c87528083 0x1041d883af0756 0x88c11981cd06a2 0x1f411f818302f6) (w 0x1e40484041801a 0x8fc0bd8041069e 0x340e6807d0466 0xcac0fa87528083)) (q (w 0x9d41f0831d07ee 0xbb412e826107a6 0xe400482970eb6 0x8fc121853d0eda) (w 0x59c1a7822b0466 0x1043ef8347082e 0x4dc238407d801a 0x109a048c4a300b2))) (q (q (w 0x8ac25982330486 0x1b7c048815f0eee 0xd1c0068351082e 0x1f402084b108f6) (w 0x11c408184a28123 0x1dac28181230ada 0xd1c20b80910036 0xd4402087df01da)) (q (w 0x16fa020c00d00fa 0x1f620b8303064a 0x17b203cc34f00f1 0xb6c09982150596) (w 0x91423986511022 0x246258879b0036 0x122c048853b0b0d 0xd1c0d6807906a2)))) (q (q (q (w 0x246020801b001a 0x123204dc7d90915 0x13a407dc47507da 0x1b3423840ff882a) (w 0x1041a380910207 0x1794286800e8123 0x1904004400f823a 0x66c00a805f06c2)) (q (w 0x16403e85550872 0x5d4283801b041e 0x3c09081b904b2 0x8740068091023a) (w 0x872048c091001e 0x47400785070e7e 0x161c245400f8036 0x341a381ad00f2))) (q (q (w 0x40c29d801b0082 0x4160078041068e 0x94c0bb819d0205 0x434088848100f6) (w 0x3c08282450bca 0x2440e980a5013a 0x6c0208171068e 0x24639a8494801f)) (q (w 0x282052c1b101e5 0xe0a079c1330c8a 0xa3c16583b10882 0x14c21e41038962) (w 0x8e407a81030a46 0x40e251848b092e 0x1a6c08786110011 0x40a082c12b0096)))))) (q (q (q (q (q (w 0x412083c349014a 0x4c627781230d16 0xb8c0a481050da1 0x5c40528131020e) (w 0x14c02c8351068e 0x3642008454820b 0x1b44088810f01ae 0x14c082807b0bea)) (q (w 0x614171819d06ba 0x5c4098810702f2 0x3c02c80a506a2 0x35e1a3800d0082) (w 0x33c06585f50d41 0xfec1e0831d0176 0x340b8832b0a02 0xd841d7807f00b2))) (q (q (w 0x60c123819b06ba 0xd4405280d702ea 0x1040068349068e 0xad203fc059001e) (w 0x1122067c4b30eb2 0xa3404880cf00ae 0x68c0d787d309de 0x16403f807904b6)) (q (w 0x1040068347082e 0x15c067407f801e 0x2942248393051a 0x2440d8817302fe) (w 0x17d417f40918eaa 0x674029807b0da2 0x3cc0c18179030a 0x105c04880cf80f2)))) (q (q (q (w 0x1b32048c1390eaa 0xd1c04884710eaa 0x3c03f8041001a 0xc040e984c08123) (w 0x614089869b0162 0x105c08f80f30306 0x1fc09c804102e2 0x2441a386d50346)) (q (w 0xd3c07f40d7801e 0x341a386d501ae 0x1d54020800f0e2e 0x33c23840d780fe) (w 0x4e404881a301ae 0x10400683470eaa 0xb7a048c07f001e 0x8e40ff40cf8082))) (q (q (w 0x122424a845b01af 0x40a06cc71708f2 0x33c029819d02f2 0x1e4020800f0692) (w 0x341a38091035e 0x11c43d086cc80f3 0x1e84020834700f2 0x125a03cc00f00fe)) (q (w 0x1494274407f881e 0x128c3d0835100fe 0xf1a03fc48b068e 0x11c42298147014a) (w 0x122c24b86cd0472 0xd1c3d0807f069e 0x444368407f8e2e 0x9cc027831d01be))))) (q (q (q (w 0x66c004817702ea 0x14c03180a50e4a 0x1adc34983cd039e 0xd1c1a781470a1e) (w 0x246060805902e2 0xf8403e825f010d 0xbb40e783d30e9a 0x2440608347082e)) (q (w 0x104007807900fe 0x30400e407d801a 0x3c03c807f0e2e 0x1d4200ec041001a) (w 0x1643a6820d0786 0x8e400e40878182 0x2961f287fc803b 0x29400e85e10ff9))) (q (q (w 0x2441a8825b010e 0x1fc20b834700b2 0x3403c8041001e 0x21e0d7838a803b) (w 0x7600784ef0039 0x6bc04387570335 0xd440b181cf003a 0x3c03f80590122)) (w 0x33e020800d00f2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222652312666118),(6,16309305567),(7,16309280961),(12,11141234734),(13,1581239),(14,16309280912),(15,12550668417),(20,16309264590),(32,16309280955),(36,8892321549808993648779),(39,8117432186925086769185),(44,14966702233),(49,102264984453263),(55,128656887890064),(56,136905439699145),(60,16309280950),(61,113259563843727),(62,133605629255814),(63,73450619367806469003468952),(64,71334740848004539675189385),(65,66498631664601462463430801),(66,79170139283488),(67,129204361502859),(68,8855491099955487432747),(69,1121499123834839191),(72,601708682934603776182453723289),(77,102259883368480),(80,131957100494992),(82,136354878455872),(89,2031671),(94,4787193422950786419182440184782988),(97,8966158073396448387219),(103,16309280947),(104,8892330559207405830283),(107,576496490391199769),(108,7600923351763586842702),(109,1117024661198004336),(114,56826413324833400558870668),(115,16242229376),(117,4239479217460481894408915371786376),(125,1035930181091385402),(126,66497856892333821424468114),(141,43433863626774),(144,10470162465),(145,12886179873),(146,864774695634083857),(147,35737819095054),(157,32340684347767820887670790),(170,4427691511731695591476),(174,8965964399369407094918),(197,2213875028164350263311),(198,463901001410535466),(200,481928594797748262),(213,1080969473349263407),(219,8486502194534202065096),(234,133055068422323),(238,35968458011863079627120672),(242,517946396499173414),(249,1121499123901980838),(251,601711403165244848336144744598),(256,1116998272919207993),(258,4464648029931456340016),(259,58033752512745622305505294),(260,136355683680375),(270,10470228001),(280,75564763609923290080337934),(282,6936696433976229380170),(292,9597050912),(293,8523219982912391184416),(309,122059280818311),(312,1044962121035997319),(315,1126002722992414877),(317,999920627405652118),(318,75264487744109971965935795),(323,1094477526070321287),(332,8596759261228663439377),(336,9224457533572756652237),(342,16644882614),(345,927820691297132582),(347,508950193299922958),(349,8191327261709301309643),(351,9224457533572756652236),(354,72543740526655808182812814),(361,1121528812595175628),(370,32439284244505),(373,999917878827737235),(380,105563586494497),(396,8191300236812263563411),(406,136903761952921),(407,1121502421899804825),(408,10402136078),(412,824256600089084042),(417,1810588),(418,619043470225159965367269277878),(421,8117414155484147122321),(428,1022381993579307046),(429,12886179901),(440,3959603214),(442,132506655146185),(447,133603012305043),(451,102815477915663),(464,8707705472689995227281),(470,8892375600151817486536),(474,95662813700128),(508,8121098343),(510,136905439903928),(517,63779258589276),(520,7084198277838335639574),(525,96768432914478),(526,116562125267079),(527,999912930488664206),(528,8634076139426088566799),(529,7121168378307516227616),(530,4462667441652123926058495919726737),(532,1121528812595183809),(533,10133700622),(534,4464643553821163216951),(538,102266997989527),(539,132506923581627),(540,1035927981665935530),(543,14832836817),(544,16108044397),(547,869298093652418713),(550,102265050628118),(551,1035930730914758803),(552,1116971880411979792),(562,355814610286411801),(566,7969714102104837218440),(571,122060287369351),(574,126456051982451),(577,9187518994034289942662),(578,133055806300295),(591,1117025761380720704),(592,136354341593207),(597,1117025762320244814),(598,1080990362393010288),(604,1053968764628787306),(606,8670969628123867521163),(607,131955220938833),(610,66800715464475091397607563),(611,9187568552323835429075),(612,95667176218673),(613,508942495980576800),(614,132506721951920),(615,3959685142),(616,1523739),(617,1094503917571219657),(618,14564294809),(619,126456320278555),(620,453131393819343979041863761946),(622,8191331766408306016398),(623,116562259992721),(625,1058448728514674830),(626,508942495779250208),(627,66496823744058005491163275),(628,3959685134),(630,481917598943272974),(631,12886081569),(632,1094477525801844870),(633,9261202387537900388491),(636,62871558931738411075223692),(638,30238717452302),(641,102814874558598),(644,127007553347786),(646,106114617442461),(647,1040432131183337622),(648,136905573728409),(649,1062978719844131005),(652,16643973175),(653,16644489335),(654,1085473625686343855),(655,1094504467595583658),(656,2031745),(659,1044962120432017583),(660,1040432130981970062),(661,128658296430691),(662,1277979),(663,842269899086766219),(664,122060086124691),(670,137454725710013),(671,58827831918639),(673,517946946456313882),(674,62129588420650),(675,481917598876090382),(680,463901001410535438),(681,531455546046693401),(682,12685009038),(683,62129588273200),(684,127007486197902),(686,1121529362283692178),(687,115462613680263),(688,121510196502728),(689,75264561576132710787383496),(690,9187577558973267247304),(691,8486326530506415587462),(692,7121163874714264961163),(693,9596829718),(695,9039999095636601012422),(696,11879456814),(697,15436529792),(698,70375992418333),(701,9150679559528766914738),(702,127007620407462),(705,1121528813870252208),(706,869298094524833945),(709,16175136976),(711,1130532713315066002),(714,16309272763),(716,127007687565462),(717,999913480378343563),(718,8590925927),(722,106115221397649),(723,16309379294),(724,122060287918215),(726,999913480378728583),(727,8486502191785020342472),(730,118761148833927),(731,1121530463808970968),(732,43985767284783),(733,30238717460505),(739,1121528814138876080),(741,1040450275071049862),(742,127008090243279),(746,16645005533),(747,127008090218646),(751,73148498588871348504903814),(752,1117019163908300858),(753,9187573055923462799573),(754,12953297041),(755,7181295645),(757,8590925879),(758,136905372786896),(759,1040453573807628423),(760,8590876727),(762,792729753094414482),(763,58829241442374),(764,132504104689824),(765,132506923630768),(766,122059884716167),(768,1089993170111594694),(769,1121529363693281496),(770,132506990485680),(771,127008761110663),(772,62871780292669494613074056),(773,999917877821104281),(774,1117024664487215270),(777,1040453574210011271),(778,75566792792319196128297106),(780,9596829722),(781,15772401851),(783,9150675063626660593871),(784,1094477526137757831),(785,8892267471974620553352),(786,137454725906634),(788,1044962122311057582),(789,127007485771918),(790,9224457533572756660429),(791,1121528812595183792),(792,16711885004),(793,9187568552323835470040),(794,1121523865061171353),(795,70428452388232080121061526),(796,9187519002281566986393),(797,9224462011331243327658),(798,136905439715529),(799,842273746773524627),(801,837748698682490902),(808,106114617417881),(809,127558852821199),(812,113809520967815),(813,999913480378474635),(814,1126033512673271955),(815,66528171753532),(816,12282159242),(818,121510599155912),(819,132504104443937),(820,1094496769738727571),(822,1121528813870244045),(823,133055471313042),(824,127007485812883),(825,9187577545775973195927),(830,131957033476281),(831,7637740269920173834383),(832,113811735830663),(833,1094503917571096746),(836,1094503917571219669),(837,1040428282691068039),(838,837769589873180694),(839,132502896590990),(840,2048207),(841,11745411214),(842,1085463728604979342),(843,70730351734181270345859210),(845,8117414157133615882380),(846,8634076139426088599690),(847,6899884020519721451662),(850,114363102011527),(851,91812442529806),(852,9224214307853374406822),(853,12483518599),(854,1040455772025577647),(856,75566829861463123251609746),(858,136905573892280),(861,117111881121927),(862,941366125936386095),(863,127008761307302),(864,133054799724679),(866,132504104689848),(867,73450730043775005798588550),(869,127008760782983),(871,1121528813870399654),(873,966769),(877,8929264576999940276363),(879,2031798),(883,6936818044912077586578),(888,100617260753031),(889,9187519004479986278547),(890,6936818044912077586583),(891,124801818386474),(892,1040455770549117063),(893,788210208870621318),(896,1062978720112394410),(898,10804740118),(899,65289410557456870878118033),(900,1121528814205984944),(901,66496823744058005826723980),(902,1126002722925158554),(903,132505379938449),(904,114906146398278),(905,111612913737874),(907,1572993),(911,1053921481601712175),(912,134704335896755),(914,96768768655499),(915,1089973376754573478),(916,106115221545120),(917,1099011915513610422),(918,93469629595694),(919,1121502422637977753),(920,109411071762566),(921,1126029113486319786),(923,3959832605),(924,35738087718944),(925,25840670949393),(926,991347),(934,136901480038553),(935,8965941876972687024262),(937,105565331324988),(938,10201727009),(942,129204428857510),(947,1094478076094857386),(948,12953518113),(951,9150666051479267631279),(952,106115422945455),(953,16443654355),(957,1126002722589614234),(962,132502896591014),(963,1085497266461343889),(964,102816686727315),(965,9224241334398605303962),(967,1085494516071653546),(969,114363102478478),(970,9187564043226314096814),(972,486447588594638895),(973,13825302603),(974,4243215040154167599151),(976,12886147105),(977,6862891436130552897568),(979,131953878499355),(981,1116994974384054330),(982,13824811023),(984,1966209),(985,1826894),(987,1966198),(988,837770698042949747),(990,932341891634380939),(992,35738087784480),(993,1121528813869990059),(997,101709188128800),(1000,8523220016997251637280),(1001,137454725710001),(1002,136905372631185),(1003,8892262976622337073294),(1004,43434669105184),(1006,102266795638811),(1008,122608097140875),(1009,106115221397657),(1010,66498483964537087903039633),(1014,136905372786877),(1016,128102769434758),(1018,35737282199569),(1019,797195961876471822),(1020,475425800392079190192571941004),(1025,12482510870),(1026,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1f400480870039 0xd4402c80cf0de2 0x3c03c807f0122 0x11b2006c00d0082) (w 0x35c24b400f89aa 0x2ec055401d8e2e 0x1e607e810c8083 0x1f600683c90831)) (q (w 0x68203fc4050d21 0xcb431a40878cfe 0xbdc21f83ac8123 0x33e05680e48157) (w 0xf5206bc3d90815 0x19a40e7837f07ee 0xd441eb857b082e 0x19a40e782ed0186))) (q (q (w 0x2ac31940e5801a 0x83431b40ab86e6 0x3d423140f38182 0x17420d40fd81e2) (w 0xd415740ff80a6 0x1400686c68207 0x41e0068418820b 0x47e38482a70b05)) (q (w 0x4c60e7809f0a1d 0x4ce1a784030cb9 0xc6a094c1290e75 0x4d600682e9064a) (w 0x98a09bc00d0b4d 0x1e820a6c68909a6 0x49408c414f8036 0x56e1b98270824b)))) (q (q (q (w 0x198430981f70d81 0x56c0a58003068e 0x42c27487a28297 0x19bc2ca86ab0162) (w 0x4e4151814f08e2 0xc9c2b0805300d2 0x1a942d686310656 0x3142af86bb0cb2)) (q (w 0x6c00283470b6a 0xb3c31885b48163 0x9f40fa40b18162 0x2c40a580c50abe) (w 0x2c43e5848a8163 0xd1c002866f0b2a 0x125c2da80c50abe 0xcac2da40b18036))) (q (q (w 0x10e2058c0b1029e 0x31628e81b502ea 0xa4c021865b0079 0xf4a021c0610b36) (w 0x18c20a5c1d30baa 0x15bc1ba414f8cda 0x342c5826304f2 0x47c31885e30b6e)) (q (w 0xeec20c415b86e6 0x5a62db81b10f2a 0x1740ee84ed0935 0x8640ed87a101b2) (w 0x68c1a781bb08e2 0x56c0b4814f0656 0x76c1f584b5001a 0x6c40ed83730c52))))) (q (q (q (q (w 0x14641f584b502b6 0x53e0ef87c081b3 0xb1a0adc41f04c5 0x36425741698492) (w 0xfb425740d987da 0x41e08384b482d7 0xba40adc26d02b5 0x10e20b8c00d0b9a)) (q (w 0xdcc06241778fda 0x606203863a818b 0x616164803b0d39 0x1aa20c3c1470c7d) (w 0xa34103418f828e 0x138c02987d3035e 0x72c04384950336 0x101c3c7849d028e))) (q (q (w 0x101c0c7801b02da 0xdc4243408782da 0x14a402980b5010e 0xce20c7c01b0a1e) (w 0x5be0a3818f02de 0x51c0cd86f90e9d 0x5cc0bf851e831f 0x65e0b7834f031e)) (q (w 0x1c054859900d9 0x1c9c0eb8435000a 0x5bc0a38529035e 0x1d740b98087032e) (w 0x21e00d846f028e 0x126c24a828f0571 0x11bc3568265010e 0x51c02986bf0036)))) (q (q (q (w 0x6c237808706aa 0x6c23781470d26 0x2d405c812482df 0x19c00481cf0a1e) (w 0x5bc00d846f00d2 0x1b40d8872480d3 0x1f40c740138026 0x1a4009850f0362)) (q (w 0x11bc0a3816f088a 0xd242a240138036 0x1c940ab80090df2 0x126c23781470336) (w 0x1b600d849d010e 0x111424e87170531 0x149c13282b680fb 0x127423781a300fa))) (q (q (w 0x111403484950026 0x4c03d806d0036 0x4e00d844500d2 0x1a62948173033d) (w 0x6c23781470026 0x4c02980688027 0x4e00d846f028e 0x4c00d81af08dd)) (q (w 0x240e7833880d3 0x4c03487250d16 0x6c237814702de 0x150c19983b88027) (w 0xf9c1ed81c50cbe 0x1b607a811a80d3 0x1ee25881590915 0x5040e381c30275)))))) (q (q (q (q (q (w 0x104c0f481e7027e 0x21e2fc871680fb 0x12d200fc01f00f5 0x1f603e81c10ece) (w 0x12d205cc4050969 0x1b1438b411b8b2a 0x79a092c7b100f6 0x4940fe825100fa)) (q (w 0x1ec38b84b10826 0x11ea00fc01f02ae 0x1b1203ec7170036 0x1c5c290845d041e) (w 0x1ec403e801f016e 0x8fc38b401f80f6 0x1ec40dd871680f7 0x4ee1cb86f6824b))) (q (q (w 0x117403e84130aa5 0x9540fe8521041e 0x49609281c10e2e 0x1e1a09fc7210635) (w 0x128c22481bf0306 0x50638b805d00aa 0x1fb42574159824a 0x1f429085470286)) (q (w 0x1ee03d812482df 0x56403d816f0915 0x1ee3d884b1024a 0x112411481790f0d) (w 0x454251805501da 0x122c05b84650232 0x7f4107879d08ba 0x1ec12c8255023a)))) (q (q (q (w 0x1c5c29084b500fa 0x11240978468824b 0x46408a805501de 0x474107845d016e) (w 0x148438b825904aa 0x16ea077c48b00fa 0x8b408e845d01da 0x9542028087041e)) (q (w 0x1ec38b812501de 0x63203dc07d0a42 0x1f400f807b0346 0x6ec09d83ae80f7) (w 0x1c5c00d83730f2a 0x1ec0a08192810f 0x1f404384af0286 0x7c0c484b10a42))) (q (q (w 0xaec2d7401f8f62 0xd4c0ba85130e02 0xfd41ee82f504aa 0x1c241d883af04c6) (w 0x18c40dd839d0c0a 0x17ea03dc717003e 0x952043c7170376 0xfd414e84030a7a)) (q (w 0x6ec043842907be 0x7c03d82610e2e 0x3be09b84b480f7 0x1c0414e807b0d69) (w 0xec4384825502ea 0x1c5c0dd801f073a 0x4962098358822b 0x1cac24581e50969))))) (q (q (q (q (w 0x4540fe8125086e 0x1c241b684af0286 0x1ec0dd839d010e 0x7c38b801b00fa) (w 0x10e200fc5210f62 0x7c23881b50036 0x13f422e407b8e2e 0x1ec1b9811f0122)) (q (w 0x6740298521023a 0x1c5c00f8471036a 0x5dc12c407b80fa 0x6d4290801b00f6) (w 0x1ec400f84710e2e 0x1ec0ba825880f7 0x7c2388717036a 0x117405b8704810f))) (q (q (w 0x1ec0ba851d041e 0x1f438b801f08e2 0x3d429087b1010e 0x7c238815f0916) (w 0x1ee20a801f80f6 0xe9a03ec1050969 0x9240cf4087803e 0x41600f85f08123)) (q (w 0x17aa08ac51f0969 0xf4c25a4125803e 0x4de1ea84b4825f 0x12d209dc4030969) (w 0x13c425a4141869e 0x5661db83548287 0x93a0b7c3cd0969 0xedc1774175803e)))) (q (q (q (w 0x5e617484b482ef 0x12d20c6c2ed0969 0x7c1d2418f877a 0x65e00f83a28327) (w 0x12d20cec3b70811 0xf7425a41a9839a 0x6fe0e784b48367 0x127a0e0c01f0499)) (q (w 0xedc30041c3876e 0x71e2f184b4838b 0x18ca0e6c01f0ae9 0xedc31e41cf876e) (w 0x1c61db807083a3 0x12d20ebc3b70c05 0x1ac425a41dd8c42 0x79634184b483bf))) (q (q (w 0x187a0f3c01f0b39 0xedc25541e9876e 0x7de00f84d883d7 0x177a0fcc3b70909) (w 0xedc10441ff876e 0xa601484b48407 0x158a103c3450969 0xedc2634209876e)) (q (w 0x8461db87728417 0x1572109c3b707f9 0x57425a4215876e 0x85e1db861482bb) (w 0x39a10cc3b70cdd 0x1b6a073c01f076e 0xa1c25a421b876e 0x30e06184b48443))))))) (q (q (q (q (q (q (w 0x12d203fc07f0969 0x7c2b9400d801a 0x39607284b4803f 0x12d2055c3b70155) (w 0x53425a41338266 0x52e0a584b4829b 0x12d20c0c3b70301 0x4d425a417182e2)) (q (w 0x4c609884b4826b 0x4fa0eac3b703a9 0x14443a680c10656 0x1ea09fc417041a) (w 0x11f403d422387d2 0x1b3c0ca87c2844b 0x1a6c080810e832b 0x64c0aa81968457))) (q (q (w 0x37606e808e82ab 0x1ef20c9c2030051 0x2e4083416182c2 0x65e1208258820f) (w 0x13bc116c0610011 0x1594339821a8477 0x3461a380d0847b 0x91e03084df0585)) (q (w 0x28c11683470591 0x462126c3070b6a 0x93400d80b509de 0x9361a382c900a6) (w 0x112c32182230235 0x6c20883470fea 0x6c2778410849f 0x15f40b84251816a)))) (q (q (q (w 0x114403d41718436 0x7bc321811b042a 0x172c12881710fea 0xb1c00d84ef049e) (w 0x2d405183070b6a 0x4e411a411b868e 0x6c173833b01fa 0x7c4017869f0aaa)) (q (w 0x2401d80390342 0x11c405183070b6a 0x93414680c10236 0x6c05a84ef0ad6) (w 0x46e111848c81fb 0xc1c073823d03d1 0xb540bc815905ea 0xd1c16384df05ae))) (q (q (w 0x93414a80fd00c2 0x28c18385b50012 0x4ae09584e681fb 0x42a07ec31301f9) (w 0x41423d4171825a 0x7c607e80ef0343 0x1fc10ac0fd0341 0x98a03fc0b51006)) (q (w 0x91c149802f09f2 0x3443db421b80c2 0x346189821502f2 0x106210dc4df0435) (w 0x12dc10783ff031e 0x86c27780d107ce 0x31c03f811d08f6 0xd1c07e80a30006))))) (q (q (q (q (w 0x8540bc8313060e 0x2405f875480ff 0x344210811881a3 0xc4c1a380a3016a) (w 0x5e420e807f03e2 0x1fc0518009042a 0x28e0e6846880ff 0x34612084470dcd)) (q (w 0xd1c186832509b9 0x73600d822481fb 0x44c0dd80310589 0x32c0be81b90212) (w 0x7c6096858504b2 0x4de09d8351026d 0x73600d81d3039a 0x31c1a3824503e1))) (q (q (w 0x5c20e9c01b0006 0x73413182fd015e 0x6c068831704ce 0x81a068c5cd068e) (w 0xd1c068878b044a 0xec01782930072 0x74c14a8351018e 0x6c001807f0b9a)) (q (w 0x13cc112814a8073 0x5c407582410a12 0xa4c096801b0212 0xc407e403b808e) (w 0xcac06984d50076 0xe418680cd01aa 0x6c00180c700fe 0xee0bb80288073)))) (q (q (q (w 0xc063812d0ad1 0x131408740cd8036 0x32c3f14047808e 0x6c00180c7019a) (w 0x83c0c98078819b 0x91407c812d0196 0xc0638039019a 0x9142c2807b0036)) (q (w 0xe600d8003018e 0xa82065c2610075 0x1ea066c13b0c5a 0xb9424540d181b2) (w 0x143412c8469047e 0x11ec107845d035a 0x1b7a069c7290036 0x34e06980d58036))) (q (q (w 0x7c3e1856b0d1d 0x11ec107845d016e 0x6d4069811d0036 0x147406284cc81b3) (w 0x1b7c0da801b01b2 0xfac08340c58036 0x36600d847b00f6 0x11ec22084230145)) (q (w 0x364245811d0036 0xe82051c0d3018a 0x4dc09740c5835e 0x173403f85d681a7) (w 0x19b406cc63100ff 0x3f6029812681d7 0x49e03f843f0a11 0x4be05c840702b1)))))) (q (q (q (q (q (w 0x634190826700f9 0xd04179827a80fb 0x52e34b8558826f 0x5c603f832b03d1) (w 0x60612181670301 0x10620c9c1890acd 0x634020419d833a 0x6d600d84968083)) (q (w 0x30a01cc0070071 0x8642cc40c3868e 0x4a423841cd80fe 0xd440b785ee8253) (w 0x5740fa416f801a 0x5d20aec1a903ba 0x5040ef41a98346 0x47c31885b683a7))) (q (q (w 0x5cc0bd822e83bb 0x6c423841df882e 0x7ae0f5807a8363 0x73c18087ed0695) (w 0x17b438783230b6e 0x7cc3dc41cf801a 0x164106800d028e 0x12bc0a3809083e3)) (q (w 0x34082847b07d2 0x6bc042409180f6 0xed43d9848b0122 0x39a042c7b30916) (w 0x6942598449039e 0x6c24b800d034e 0x11c2048c52d01da 0x14b420b809104ee)))) (q (q (q (w 0x12da048c085022e 0x3404881a58e7a 0x240ac86068123 0x12bc3bd87e102ce) (w 0x8c403d81cb07d2 0x3b4296800d082e 0x1c342384167810a 0x105c076852d02ce)) (q (w 0x24608b8091010a 0x51c147852b0711 0x55c0b6819f0962 0x14c02e80ff08e2) (w 0x2143d9800d0122 0x45a048c00d0342 0x1174232847b02ce 0xd1c23880590f5a))) (q (q (w 0x16604881a30f66 0x51c1c3833103bd 0x3403d83e9095e 0x16404880850f66) (w 0x1d5202cc00d0342 0x1e84042c21d0bca 0x11ec0f884b68123 0xfa41f583e3095e)) (q (w 0x3600680590122 0x1660d781ad09dd 0x682006c00d00f5 0xdbc04340918036) (w 0x3fe0068418810f 0x6e419784a100f5 0x55e08e8085001a 0x21405d80390011))))) (q (q (q (q (w 0x48201cc1570242 0x5f40cb4167848a 0x1cc418c416d8d56 0x240538051001e) (w 0x434089802d02da 0x484042811d001a 0x55c090824502ae 0xca413f831e805b)) (q (w 0x55c0428025001a 0x59c12c40258072 0xa2086c11d02ae 0xfe404884af0a12) (w 0xca4332843f0966 0xb4071820f096e 0x94070810d0376 0x96042811d0072))) (q (q (w 0x424355872f0165 0x91400d847b02fa 0x940ab8121023a 0x4841228259010a) (w 0x11ea012c157023a 0x199c090402d824a 0x443f8409182ae 0x4600680e9063e)) (q (w 0xe604280bf0071 0x1c940cf84770011 0x163c07f40e1801a 0x194426485570962) (w 0x2b418d84b3015e 0x37c0ab81210122 0x3404280250ed2 0x16407040e98072)))) (q (q (q (w 0x12bc0a9855108e2 0x1d403b807f04de 0x112400d847b097e 0x48404880ad063e) (w 0x943b480df02ae 0x3a401c800d010a 0xe62f0807a804b 0x23202cc16b00f5)) (q (w 0x43a03ac0950552 0x21604b807782f6 0x340108477011d 0x1e8401284ef023a) (w 0x12c2774091804a 0x9409180250122 0x88408080848123 0x47404780050006))) (q (q (w 0xb42778123009a 0x342fe81f90196 0x19419584b7000a 0x13408e8021011e) (w 0x94277812309aa 0x19601287a10122 0x1e82042c02509dd 0x8601280850042)) (q (w 0x2160bb80b90455 0x2142ab87330961 0x16a416580050006 0x5ec0b981a30552) (w 0x11dc135826300ea 0x38c057870f0966 0x48c3d08021017e 0x94277800d00ca)))))))) (q (q (q (q (q (q (q (w 0x16a413180cb023a 0x137c002800d04d6 0x47405f80e3015e 0x13bc09187a10042) (w 0x21a042c065004a 0x9cc03a84af0346 0x84165811d002e 0x12cc26a832b096e)) (q (w 0x1e8404283250e1e 0x5e012806509de 0x943d080bf0641 0xfe425b4087801a) (w 0xc9438784b30656 0x19427787a1010a 0x1e6c1c14091804a 0x541c083670692))) (q (q (w 0x12c41cc817b00ea 0x8408e817701de 0x12cc26f832b0502 0x12bc27783250e1e) (w 0x21c00280650122 0x1e8404284d5002e 0x5740164015804a 0x12bc139832102ee)) (q (w 0x12dc05f800507f2 0x3438784b30656 0x44c06f84ef064a 0xaa408e843f002a) (w 0x214091806509aa 0x5411580250f42 0x21421f84d50552 0xc03287a10246)))) (q (q (q (w 0x1da001c025023a 0x8e40344005807e 0xaa43858176802b 0x2200bc261054a) (w 0x4dc17580af0256 0x474006801704c6 0x30427781230006 0x11c2010c0250f42)) (q (w 0x18c01b85290b72 0x3bc01080a70012 0x128c16585f70962 0x9e4001827504ca) (w 0x17dc2584021860a 0x99438884a280cb 0x12c439e80ee80eb 0xc6c19584b700ea))) (q (q (w 0x1e8400680c10042 0x1a40774021804a 0xcac25b85f70962 0x99425187a10596) (w 0xb9c2164069804a 0xf9c006831b01de 0x1de09d81d280eb 0x1d405d8313002a)) (q (w 0x9423d848b0f42 0xc4c0828076802b 0x9d4010847b0176 0x943d082790006) (w 0x5c053817680eb 0x82c16e8261002f 0x12dc03a831b01de 0x1e8408e800d002a))))) (q (q (q (q (w 0x9e400182750246 0x8423d823900d2 0xb2c03280250916 0xc8200ac2650946) (w 0xcac0594021801a 0x1c92032c0250f42 0x1e642388147035e 0x12c4004828f0732)) (q (w 0x13bc00180ef031a 0x12bc032847b004a 0xcac25b84b307f2 0x8400b80250f42) (w 0x13bc3878123023a 0x943d084d5064a 0x5c060802c802f 0x12dc00a84a30916))) (q (q (w 0x5e01287a10656 0x860068179062d 0x82032c00d0c15 0x34423d4021820a) (w 0x1a601287a100ca 0xa3c0a981150961 0x3b401b833b0332 0x32416e810b054e)) (q (w 0x17c0d7808d0046 0xfc25187a1023a 0x1b423884ef0246 0x19425181c50076) (w 0xc00480690f42 0xb9c18f80b50916 0x340128017062e 0x19423d8021002a)))) (q (q (q (w 0x943d08015002e 0x8405d831e8043 0x1e840068015002e 0x560128497004a) (w 0xfa423d80c10269 0x1fc257807b07da 0x5e40d980d2802f 0x137c26a80168043)) (q (w 0x943d084ef05a2 0x63418d4015802a 0x12bc0f384b6802f 0x14c2a88470806f) (w 0x25c04781a3035e 0x12ca01dc03f0192 0x8c3eb856501ae 0x18425e86090962))) (q (q (w 0x13bc09187a1023a 0x2ec00b4065867a 0x3401480650012 0x943d0832b0006) (w 0x3429887d4802f 0x1a4032800880d3 0xc00680710412 0x943d0832b09de)) (q (w 0x3040d04065802e 0x974011800f03fe 0x3400b8065036e 0xcac27781230006) (w 0x3e012811d0f42 0xc6c13180a70fc9 0x3405d80ad0a62 0x2bc0408262802f)))))) (q (q (q (q (q (w 0x14089871302fe 0x1824049802302f6 0x474004823b007e 0x19627781230f42) (w 0x3405d807d002d 0x5ec031809280d3 0xfc03c812b00db 0x30401d847a80eb)) (q (w 0x18c002403b823a 0x9d413f8097011e 0xfc03a803b063e 0x39c034800900ca) (w 0x48c001800d001e 0x1e8419584af09de 0xdc012811d002a 0x1cc28781a0801f))) (q (q (w 0x2a4084817b0126 0x474006831b014e 0x1c00780150006 0x69201bc0ad0176) (w 0xa401b803b8656 0x98c026829f024e 0xde006800f0a62 0xb2032c3290e0d)) (q (w 0xe5c3cc84710262 0x12c414d828f055e 0x1cf425180070266 0xcac338848b096e) (w 0xdc02680170216 0x5408e806504c6 0x3400785310176 0x48c01284ef015a)))) (q (q (q (w 0x3cc0d04017804a 0x3401481a503ae 0x18e2016c00f00fe 0x69400781a1001a) (w 0x1360bd8092806f 0x474085806d00f1 0x5c004803f002a 0x9427781230006)) (q (w 0x13b42584065805a 0xd4019847103ca 0x23c0d181af00a6 0x5408e80c9012e) (w 0x2401f800f0916 0xdc2778003002e 0xde012812300ca 0x5ec0c181030125))) (q (q (w 0xdc18f826904c6 0x3c0068015023a 0xc00b8009007e 0x194057802d09de) (w 0x2f201bc0250246 0x24c011826302fe 0xdc0278063011e 0xfc0168065015e)) (q (w 0x47409184ef0012 0x5c00a8003004a 0x44c03180dc8047 0x13bc091811d009e) (w 0x49c39e8028805b 0x3c00a802d0cca 0xfc19584b70652 0x48c00180170012))))) (q (q (q (q (w 0xb6012802309de 0x109201bc33d0cbd 0x48c08e8037000a 0x1fdc258400589de) (w 0x1401481e5084a 0xcc02f806308e2 0x54029823b006a 0xca4131848b001e)) (q (w 0x2419584b7064a 0x13bc0918003002e 0xb411980250046 0x2401f802d009a) (w 0x47400b812309de 0x1e8400a8003004a 0x2b40204005804a 0xc004814301ee))) (q (q (w 0x9409187a1000a 0xa4121804e801f 0x1c001803d0476 0x3c01f800501f2) (w 0x5601284ef0246 0x5e0028165001d 0x2bc10d826704c5 0x43c08480470052)) (q (w 0x5c00a80350486 0x47400780f9007e 0x13bc09187a1000a 0xec18d400f804a) (w 0x2bc37380c102ee 0x2407c81650212 0x340258243019e 0x1e840028003023a)))) (q (q (q (w 0x3c01284ef0246 0x160af84708007 0x3e25982390495 0x5623c85e708c1) (w 0x1a4a00bc0b503ed 0x1a542244023828e 0x51c08b805300ae 0x11c2012c4d10a36)) (q (w 0xc03d80250136 0xa639e8492804b 0x1fa012c0250945 0x50409d862d029a) (w 0x19c0c28528805b 0xce00686810012 0xd6006826d02d1 0xd416b86bd0e3d))) (q (q (w 0x30c0198471092e 0x694012802d04da 0x8043e0402d8916 0x1fc01a82cf09aa) (w 0xb4012848b092e 0x9b40618032804b 0x960018024805b 0xce3ec87d108e1)) (q (w 0x1ea01bc02903d6 0xde01b803b8406 0x18ac2ac82950cc1 0x940f481590492) (w 0xc01d8029006e 0xa40e1807a8053 0x1ec01980da8053 0xce01284a90922))))))) (q (q (q (q (q (q (w 0x18340df816f0df5 0x11c40a3850f0046 0x2d407780a10fb2 0x10ca01bc48b1006) (w 0x81404c81c90002 0x11c40d3805b0a7e 0x2c07784a70046 0xdc27484cf00a6)) (q (w 0x146c0ed848b096e 0x94014803300f6 0x2e01480ee8003 0x1c4c017811108d1) (w 0x15640a58233046e 0x13a417d80530382 0x69c21f871f09be 0x30c016803508e2))) (q (q (w 0x122c005807f04da 0x401480250966 0x125c03d851b001a 0x1dbc23840018006) (w 0x8e0a387b88017 0x5e11c8017099d 0xe2012c0f50071 0xab40008025002e)) (q (w 0xc00080a50002 0x13443e881288003 0xfac23d84490916 0x20c2e3402580f6) (w 0x2d4180844d0fda 0xc8c105831b0b6e 0x17b40e8870f0156 0x674012800d0002)))) (q (q (q (w 0x33415f4025801a 0x2014c1410276 0xa4037802f8bda 0xc8c0e34029804a) (w 0x94014802f0e1e 0x3c24540258002 0x53c369400f804a 0x122c259847b099e)) (q (w 0x5a007c025001e 0x3c00f848b09a2 0x18c4108831a801f 0x5e006811f03ba) (w 0xfec1af82490d25 0x6442388419031e 0x12c405a831b063e 0xcac22e4025801a))) (q (q (w 0x16940084025804a 0x83c2338635025a 0x9422d87370656 0x3bc05b81e303c2) (w 0x122c03d84cf016a 0x4603d800d0942 0x1a32012c0a308e1 0x4423d40298036)) (q (w 0x6c23d81050036 0x14c27484568023 0x2dc03f862b0656 0xc8c0ad402f816a) (w 0x1862019c00d00fe 0x4405a862b0fba 0x35401780290036 0x107c02981190022))))) (q (q (q (q (w 0x4413680d501b2 0x340ce4011801a 0x4600180108053 0x46008801b003d) (w 0xc6a00fc0710065 0x3426e402f801a 0xde006859a806b 0x10a01cc00d0c35)) (q (w 0x58c238400d801a 0xf60a284708077 0x1aa01fc14908e1 0x66c23840418312) (w 0x11e0a384708087 0x11c2025c18902a1 0x1dc4238404d8bea 0x15e0c4844e809f))) (q (q (w 0x11c202dc78508e1 0x61c238405f8a5e 0x1960b0847080c7 0x11c2033c19508e1) (w 0x8c2384069818a 0xb601684708047 0x121a000c0110001 0x552035c011001e)) (q (w 0x3f422b406d8732 0x9b41958323006a 0x44243806b00fe 0x76c03d80fb0f56) (w 0xcac03f40358006 0x1be008849680d7 0x44035801d08b9 0x5ac0078001006a)))) (q (q (q (w 0x1bc00884b30da6 0x3ac007401d8006 0x16400e806f0022 0x7623d80030002) (w 0x125a01ac0e701dd 0x1940d1848b0e72 0x2c400880e50012 0x7400080e7006a)) (q (w 0xec0d48042806b 0x8c0fe8013008e 0x8e0148035003a 0xa606c825d0065) (w 0xd400e80ef0059 0x1262011c0030046 0x12b2016c0110446 0xb4011807b0996))) (q (q (w 0x732019c0ef0236 0x120c02080070856 0x7c02980d90522 0x400e80b10046) (w 0xa4406c40078066 0x1c09d81410c4a 0x1e00180010066 0x1bc24584cb0045)) (q (w 0x1e9c11c821e803f 0x1bc245801f0112 0xa2003c0070046 0x764036401f80a6) (w 0x1e00180068067 0x135c274818b0e71 0xb411c807b07d2 0x407580230236)))))) (q (q (q (q (q (w 0xb60778023800e 0x840bc81ed005d 0xb4c31881b307fe 0x3fc09f87f88043) (w 0x18bc024817b0686 0xa4c01b87930056 0x8413082cf001a 0x2c400880e50012)) (q (w 0x1c000802d0046 0x400380eb003a 0x3c24b40018006 0x600180010022) (w 0x1400040078452 0x361138000800b 0x2007c2430001 0xe40004011820e))) (q (q (w 0x8637a8000803b 0x2011c6e70001 0x15c000402d809e 0xde3c48000806b) (w 0x201cc5030001 0x22c000403b83e6 0x12610b80008083 0x2027c05f0001)) (q (w 0x1a4000405780c6 0x17e402800080b3 0x2031c12f0001 0x39c00840018302) (w 0x10c01e805e80cb 0x3fa01ec571009e 0x1b7c005804f80c6 0x1402d400b80ca)))) (q (q (q (w 0x19436f800b008e 0xfac00a847e8017 0x5c4063401580f6 0x124031805b839a) (w 0x1662024c00500ca 0x3c003802103aa 0x1d4a02fc00500ca 0x1ac379802d06b6)) (q (w 0x740ac80650016 0x8a016c04900be 0x9409c4023801e 0x42408882ab00b2) (w 0xbc195863100a2 0x75404e800f0016 0x8c00780070042 0x52000c0050002))) (q (q (w 0x60168001003a 0x740ac867100b5 0x52011c00100ca 0x4011801d0072) (w 0x1cb402786ca8003 0x1940028001007e 0x27c02640018022 0x1fb40d880170042)) (q (w 0x74008815900ce 0x6005800100ca 0xf4006817d0ff1 0x83400d805703f6) (w 0xec002804301fe 0x4032800b008e 0x1040078006802b 0x40058005002a))))) (q (q (q (q (w 0x1c17c8174800f 0x8340fe80130036 0xec00280430346 0x403280470016) (w 0x6c3d08618800b 0x6400280ed041a 0x4023800b0076 0x1a9c01d400180ca)) (q (w 0x69c02e84e503fa 0x70401984e4800b 0x140da4007834e 0x125400384a6800b) (w 0x41f783570036 0x7400081a1000a 0x12e41f48006800b 0xfbc002849700f6))) (q (q (w 0x7400081a10036 0xaca002c4b3034a 0x7bc00b81a3037a 0xdcc367813d0426) (w 0x140d0801d02b2 0x160d280e70002 0x1e00086a70d7d 0x19f40d580370459)) (q (w 0x1fc0148653000e 0x564058801b0002 0x684002801d003e 0xea003c00501d6) (w 0x13940fe800b8096 0xfa400081b50976 0x1c00281a10162 0xb5c311400f80f6)))) (q (q (q (w 0x3402287f88027 0x3b4078819308d6 0x112c3fa8117016a 0x2407f801b0026) (w 0x1fe200ac0b1006a 0x3c40c9846b001a 0x112c3fa8117016a 0x54018802b00c2)) (q (w 0x2400d820d004e 0x3fc0588001006a 0x154009844a801b 0x834006802700a6) (w 0x24038800f0016 0xfa40da8007006a 0x14058800100f6 0x4400181a50342))) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h48 h55 h79 h84 h86 h95 h107 h109 h112 h119 h123 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1401,(R (R Z3122 u123 123) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z391,(R u98 Z1836 98),Z4046,Z391⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z2163 98),(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z2699 u84 84) u114 114),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨Z172,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u63 Z3269 63),Z172⟩,⟨(R u65 Z446 65),(R u98 Z1937 98),Z4077,(R u65 Z446 65)⟩,⟨(R u15 Z779 15),(R (R u107 Z2222 107) u123 123),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u86 Z2795 86),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u86 Z276 86),Z1529,Z3901,(R u86 Z276 86)⟩,⟨(R u107 Z548 107),(R Z2005 u119 119),Z4158,(R u107 Z548 107)⟩,⟨Z934,(R (R (R Z2376 u109 109) u112 112) u126 126),Z934,Z934⟩,⟨Z1235,Z2946,Z1235,Z1235⟩⟩,⟨⟨Z330,(R u98 Z1739 98),Z3944,Z330⟩,⟨Z612,(R Z2061 u112 112),Z612,Z612⟩,⟨(R u86 Z1052 86),Z2636,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1357,(R (R (R Z3017 u90 90) u114 114) u126 126),Z1357,Z1357⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1426,(R (R Z3175 u109 109) u126 126),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z398,(R u98 Z1841 98),Z4053,Z398⟩,⟨Z718,(R u107 Z2201 107),Z718,Z718⟩,⟨Z1129,(R (R (R Z2726 u55 55) u61 61) u181 181),Z1129,Z1129⟩⟩,⟨⟨Z194,(R Z1494 u95 95),Z3325,Z194⟩,⟨(R u65 Z452 65),(R u98 Z1944 98),Z4110,(R u65 Z452 65)⟩,⟨(R u15 Z785 15),(R u107 Z2258 107),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨Z1192,Z2897,Z1192,Z1192⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z1628 u31 31) u160 160),(R (R Z3909 u48 48) u112 112),(R u86 Z283 86)⟩,⟨Z593,(R Z2010 u119 119),Z593,Z593⟩,⟨Z962,Z2488,Z962,Z962⟩,⟨(R Z1259 u17 17),Z2956,(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨Z345,(R u107 Z1780 107),(R (R Z3952 u48 48) u112 112),Z345⟩,⟨Z616,(R u107 Z2093 107),Z616,Z616⟩,⟨(R u86 Z1059 86),(R (R Z2645 u119 119) u123 123),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R Z1366 u31 31) u155 155),(R u63 Z3029 63),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1441 u84 84) u90 90),(R (R u62 (R Z3201 u61 61) 62) u190 190),(R u65 Z118 65)⟩,⟨Z402,Z1881,Z4061,Z402⟩,⟨Z722,(R u107 Z2209 107),Z722,Z722⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R Z2749 u119 119),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1499 u95 95),Z3525,(R u65 Z231 65)⟩,⟨(R (R Z509 u66 66) u90 90),Z1958,(R (R Z4136 u48 48) u112 112),(R (R Z509 u66 66) u90 90)⟩,⟨Z820,(R Z2275 u112 112),Z820,Z820⟩,⟨(R u86 Z1212 86),(R (R Z2909 u119 119) u128 128),(R u86 Z1212 86),(R u86 Z1212 86)⟩⟩,⟨⟨(R u86 Z293 86),Z1644,Z3916,(R u86 Z293 86)⟩,⟨Z598,Z2041,Z598,Z598⟩,⟨(R (R Z966 u81 81) u84 84),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1280,(R Z2960 u123 123),Z1280,Z1280⟩⟩,⟨⟨(R Z351 u79 79),Z1791,(R (R Z4025 u48 48) u112 112),(R Z351 u79 79)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 Z2145 98),(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨Z1069,(R Z2671 u50 50),Z1069,Z1069⟩,⟨Z1381,Z3075,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1447,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u65 Z128 65)⟩,⟨(R u1 Z420 1),(R (R Z1903 u97 97) u109 109),Z4073,(R u1 Z420 1)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u107 Z2218 107),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1176 u95 95),(R u62 Z2755 62),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),(R u62 Z1504 62),Z3774,(R u65 Z238 65)⟩,⟨Z541,(R (R (R Z1984 u47 47) u55 55) u167 167),Z4153,Z541⟩,⟨(R (R Z828 u79 79) u112 112),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),(R (R Z828 u79 79) u112 112),(R (R Z828 u79 79) u112 112)⟩,⟨(R u86 Z1222 86),(R (R Z2935 u61 61) u185 185),(R u86 Z1222 86),(R u86 Z1222 86)⟩⟩,⟨⟨Z310,(R (R Z1656 u95 95) u128 128),Z3925,Z310⟩,⟨Z604,Z2053,Z604,Z604⟩,⟨Z1038,(R (R Z2616 u55 55) u179 179),Z1038,Z1038⟩,⟨(R u18 Z1299 18),Z2965,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z381,(R u98 Z1826 98),Z4038,Z381⟩,⟨Z652,(R u98 Z2157 98),Z652,Z652⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2690,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3117,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1404,(R u127 Z3161 127),(R u65 Z24 65)⟩,⟨Z395,(R u98 Z1837 98),Z4047,Z395⟩,⟨Z701,(R u107 Z2197 107),Z701,Z701⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R (R Z2721 u55 55) u61 61) u181 181),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨Z185,Z1478,(R u63 Z3271 63),Z185⟩,⟨(R u65 Z447 65),(R u98 Z1938 98),(R (R Z4105 u48 48) u112 112),(R u65 Z447 65)⟩,⟨(R u15 Z780 15),(R u107 Z2252 107),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1182,(R (R Z2881 u55 55) u184 184),Z1182,Z1182⟩⟩,⟨⟨Z277,(R u86 Z1534 86),Z3902,Z277⟩,⟨(R u107 Z554 107),(R Z2007 u119 119),Z4160,(R u107 Z554 107)⟩,⟨Z935,(R (R (R Z2378 u109 109) u112 112) u126 126),Z935,Z935⟩,⟨Z1239,Z2947,Z1239,Z1239⟩⟩,⟨⟨Z332,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3945,Z332⟩,⟨Z613,(R Z2062 u112 112),Z613,Z613⟩,⟨(R u86 Z1053 86),(R (R Z2641 u119 119) u123 123),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1361,(R u63 Z3019 63),Z1361,Z1361⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1427,(R (R u62 (R Z3198 u61 61) 62) u190 190),(R u1 Z99 1)⟩,⟨Z399,Z1850,(R (R Z4056 u48 48) u112 112),Z399⟩,⟨Z719,(R u107 Z2203 107),Z719,Z719⟩,⟨Z1132,Z2744,Z1132,Z1132⟩⟩,⟨⟨(R u65 Z221 65),(R Z1495 u95 95),Z3328,(R u65 Z221 65)⟩,⟨Z455,(R u98 Z1948 98),Z4111,Z455⟩,⟨Z814,(R u107 Z2259 107),Z814,Z814⟩,⟨Z1202,Z2904,Z1202,Z1202⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1629 u31 31) u160 160),Z3912,(R u86 Z287 86)⟩,⟨Z594,Z2011,Z594,Z594⟩,⟨Z963,Z2499,Z963,Z963⟩,⟨Z1273,Z2957,Z1273,Z1273⟩⟩,⟨⟨(R Z347 u79 79),(R u107 Z1781 107),Z3955,(R Z347 u79 79)⟩,⟨Z617,(R u107 Z2094 107),Z617,Z617⟩,⟨Z1063,(R (R Z2646 u119 119) u123 123),Z1063,Z1063⟩,⟨Z1369,(R u63 Z3031 63),Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1442 u84 84) u90 90),(R u63 Z3233 63),(R u65 Z125 65)⟩,⟨Z403,Z1882,Z4063,Z403⟩,⟨Z723,(R u107 Z2211 107),Z723,Z723⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2750 u119 119),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z232 65),Z1500,Z3560,(R u65 Z232 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R Z4137 u48 48) u112 112),(R (R Z510 u66 66) u90 90)⟩,⟨(R (R Z825 u79 79) u112 112),(R u45 Z2283 45),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1216,(R (R Z2910 u119 119) u128 128),Z1216,Z1216⟩⟩,⟨⟨Z300,Z1649,Z3918,Z300⟩,⟨Z600,Z2043,Z600,Z600⟩,⟨(R (R Z967 u81 81) u84 84),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2961 u123 123),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R Z352 u79 79),(R u107 Z1792 107),Z4030,(R Z352 u79 79)⟩,⟨(R u45 Z628 45),(R u98 Z2148 98),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2678,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3111,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u63 (R u62 Z3265 62) 63),(R u65 Z129 65)⟩,⟨(R u65 Z437 65),(R (R Z1904 u97 97) u109 109),Z4074,(R u65 Z437 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R u107 Z2219 107) u123 123),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2782,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),(R u62 Z1510 62),Z3800,(R u65 Z239 65)⟩,⟨(R u107 Z542 107),Z1985,Z4154,(R u107 Z542 107)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R u86 Z1223 86),Z2943,(R u86 Z1223 86),(R u86 Z1223 86)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1657 u95 95) u128 128),Z3928,(R u15 Z314 15)⟩,⟨Z605,Z2056,Z605,Z605⟩,⟨Z1039,Z2623,Z1039,Z1039⟩,⟨Z1341,(R u62 Z2966 62),Z1341,Z1341⟩⟩,⟨⟨Z384,(R u98 Z1827 98),(R (R Z4041 u48 48) u112 112),Z384⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z2158 98),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R Z2695 u84 84) u114 114),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3118 u123 123) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1407,(R u127 Z3163 127),(R u65 Z25 65)⟩,⟨Z396,(R u98 Z1838 98),Z4048,Z396⟩,⟨Z711,(R u107 Z2198 107),Z711,Z711⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R (R Z2722 u55 55) u61 61) u181 181),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1479,(R u63 Z3273 63),(R (R Z190 u66 66) u84 84)⟩,⟨(R u65 Z449 65),(R u98 Z1942 98),Z4108,(R u65 Z449 65)⟩,⟨(R u15 Z782 15),(R u107 Z2253 107),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨Z1190,(R (R Z2883 u55 55) u184 184),Z1190,Z1190⟩⟩,⟨⟨(R u86 Z281 86),(R u86 Z1540 86),Z3903,(R u86 Z281 86)⟩,⟨(R u107 Z558 107),(R Z2008 u119 119),Z4163,(R u107 Z558 107)⟩,⟨Z960,(R (R (R Z2379 u109 109) u112 112) u126 126),Z960,Z960⟩,⟨Z1248,Z2948,Z1248,Z1248⟩⟩,⟨⟨Z333,Z1746,Z3946,Z333⟩,⟨Z614,(R Z2063 u112 112),Z614,Z614⟩,⟨(R u86 Z1057 86),(R (R Z2642 u119 119) u123 123),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z1363 u31 31) u155 155),(R u63 Z3023 63),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1430,(R (R u62 (R Z3199 u61 61) 62) u190 190),(R u65 Z115 65)⟩,⟨Z400,Z1852,Z4059,Z400⟩,⟨Z720,(R u107 Z2205 107),Z720,Z720⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R Z2747 u119 119),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1496 u95 95),Z3488,(R u65 Z225 65)⟩,⟨Z486,(R u98 Z1949 98),Z4112,Z486⟩,⟨Z815,Z2265,Z815,Z815⟩,⟨(R u86 Z1210 86),(R (R Z2906 u119 119) u128 128),(R u86 Z1210 86),(R u86 Z1210 86)⟩⟩,⟨⟨Z288,(R (R Z1630 u31 31) u160 160),Z3913,Z288⟩,⟨Z595,Z2021,Z595,Z595⟩,⟨(R (R Z964 u81 81) u84 84),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1274,Z2958,Z1274,Z1274⟩⟩,⟨⟨(R Z348 u79 79),(R u107 Z1789 107),Z3959,(R Z348 u79 79)⟩,⟨Z618,(R u107 Z2106 107),Z618,Z618⟩,⟨Z1064,Z2647,Z1064,Z1064⟩,⟨Z1370,(R u63 Z3036 63),Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1444 u84 84) u90 90),(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u61 61) 63) u191 191),(R u65 Z126 65)⟩,⟨Z404,Z1894,Z4067,Z404⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u107 Z2214 107),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨Z1156,(R Z2752 u119 119),Z1156,Z1156⟩⟩,⟨⟨(R u65 Z233 65),Z1501,Z3613,(R u65 Z233 65)⟩,⟨Z512,(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R Z4138 u48 48) u112 112),Z512⟩,⟨(R (R Z826 u79 79) u112 112),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,⟨Z1217,(R Z2911 u128 128),Z1217,Z1217⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1654 u95 95) u128 128),Z3923,(R u15 Z308 15)⟩,⟨Z601,Z2044,Z601,Z601⟩,⟨(R u18 Z985 18),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2962 u123 123),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z362,(R Z1795 u97 97),Z4034,Z362⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z2151 98),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2679,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3112,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u63 (R u62 Z3266 62) 63),(R u65 Z130 65)⟩,⟨(R u65 Z440 65),(R u98 Z1932 98),Z4075,(R u65 Z440 65)⟩,⟨Z777,(R (R u107 Z2220 107) u123 123),Z777,Z777⟩,⟨(R (R Z1179 u95 95) u119 119),(R u86 Z2783 86),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z244,(R u62 Z1516 62),Z3866,Z244⟩,⟨Z546,Z1988,Z4155,Z546⟩,⟨Z917,Z2329,Z917,Z917⟩,⟨(R u86 Z1224 86),Z2944,(R u86 Z1224 86),(R u86 Z1224 86)⟩⟩,⟨⟨(R u15 Z320 15),(R u98 Z1735 98),(R (R Z3931 u48 48) u112 112),(R u15 Z320 15)⟩,⟨Z606,(R Z2058 u112 112),Z606,Z606⟩,⟨(R (R Z1044 u17 17) u22 22),Z2624,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z1350,Z2994,Z1350,Z1350⟩⟩,⟨⟨Z386,(R u98 Z1828 98),Z4044,Z386⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z2160 98),(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R Z2696 u84 84) u114 114),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1394,(R (R Z3119 u123 123) u128 128),Z1394,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1413,(R u127 Z3165 127),(R u65 Z28 65)⟩,⟨Z397,(R u98 Z1839 98),Z4050,Z397⟩,⟨Z713,(R u107 Z2200 107),Z713,Z713⟩,⟨(R u86 Z1126 86),(R (R (R Z2724 u55 55) u61 61) u181 181),(R u86 Z1126 86),(R u86 Z1126 86)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1480,Z3317,(R (R Z191 u66 66) u84 84)⟩,⟨(R u65 Z450 65),(R u98 Z1943 98),Z4109,(R u65 Z450 65)⟩,⟨(R u15 Z783 15),(R u107 Z2257 107),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1191,(R (R Z2884 u55 55) u184 184),Z1191,Z1191⟩⟩,⟨⟨Z282,(R (R Z1549 u90 90) u126 126),Z3906,Z282⟩,⟨(R Z559 u79 79),(R Z2009 u119 119),Z4165,(R Z559 u79 79)⟩,⟨Z961,(R u127 (R u107 Z2425 107) 127),Z961,Z961⟩,⟨Z1251,Z2955,Z1251,Z1251⟩⟩,⟨⟨Z342,(R u107 Z1777 107),Z3949,Z342⟩,⟨Z615,Z2064,Z615,Z615⟩,⟨(R u86 Z1058 86),(R Z2644 u123 123),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z1364 u31 31) u155 155),(R u63 Z3025 63),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1439,(R (R u62 (R Z3200 u61 61) 62) u190 190),(R u65 Z117 65)⟩,⟨Z401,(R u45 Z1866 45),Z4060,Z401⟩,⟨Z721,(R u107 Z2207 107),Z721,Z721⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R Z2748 u119 119),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1497 u95 95),Z3496,(R u65 Z227 65)⟩,⟨Z498,Z1955,(R (R Z4135 u48 48) u112 112),Z498⟩,⟨Z817,Z2269,Z817,Z817⟩,⟨(R u86 Z1211 86),(R (R Z2907 u119 119) u128 128),(R u86 Z1211 86),(R u86 Z1211 86)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z1631 u31 31) u160 160),Z3914,(R u86 Z289 86)⟩,⟨Z597,Z2040,Z597,Z597⟩,⟨(R (R Z965 u81 81) u84 84),Z2525,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1277,(R Z2959 u123 123),Z1277,Z1277⟩⟩,⟨⟨(R Z350 u79 79),(R u107 Z1790 107),Z4019,(R Z350 u79 79)⟩,⟨(R u15 Z621 15),(R (R Z2115 u97 97) u109 109),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1065,Z2652,Z1065,Z1065⟩,⟨Z1375,Z3071,Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1446 u84 84) u90 90),(R u127 Z3255 127),(R u65 Z127 65)⟩,⟨Z405,(R (R Z1900 u97 97) u109 109),(R (R Z4070 u48 48) u112 112),Z405⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R u107 Z2217 107) u123 123),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1167,Z2753,Z1167,Z1167⟩⟩,⟨⟨(R u65 Z237 65),Z1503,Z3756,(R u65 Z237 65)⟩,⟨(R u15 Z518 15),(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R Z4139 u48 48) u112 112),(R u15 Z518 15)⟩,⟨(R (R Z827 u79 79) u112 112),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨Z1218,Z2912,Z1218,Z1218⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1655 u95 95) u128 128),Z3924,(R u15 Z309 15)⟩,⟨Z603,Z2047,Z603,Z603⟩,⟨Z1023,Z2594,Z1023,Z1023⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2964 u123 123),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z373,(R u34 Z1811 34),Z4035,Z373⟩,⟨Z650,(R u98 Z2154 98),Z650,Z650⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2681,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R Z1391 u123 123),Z3113,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u63 (R u62 Z3268 62) 63),Z139⟩,⟨(R u65 Z443 65),(R u98 Z1936 98),Z4076,(R u65 Z443 65)⟩,⟨(R u15 Z778 15),(R (R u107 Z2221 107) u123 123),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u86 Z2789 86),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z275,(R u86 Z1528 86),Z3900,Z275⟩,⟨(R u107 Z547 107),Z1993,Z4156,(R u107 Z547 107)⟩,⟨Z922,(R u62 (R u45 Z2339 45) 62),Z922,Z922⟩,⟨Z1228,Z2945,Z1228,Z1228⟩⟩,⟨⟨Z329,(R u98 Z1736 98),Z3938,Z329⟩,⟨Z607,(R Z2059 u112 112),Z607,Z607⟩,⟨(R u86 Z1051 86),Z2630,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1351,(R (R (R Z3016 u90 90) u114 114) u126 126),Z1351,Z1351⟩⟩,⟨⟨Z388,(R u98 Z1829 98),Z4045,Z388⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z2161 98),(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R Z2697 u84 84) u114 114),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1400,(R (R Z3120 u123 123) u128 128),Z1400,Z1400⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
