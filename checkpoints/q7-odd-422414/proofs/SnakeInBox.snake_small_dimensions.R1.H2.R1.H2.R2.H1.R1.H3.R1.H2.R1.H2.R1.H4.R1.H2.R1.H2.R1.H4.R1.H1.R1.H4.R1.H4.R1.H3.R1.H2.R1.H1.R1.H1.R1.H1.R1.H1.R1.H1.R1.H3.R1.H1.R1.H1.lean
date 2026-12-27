import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2521772 : Store4 := (node (node (node (node (node (lf 90119) (lf 90068884532266470469812234) (lf 50033618214931) (lf 3293509)) (node (lf 43433863667727) (lf 63225475784723) (lf 6510338139) (lf 126454038577176)) (node (lf 972865490711134356) (lf 70922862567481) (lf 136904835670185) (lf 11677646894)) (node (lf 864779649611399312) (lf 129206509461643) (lf 2039929) (lf 1597554))) (node (node (lf 2617368583) (lf 7315365933) (lf 3468384250458863616022) (lf 3342697)) (node (lf 88520417992841) (lf 16443154581) (lf 4722803383716452892704) (lf 15369207836)) (node (lf 1286173) (lf 11953940565911115726914) (lf 1071986469458690218) (lf 123157516910646)) (node (lf 1482915) (lf 15906480269) (lf 8255266875) (lf 15435874390))) (node (node (lf 110510650499207) (lf 97318524477583) (lf 136904298930389) (lf 100065222246416)) (node (lf 12013707411) (lf 35737953558569) (lf 106993846205060452603936802) (lf 1875998)) (node (lf 990879889489084564) (lf 98531217785703672605851654) (lf 16040714415) (lf 15369453626)) (node (lf 100617059377319) (lf 8781650092016033906830) (lf 1949918) (lf 15033303136))) (node (node (lf 24740957921293) (lf 106114751783085) (lf 53332555817037) (lf 85772107743256)) (node (lf 47832447000599) (lf 12550815914) (lf 531481387455791142) (lf 737315)) (node (lf 53328528777241) (lf 14027399367) (lf 13724918087123332661300) (lf 12885819456)) (node (lf 7046897705) (lf 101553901350691461298487368) (lf 3195173) (lf 15704408170)))) (node (node (node (lf 1204359) (lf 129205167038635) (lf 6241820755) (lf 3293511)) (node (lf 113809185431687) (lf 63225878437907) (lf 6376087639) (lf 136349643374616)) (node (lf 1269787) (lf 1581232) (lf 67627280851019) (lf 126455514972206)) (node (lf 1008911880453030032) (lf 5436448843) (lf 4722911483303528431672) (lf 13825163342))) (node (node (lf 11208302727) (lf 11879686285) (lf 1777753) (lf 3342709)) (node (lf 97317584773257) (lf 65424767508519) (lf 123710025179345) (lf 10469916700)) (node (lf 3394345040695296950284) (lf 1679561) (lf 1941613) (lf 128655075131446)) (node (lf 1482925) (lf 423382350740144198) (lf 1999084) (lf 16643981398))) (node (node (lf 1138699) (lf 1071953480082866318) (lf 123709622395033) (lf 13087408144)) (node (lf 15944596496403) (lf 66524279136281) (lf 827491) (lf 933918)) (node (lf 1318945) (lf 127007486173319) (lf 508966138500743216) (lf 12483182650)) (node (lf 100617059360903) (lf 62127843434569) (lf 8657969249) (lf 15705350250))) (node (node (lf 95118293082253) (lf 106114751783057) (lf 53332555767837) (lf 95667712540696)) (node (lf 100615582834823) (lf 35738222026805) (lf 1071984270166999238) (lf 15436374118)) (node (lf 53330676293657) (lf 15638077641) (lf 16443416757) (lf 704579)) (node (lf 15637749927) (lf 114912858284177) (lf 3326245) (lf 16643981426)))) (node (node (node (lf 1335435) (lf 129205167022219) (lf 16443449557) (lf 3211609)) (node (lf 783705509597364358) (lf 102816619585683) (lf 6376054815) (lf 100066027552796)) (node (lf 50031738724379) (lf 581699) (lf 549498535348355114) (lf 136351119769646)) (node (lf 811043) (lf 14027432139) (lf 16712106216) (lf 128656685744206))) (node (node (lf 11208417415) (lf 1433647) (lf 66526963769431) (lf 3277185)) (node (lf 7674638247921714299016) (lf 531454995955236886) (lf 123709622460577) (lf 12214255646)) (node (lf 121506840682651) (lf 1876181) (lf 15906726061) (lf 105565599039546)) (node (lf 1368103) (lf 114912858300559) (lf 16376496348) (lf 15435874394))) (node (node (lf 10403029131) (lf 35737416622125) (lf 1117012018828214424) (lf 123154966773776)) (node (lf 117108525703317) (lf 66524816023593) (lf 1876195) (lf 12215148598)) (node (lf 53328528793629) (lf 1646665) (lf 67627683438643) (lf 113262583201856)) (node (lf 6715398561535624495238) (lf 62127843434513) (lf 3162371) (lf 1876082))) (node (node (lf 1171471) (lf 797232803100295312) (lf 123709890928797) (lf 10201096216)) (node (lf 3246771085906328846344) (lf 33539064438813) (lf 1071983720075411622) (lf 933923)) (node (lf 123705863938201) (lf 15638012041) (lf 8121147479) (lf 15033983072)) (node (lf 1044931881915957384) (lf 1008921229322191048) (lf 3211577) (lf 1044931881915957384)))) (node (node (node (lf 873787397950750854) (lf 1417261) (lf 16443416725) (lf 3342691)) (node (lf 2951695242168969052172) (lf 4094107701) (lf 1843297) (lf 113260167282716)) (node (lf 85772310036618) (lf 1630403) (lf 130307900334251) (lf 13087719478)) (node (lf 1859747) (lf 14832771277) (lf 8255332459) (lf 737366))) (node (node (lf 22541666230281) (lf 25841342136334) (lf 66526963769429) (lf 9663922192)) (node (lf 1204243) (lf 12282380438) (lf 1013431976446263456) (lf 13825064990)) (node (lf 121506840682637) (lf 56630687899719) (lf 16040943823) (lf 12482953274)) (node (lf 56628540203047) (lf 8191291231262545068174) (lf 1007711) (lf 16643981402))) (node (node (lf 13624270987) (lf 62125695688721) (lf 4501428942933745811482) (lf 128652524994576)) (node (lf 1237015) (lf 67624059232299) (lf 1892455) (lf 1597603)) (node (lf 35736342749201) (lf 5973352521) (lf 4501537041969656250418) (lf 12885729344)) (node (lf 2751782921) (lf 62128917192777) (lf 3326211) (lf 15435956326))) (node (node (lf 25840603750411) (lf 1466419) (lf 14832803997) (lf 10201284632)) (node (lf 119307817394325) (lf 11658617006051033448476) (lf 62129454243881) (lf 100067235512366)) (node (lf 106113677861009) (lf 58829979639883) (lf 7986896951) (lf 15705071722)) (node (lf 32438747488267) (lf 63227757764691) (lf 3178821) (lf 32438747488267))))) (node (node (node (node (lf 548871) (lf 102816082665643) (lf 63227757748243) (lf 3342661)) (node (lf 96216999387275) (lf 32439284424723) (lf 6510338135) (lf 128653061865496)) (node (lf 972861642219094152) (lf 576496490458316832) (lf 1049465172316979368) (lf 11677679662)) (node (lf 1008894837687255184) (lf 927853687049044106) (lf 66527500640313) (lf 16643981379))) (node (node (lf 4765048839) (lf 11879686315) (lf 4353854988144777773078) (lf 3244397)) (node (lf 97317584773263) (lf 134152566751380) (lf 123710025212121) (lf 126454307012636)) (node (lf 51129237020685) (lf 1646787) (lf 1071986469458493610) (lf 12214640694)) (node (lf 1417385) (lf 8707854109071898132620) (lf 8255135803) (lf 15704342614))) (node (node (lf 92919001391241) (lf 131403519221927) (lf 123709622493337) (lf 102264245534736)) (node (lf 10403111059) (lf 35737953558553) (lf 106994141370980030466244642) (lf 15435874334)) (node (lf 990879889489084556) (lf 98531217821732469624815622) (lf 1076488969238724782) (lf 126456320278586)) (node (lf 127005338443943) (lf 1712209) (lf 8658034801) (lf 15033319520))) (node (node (lf 42333143965709) (lf 97318524526737) (lf 53332555816989) (lf 10200793112)) (node (lf 47830836371475) (lf 12550815898) (lf 131407277777063) (lf 1335386)) (node (lf 53328528777233) (lf 14564270279) (lf 16712114389) (lf 12885835840)) (node (lf 7046766601) (lf 123709085573325) (lf 3227941) (lf 136355146301546)))) (node (node (node (lf 1335431) (lf 102816082649227) (lf 7852433491) (lf 3342663)) (node (lf 113811198713999) (lf 102816619602099) (lf 6376087631) (lf 10469228572)) (node (lf 17044376608787) (lf 1581216) (lf 59930564976683) (lf 128654538260526)) (node (lf 319523) (lf 6241787981) (lf 4722911483302723125304) (lf 123159127523406))) (node (node (lf 10134610055) (lf 15906250925) (lf 53332287348821) (lf 3252619)) (node (lf 114910844690577) (lf 531455546046693414) (lf 123710025179297) (lf 136349911810076)) (node (lf 3394471143134332141588) (lf 1745097) (lf 62129722712141) (lf 12214730806)) (node (lf 1876141) (lf 423382350740144142) (lf 1999068) (lf 15033172058))) (node (node (lf 2885787659) (lf 1071953480082833550) (lf 136904298930329) (lf 113259361976336)) (node (lf 46731190542357) (lf 35737953542169) (lf 860261) (lf 16643981342)) (node (lf 18144022470681) (lf 927851487757353094) (lf 576522881958805552) (lf 136351925076026)) (node (lf 127005875364007) (lf 44535523123217) (lf 8657969217) (lf 917605))) (node (node (lf 112710479126669) (lf 106114751766673) (lf 53332555702301) (lf 100065759117336)) (node (lf 83573018345606) (lf 35738222026797) (lf 1071984270166999206) (lf 15704809578)) (node (lf 53330676293649) (lf 14027399305) (lf 1117027413064843444) (lf 1597526)) (node (lf 11879653513) (lf 123709085573265) (lf 3162407) (lf 11879653513)))) (node (node (node (lf 1597579) (lf 6862972516324592599178) (lf 14564368533) (lf 3244381)) (node (lf 927837190347636870) (lf 819754100241744018) (lf 6375989279) (lf 102265050841116)) (node (lf 50031738740763) (lf 614467) (lf 549497984988561450) (lf 102266795671606)) (node (lf 1368227) (lf 14832738507) (lf 16712106200) (lf 13825343566))) (node (node (lf 13355901063) (lf 26391433527334) (lf 53332287348761) (lf 3309953)) (node (lf 7674638256168252850316) (lf 100617327796375) (lf 1013431976714764496) (lf 12482723870)) (node (lf 86322065875085) (lf 1026937276964864194) (lf 15906480301) (lf 12482797626)) (node (lf 30239724216359) (lf 122609573945543) (lf 1056891) (lf 15704342618))) (node (node (lf 11476770955) (lf 35737416622121) (lf 67626206978131) (lf 9664503824)) (node (lf 954848893111279762) (lf 66524816023577) (lf 1908965) (lf 12482723875)) (node (lf 18144022437905) (lf 5436416071) (lf 4501537042520553046098) (lf 12885606464)) (node (lf 8486285992611741450374) (lf 62128917192781) (lf 3187075) (lf 16643981413))) (node (node (lf 25840603766799) (lf 864788446912544912) (lf 15101305037) (lf 13087473688)) (node (lf 119307280507029) (lf 35738221977629) (lf 1908841) (lf 1335410)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 8121147447) (lf 1876163)) (node (lf 1400875) (lf 941365585509941392) (lf 3277117) (lf 1400875)))) (node (node (node (lf 1105927) (lf 4094009387) (lf 48934106587207) (lf 3178857)) (node (lf 2951695242168969052168) (lf 7852236853) (lf 53332555800657) (lf 10469687324)) (node (lf 102265051635858) (lf 1663171) (lf 130307900137643) (lf 113261912113206)) (node (lf 368681) (lf 15906513101) (lf 8255332443) (lf 15033172054))) (node (node (lf 40133852274697) (lf 97318524510375) (lf 66526963769417) (lf 9663963152)) (node (lf 3025491222364862709779) (lf 12282282134) (lf 1013430876934635680) (lf 704542)) (node (lf 121506572181645) (lf 56630687948871) (lf 16040943791) (lf 12482986042)) (node (lf 56628003266567) (lf 8781587041621250719886) (lf 974943) (lf 15369764960))) (node (node (lf 11476885643) (lf 62126769446957) (lf 4501428942383386017818) (lf 9664593936)) (node (lf 17044108140563) (lf 549472143847866394) (lf 531481937547378758) (lf 13825761358)) (node (lf 53328528793617) (lf 7047094345) (lf 2007157) (lf 15369502784)) (node (lf 7046766631) (lf 53331750363153) (lf 3350935) (lf 15435972710))) (node (node (lf 43432789794827) (lf 32439284441139) (lf 14832738461) (lf 123155503644696)) (node (lf 119307280490633) (lf 11658630518499183001628) (lf 108807751456828358694338600) (lf 105564793733166)) (node (lf 123705863905425) (lf 50033081278475) (lf 7986798679) (lf 917571)) (node (lf 58827831894059) (lf 47834460741651) (lf 3195205) (lf 58827831894059))))) (node (node (node (node (lf 9518817198302440800262) (lf 129204361732267) (lf 63228026183699) (lf 3211591)) (node (lf 113809185431691) (lf 63225878470707) (lf 6510338127) (lf 10201464856)) (node (lf 972865490711134344) (lf 576496490458251296) (lf 1117020815994978472) (lf 123156980039726)) (node (lf 1008911880453062808) (lf 1053954476615417994) (lf 4722911483303528562776) (lf 16644595832))) (node (node (lf 9597689991) (lf 11611234445) (lf 4353854988144777674774) (lf 3309933)) (node (lf 114908697043081) (lf 1499191) (lf 123710025212113) (lf 128653330300956)) (node (lf 51131384569877) (lf 1679555) (lf 1062978719843958954) (lf 15369420854)) (node (lf 1482921) (lf 1695823) (lf 16443613405) (lf 917590))) (node (node (lf 110511187435657) (lf 792729753094504590) (lf 136903762026649) (lf 105562780467216)) (node (lf 12013723795) (lf 66524816023607) (lf 1035953273856082082) (lf 15704342558)) (node (lf 990878240020267148) (lf 127007486189767) (lf 62129722695761) (lf 128655343566906)) (node (lf 100616656707719) (lf 62127843434573) (lf 8658034785) (lf 136354475212896))) (node (node (lf 86321394720907) (lf 106114751783081) (lf 51133398294557) (lf 10200834072)) (node (lf 47832447049751) (lf 12550750362) (lf 128108608413863) (lf 15033720928)) (node (lf 53330676293661) (lf 15638012103) (lf 16712114357) (lf 136352327729216)) (node (lf 11879653543) (lf 114912858316945) (lf 3260709) (lf 934000)))) (node (node (node (lf 1597575) (lf 129205167055019) (lf 6241853525) (lf 3342667)) (node (lf 113811198697611) (lf 100617462112403) (lf 6376087583) (lf 10940022812)) (node (lf 32437673631771) (lf 12953452704) (lf 58830516477995) (lf 11677859886)) (node (lf 352291) (lf 7315628109) (lf 136905641238745) (lf 15369617486))) (node (node (lf 11208351879) (lf 15906218125) (lf 48934106603545) (lf 3187075)) (node (lf 6493974569610265067656) (lf 531455546046693398) (lf 123709890961569) (lf 1335326)) (node (lf 88521223397525) (lf 1745101) (lf 13429720636300764741676) (lf 12214747190)) (node (lf 1876149) (lf 423382350740111374) (lf 1933532) (lf 827482))) (node (node (lf 5033287691) (lf 1071952929991475342) (lf 136903761928345) (lf 9664380944)) (node (lf 86321931657363) (lf 66524816023605) (lf 893029) (lf 11678277678)) (node (lf 18144022470673) (lf 8486430125394151096454) (lf 576522881690370096) (lf 12885450816)) (node (lf 127005338427527) (lf 62128917192783) (lf 8657838145) (lf 1876080))) (node (node (lf 918820095555379338) (lf 106114751733905) (lf 12839352759550854397980) (lf 102264782405656)) (node (lf 100065692762246) (lf 35738222026781) (lf 1044962122311188646) (lf 917539)) (node (lf 88521223381137) (lf 15638143177) (lf 8121147507) (lf 737347)) (node (lf 15637815465) (lf 123709085556881) (lf 3162411) (lf 15637815465)))) (node (node (node (lf 1335443) (lf 8633859947400709554314) (lf 16443482325) (lf 3318163)) (node (lf 1187857) (lf 837768498751226002) (lf 15101321423) (lf 105563585773596)) (node (lf 102814874558611) (lf 680003) (lf 131407546245291) (lf 105565330604086)) (node (lf 1400995) (lf 15906480331) (lf 16712007896) (lf 13825359950))) (node (node (lf 13356032135) (lf 26391433527310) (lf 48934106505241) (lf 83572547584016)) (node (lf 7674638256168252850312) (lf 100617260679318) (lf 1013431976714764448) (lf 12885426206)) (node (lf 121506572230805) (lf 1630279) (lf 1067481769849749676) (lf 13087752250)) (node (lf 56628003282983) (lf 122609439694991) (lf 1056887) (lf 917594))) (node (node (lf 10403045515) (lf 35737416622097) (lf 4501428942933745877066) (lf 15369109520)) (node (lf 954862087250813074) (lf 94300641405253634983526424) (lf 1941733) (lf 12483584058)) (node (lf 35736342749209) (lf 5973286983) (lf 4501537042520553046066) (lf 12885639232)) (node (lf 8486322024707295297670) (lf 53331750395921) (lf 3227907) (lf 16644874360))) (node (node (lf 43432789811215) (lf 864788446912512144) (lf 123709890863261) (lf 113259898847256)) (node (lf 119307817394327) (lf 35738221912093) (lf 66528037642343) (lf 16643981347)) (node (lf 123705863938193) (lf 1663051) (lf 7986896999) (lf 15436636262)) (node (lf 32438747504683) (lf 1008921229187940496) (lf 3309885) (lf 32438747504683)))) (node (node (node (lf 2617319431) (lf 4094042157) (lf 65426915254355) (lf 3211625)) (node (lf 79724190736521) (lf 12148170901) (lf 4722803383716721393696) (lf 10469720092)) (node (lf 102265051635850) (lf 1859779) (lf 129207851638955) (lf 12214517814)) (node (lf 10773348927599370633250) (lf 15906611405) (lf 8255332411) (lf 827478))) (node (node (lf 9740205152083657170950) (lf 97318524510351) (lf 66526963769369) (lf 10939924496)) (node (lf 10134659219) (lf 35737953558581) (lf 1859683) (lf 737310)) (node (lf 720662262378037388) (lf 47834057990151) (lf 16040911055) (lf 123157785346106)) (node (lf 88858040197222780681601030) (lf 8781650092566125297806) (lf 70376932425822) (lf 126458870415456))) (node (node (lf 13624369291) (lf 62126769446953) (lf 1810525) (lf 9664610320)) (node (lf 30238650343447) (lf 549471593488007194) (lf 531481937547378726) (lf 704547)) (node (lf 53330676293663) (lf 7047159881) (lf 66528306159701) (lf 126456722931776)) (node (lf 3825606697) (lf 62127843385361) (lf 3211529) (lf 136354877866086))) (node (node (lf 25840603750407) (lf 63225610018867) (lf 1008927826794610844) (lf 10201374744)) (node (lf 720660063086346376) (lf 1581121) (lf 136904835915977) (lf 13087653934)) (node (lf 123708011454617) (lf 99740291233316286277107722) (lf 7986798647) (lf 1597552)) (node (lf 58827026554891) (lf 63228026200147) (lf 3227973) (lf 58827026554891))))) (node (node (node (node (lf 1138823) (lf 102815948431499) (lf 5973385299) (lf 3227975)) (node (lf 96216999387271) (lf 63225610002451) (lf 6510338079) (lf 10201481240)) (node (lf 972865490711117960) (lf 576496490189815840) (lf 1925227) (lf 15369355310)) (node (lf 1008911880453062800) (lf 1679437) (lf 4722911483303528562744) (lf 13825130574))) (node (node (lf 10134560903) (lf 15906218155) (lf 4353854987594686316566) (lf 3285391)) (node (lf 114910844559501) (lf 31339772796967) (lf 123710025212065) (lf 10469900316)) (node (lf 2213753419977885646860) (lf 1745091) (lf 1071985919098699946) (lf 126456051843126)) (node (lf 1876137) (lf 44535523139655) (lf 16376496348) (lf 933974))) (node (node (lf 900812294652502150) (lf 1071953480082866342) (lf 136904298930377) (lf 9664225296)) (node (lf 12013756563) (lf 31339772715033) (lf 1053967672365564066) (lf 917534)) (node (lf 990879889489035404) (lf 113812943986823) (lf 576522881959002160) (lf 12483166266)) (node (lf 127005875314855) (lf 44535523155985) (lf 8658034753) (lf 15704342629))) (node (node (lf 112710479093899) (lf 97318524493969) (lf 51133398229021) (lf 10939990040)) (node (lf 100615582834835) (lf 102816283967642) (lf 127008828350631) (lf 1876131)) (node (lf 53328528744465) (lf 14564335817) (lf 136905641074869) (lf 13826023502)) (node (lf 11342766217) (lf 123709085573321) (lf 3309861) (lf 16643981424)))) (node (node (node (lf 1204363) (lf 129204361715851) (lf 14832836821) (lf 3293521)) (node (lf 113811198697607) (lf 102816485367955) (lf 6376054863) (lf 95667980976156)) (node (lf 50029859676187) (lf 12953452704) (lf 549498535348551722) (lf 11677876270)) (node (lf 417827) (lf 6241755149) (lf 136905574121688) (lf 126457662455886))) (node (node (lf 13355835527) (lf 1062946280693907596) (lf 53332287348809) (lf 3219847)) (node (lf 7674566190327676371080) (lf 531455546046595094) (lf 123709890896033) (lf 11677319198)) (node (lf 88521223397517) (lf 1876173) (lf 15906726093) (lf 136351656640566)) (node (lf 1026919682631073954) (lf 423381800648753166) (lf 16376496348) (lf 1876058))) (node (node (lf 9597722763) (lf 1450033) (lf 1008925627771322520) (lf 9664413712)) (node (lf 99516339658901) (lf 35737953443865) (lf 958565) (lf 12214255651)) (node (lf 35736342749213) (lf 1035937878814244998) (lf 64329148424243) (lf 13087801408)) (node (lf 127005875298439) (lf 53331750412305) (lf 14167680478939081080896) (lf 933989))) (node (node (lf 918828891648401546) (lf 864788446912544936) (lf 15101305045) (lf 105563317338136)) (node (lf 1253401) (lf 33539064504349) (lf 1071984270166769830) (lf 1335408)) (node (lf 106113677893785) (lf 14564270217) (lf 8121147495) (lf 1597530)) (node (lf 15637749897) (lf 123709085524113) (lf 3244331) (lf 15637749897)))) (node (node (node (lf 1597587) (lf 8633913990596238000266) (lf 14832803989) (lf 3162467)) (node (lf 44531361882121) (lf 1482805) (lf 15034212558) (lf 13087506460)) (node (lf 102814874558603) (lf 811075) (lf 130307900334283) (lf 12214362166)) (node (lf 1466531) (lf 13758980237) (lf 136905574121688) (lf 136353267253326))) (node (node (lf 7305658333200028598407) (lf 26391433494542) (lf 66526426882073) (lf 85771570872336)) (node (lf 7674638256168252833928) (lf 12282380454) (lf 1013431976714698912) (lf 1597470)) (node (lf 121506572230797) (lf 47834058006599) (lf 16040943847) (lf 113262180548666)) (node (lf 30239724199943) (lf 8781650092566125297862) (lf 1007735) (lf 933978))) (node (node (lf 11476787339) (lf 62126769446959) (lf 4501428942933745877018) (lf 126453501706256)) (node (lf 954862087519248530) (lf 1531963) (lf 2007269) (lf 12886237248)) (node (lf 53328528793625) (lf 4899528713) (lf 4501537042520552914994) (lf 123158187999296)) (node (lf 3825541159) (lf 62127843418129) (lf 3293443) (lf 128658296356966))) (node (node (lf 43433863553039) (lf 864788446778294416) (lf 15101304989) (lf 10201251864)) (node (lf 119307280507017) (lf 11658630518499585720364) (lf 62129454243913) (lf 16644333688)) (node (lf 123708011454621) (lf 50033081294923) (lf 7986896983) (lf 15704342595)) (node (lf 58827026571307) (lf 50033618231379) (lf 3350935) (lf 58827026571307)))) (node (node (node (lf 4764803079) (lf 4094009357) (lf 4353854988144777773126) (lf 3309929)) (node (lf 88520417992845) (lf 16443154611) (lf 4722803383716721328160) (lf 123155772080156)) (node (lf 102264984453258) (lf 827465) (lf 1071986469458690250) (lf 12214550582)) (node (lf 1384611) (lf 14832738445) (lf 8255266907) (lf 1876054))) (node (node (lf 84122371432583) (lf 131403519221931) (lf 103972048106303450790821912) (lf 95667175669776)) (node (lf 10403094675) (lf 31339772813337) (lf 63229100089443) (lf 15033171998)) (node (lf 8117288054694580748428) (lf 98530627489893313900199942) (lf 16040911023) (lf 12483076154)) (node (lf 88859811120682653817520134) (lf 8781650092566125265038) (lf 1958111) (lf 128657893703776))) (node (node (lf 13624500363) (lf 62126769446929) (lf 53332555817045) (lf 136349106503696)) (node (lf 47830836387863) (lf 102816351084699) (lf 531481937547149350) (lf 1335382)) (node (lf 35736342732825) (lf 5973286921) (lf 13724904574675183108148) (lf 128655746220096)) (node (lf 3825541129) (lf 62128917192721) (lf 3178789) (lf 15704391786))) (node (node (lf 43432789794823) (lf 63225878454323) (lf 1826911) (lf 15369175064)) (node (lf 7969714099905612644488) (lf 35738222010417) (lf 136904835915945) (lf 113261375242286)) (node (lf 123708011454609) (lf 129206509478091) (lf 7986667575) (lf 933955)) (node (lf 90068884478223274941366282) (lf 63228026216531) (lf 3260741) (lf 90068884478223274941366282))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fae32882590e09 0x1bea266c4cd0a59 0x1912296c25904be 0x14b6296863f04ae) (w 0xef23f6c3670665 0x136a3f7c3c106c2 0x1cc11a47f18ade 0x1fd612a83068fe7)) (q (w 0x1f12270c1b909c1 0xc123fbc7bd09ea 0x15c04847f985da 0x1ff61f283bc8ff7) (w 0x12823ffc25f060d 0x200e0ae8801890e 0x1372402c5a30b79 0xc7428f48078362))) (q (q (w 0x7a428248098636 0xf941f483329017 0xec41b58036901b 0xec6106824c86d7) (w 0x203e07481c90575 0xc1a408c3c30a99 0x118c353481384ae 0x39c15c48158f6a)) (q (w 0xf7c0b384a0902f 0x167c2d0873a9033 0x15bc2b887a09037 0x1f742bd87a8903b) (w 0x15fc397481f903a 0x15cc38e48218ae2 0x8ba411c8210f52 0x234042804f04ea)))) (q (q (q (w 0x13e00881af00ae 0x209624084870d79 0x20943d5848d0d7d 0x209e0fd8234904b) (w 0x20a60ae81590ca1 0xc1c25085830a99 0x20b627a84de9057 0x20be12480590a45)) (q (w 0x62418c2270b51 0x127a419c76b0dbe 0x122435e4835890e 0x1dbc3718018906f) (w 0x1cec08a81170dc7 0x1d3c36b80189073 0x1b943b880188daf 0x1cd436a80188dcb))) (q (q (w 0xc842ed86028dab 0xf9c199483b8bd2 0x12d425c847308de 0x11cc1f184b6907b) (w 0x20f422484430666 0x11bc199483f892a 0xa14358484188e6 0x1ebc41f87889087)) (q (w 0x123c3cc48458ede 0x20fc3c348478916 0x212e2a085c09093 0x46e08e800f0235) (w 0x4763a885410df5 0x1d44426c3e30665 0x12443c3484f8eb6 0x62423c8470d72))))) (q (q (q (q (w 0x135c2d346e78dce 0xa14158485189aa 0x215606180ec90a7 0x1b4638c86d10031) (w 0x1ea238cc2610619 0x215e3a9871d058a 0x1c8438e84310e5d 0x216e0f6859090b3)) (q (w 0x6742f8862f0bc1 0x1e6c2b887c48be3 0x1e7c36f81ae90bb 0x217e2fc83208dbf) (w 0x218626a84d70b51 0x218e39c85710e95 0x219635d85710d95 0x176e0ce85db0bd1))) (q (q (w 0xb822f4c0550499 0xb82433c3090446 0x91a434c2e300b6 0x834291486b841a) (w 0x1d4c2bb876290db 0x21c624a85c090df 0x115a439c483093d 0x172c3b2487587fe)) (q (w 0x172436348778b86 0x17243e248798d7e 0x17143b2487b8b86 0x171c3e2487d8eae) (w 0xc2a43ec87d0b9a 0xeb437f487f82fa 0x220e18c834e9103 0x206c3a285a30f65)))) (q (q (q (w 0x1bfc24986ae9037 0x20de41b86ba910b 0x20dc248848d0f31 0x72c29f84ee906f) (w 0x22260e5824c910f 0x222e3ed83ff0f61 0x223635482ed0e91 0x223e18c831d09e1)) (q (w 0x224621283ad0f0d 0xb9216ac5f105a9 0x17a62df820b0bd2 0x17c636686fd0031) (w 0x2fc20b813501ad 0x1d9c36d80188d9b 0x224e25f87be8db7 0x1eaa44ac29d01ad))) (q (q (w 0x74a44bc69f021e 0x15d43d341d38326 0x17143f348998af6 0xb8244dc87b0f82) (w 0x135c2c8489d8516 0xa4415c489f89a6 0x148c26348a181ce 0xfd2451c01300ba)) (q (w 0xaba452c32b065a 0xd241df48a781c2 0x22ae14282da9153 0xb82456c43d0b11) (w 0x22c60f988af84f2 0x152a459c24f0469 0x18b42e848b584b2 0x67400285df116f)))))) (q (q (q (q (q (w 0x7f60fb81fd1173 0x8d245dc24f046d 0x174400248bd84aa 0xd8444145d18ba6) (w 0x220e11183088ba7 0x22fe3d283df0a95 0xefa456c2c91159 0xb2415748c18066)) (q (w 0xf042e983bc9187 0x231611182168ba7 0x231e3a581fb0e21 0x1312464c1b90471) (w 0x149a262c19909a2 0xc1a465c05700b2 0x9642a648cd858a 0xa14171873a919f))) (q (q (w 0x105423e48d184f2 0x23562ad85aa91a7 0x153246bc3df0a99 0x14a42a548d984ae) (w 0x237612c823491b7 0x8da46fc4110ad5 0x37415648e18372 0x239614282ac91c7)) (q (w 0x2352473c29f0b55 0x14a42d648e988ba 0x23b62b185aa91d7 0x196a477c24f0a95) (w 0x95c478c70d04aa 0x14b447848f38462 0x23d623f85c091e3 0x1d443a783e7109d)))) (q (q (q (w 0x23de2078332909f 0xb7247cc4470665 0x68c13948fb84f2 0x6e426e427384ea) (w 0x23f625f875e84eb 0x137a47fc2850aad 0x13d42a3490189e6 0x2416107824c9207)) (q (w 0x62426c3e71099 0x17e2333c6730cce 0x19ce1908005116e 0x9ee13d82831171) (w 0x8da0cfc19f0031 0x20ec0ce428384b2 0x12dc1b384b49077 0x241e0f68270916f))) (q (q (w 0x1282484c3630695 0x10cc24e490b87be 0x1902486c5b90b66 0x2c237cc6f900e6) (w 0x108a1cfc399073e 0x1272487c5b90b6e 0xa3415c491188ba 0x24562b685bc9227)) (q (w 0x19ca43ac5a310e9 0x16f248bc37706f6 0xf341d549198b96 0x5be0b7830a9237) (w 0x19ca48ec11308b1 0xcca48fc40107ee 0x23e2490c4490886 0x43c22c48f98882))))) (q (q (q (q (w 0x144a491c59f06f2 0xa7c170492586f2 0x17402a83bc924f 0x1d41e783aa9253) (w 0x24b62e1870c9257 0x1c32497c0e50849 0x118c24e49318b92 0x24d6136830e9267)) (q (w 0x1c1249bc1e503a5 0x30c15c49399262 0x24f620785aa9277 0xc8249fc1c50575) (w 0x14e42e046038c06 0x1fc627a87f09283 0x136a4a1c17d107d 0xcec1d4494589ea))) (q (q (w 0xef401783b6928f 0x252e1db834f1293 0xd3e2df834f0775 0x74a4a6c4290939) (w 0x253e15b82b90062 0xcca4a8c0df0849 0x44c22b49538a5e 0xe741cd84b292ab)) (q (w 0x185c31685f892af 0x14dc2e045f98642 0x256e27f859492b3 0x257627f81c709d5) (w 0xd2a2fec5fd0641 0x257e27484eb006a 0x13c24b0c34909e1 0xefa405c4e91016)))) (q (q (q (w 0x44c16e4963805a 0x21341bf894a92cb 0x140a4b3c3330a72 0x1804190496983d2) (w 0x15bc2e185848c03 0x1d41d5496b89ea 0x25be255830a92db 0xab24b8c0750759)) (q (w 0x168c48e497381ca 0x25d62078592923b 0x12e24bbc45d093d 0x115a4bcc4b7081e) (w 0xb0c183497b821e 0xae401882b692fb 0x131618e84c492ff 0xa5244ac0c11129))) (q (q (w 0x64c0e84295832e 0x7560c981d483a3 0x131a2b5c4d70ad5 0xc641a544c78332) (w 0xa4e0cb82928697 0x85a109c1950425 0x65410a4217832a 0xe0e18d8382842b)) (q (w 0xe121a6c3190699 0x135429a43858636 0x140e26985028a6b 0x23c2282c4d30a09) (w 0x135c46f48f185fa 0x23160ca88c491bf 0x7fa484c3191211 0x133c2af41ff831a))))))) (q (q (q (q (q (q (w 0x200e2e688028abf 0xdf21a1c3110685 0x634100437d8626 0x13ee26584fa8403) (w 0x6f22b0c4cf0ac1 0x62c0df41bd8316 0xd061888340837f 0x130219fc311067d)) (q (w 0x64426144c18322 0x130e074893e8323 0x20621b5c34706d5 0x125441e48198b92) (w 0x24fe2e4890a907b 0x7f2451c1991145 0x120c21241fd831a 0xc4e18989169303))) (q (q (w 0x128248bc5cd0939 0xc5448f4983890a 0x26162bf892e923f 0x16f24b8c49312e1) (w 0x171c41549878afe 0x220644288809057 0x12448c8471121 0x176400245d78bae)) (q (w 0x162ea80048bb3 0x6722eac5df0339 0x178c0ce45df8bc2 0x178e2f2819c8bc3) (w 0xc820cec5e70339 0x17fc19045e58bf6 0x179e31885ce8643 0x185a2e7c6330b9d)))) (q (q (q (w 0x18b42f545fb8c5a 0x17b631685ec8bd7 0x17922efc62f0bbd 0x18ac30345e58c5e) (w 0x1631580048bff 0x17f22f0c62b0bc1 0x189c2f145fd8c56 0xc8631383208bc7)) (q (w 0x183a303c6150c11 0x18542eb46098c2a 0x180630a86008baf 0x622ecc5f70bb1) (w 0x68400c41938326 0x6660cc80188343 0x620cac1950031 0x1ab400c4197832e))) (q (q (w 0x183e37480188bef 0x6230ac6f30031 0x1a3400c46178dde 0x18ae37b80188c4f) (w 0x62316c6eb0031 0x2c0d740198c7a 0x4600881ae8017 0x6ba00ac015035d)) (q (w 0xc5c26041af8db2 0x64618b81908983 0x64218bc4c90981 0x1dcc37341918992) (w 0x131e26884c68983 0x6ba0ccc31d0331 0xe6c29a41af8ee6 0x17de35b85f68c5f))))) (q (q (q (q (w 0x1852307c7750c1d 0x1df430b46158f02 0x189e34b86268c2f 0x18b2315c7850c55) (w 0x192400c462d8ef2 0x18c6242891a8033 0x228a319c48d1239 0x12444c2463d80b6)) (q (w 0x1a5e24488748d1b 0x65a356c379128d 0x16f236cc0110016 0xde422a46e78b3e) (w 0x1bae02d82148dd3 0xe12377c92d0e21 0x1bce1df83b700b2 0x25b237bc53d0b81))) (q (q (w 0x1dd631f877387a2 0x12da43ac1cf0575 0x228e23a83ed02ea 0x4400a800b0be1) (w 0x247625585929237 0x154a496c1e5056d 0x10141894947897e 0x1abc1ff897a92db)) (q (w 0x25d620a897492f7 0x155a4c2c11108ad 0x37c211498984f2 0x166c2de498b886e) (w 0x263e2cd8914931b 0x154a4c8c02d0325 0x180430f49938ab6 0x265e2cc85bc932b)))) (q (q (q (w 0xea24ccc59d0b79 0x15dc2de43a986f2 0x25024cec59b1337 0x158c2c9499f892a) (w 0x1c0c4ce87009343 0x156c2c949a38e1e 0x246e383891a934b 0xcca4d3c45d0b59)) (q (w 0x19ca4d4c47908f6 0x11b24d5c3fd080a 0x2ba236c5fd0c26 0x176c3104397872e) (w 0x13c41b284ea8bfb 0x26b61e684a08c27 0x8444d7c11705c9 0x26ce10482e49363))) (q (q (w 0x41408380bd01ad 0x26de1bc83aa936b 0x7fa4dcc24f0611 0x127a0ffc5e10bde) (w 0x265427d49bb879a 0x26f621484a0932b 0x26fe20180e3084d 0xcca4e0c4fd09d1)) (q (w 0x1fb24e1c44d088a 0x16523f6c40f0732 0x14c42d649c589fa 0x27262b28590938f) (w 0x16aa4e5c4090c05 0x31c14949cd8aca 0xb844e8c2e5139f 0x275629b84c493a7)))))) (q (q (q (q (q (w 0x164a4ebc3690b29 0xa2c17149d98ace 0x277629985ac93b7 0x25b24efc33b0e01) (w 0x14a42d443fd87fa 0x21d6074887492db 0x6421ccc3990665 0x1dd435741918bf2)) (q (w 0x1dd62ad85908bf3 0x252a4f0c3ff083d 0xcca4a5c3b706c6 0x89c10949e386fe) (w 0x22404285f08427 0x279e2b1833293cb 0x16b24f4c8ed0665 0x202a4f5c3330a5e))) (q (q (w 0x179430249ed86d2 0x27be195847c8c0b 0x27c612d825d0bb5 0xc24279824f0a8d) (w 0x5cc18549f38b22 0x27de1c988f693eb 0x1ff24fcc4f309dd 0xdfc1db47fd86fe)) (q (w 0x27f60a4830a93f7 0x13ba4ffc4fd0b1d 0x155a500c1cf0692 0xd144e04a038ab6) (w 0x7940e849c18a7a 0x281e10d85da940b 0x2002504c32d0a69 0xffc2114a0b8786)))) (q (q (q (w 0x283e40f85bc941b 0x28462bb80df1419 0x1aba509c84113d5 0x15942c94a159422) (w 0x1bec0bf85f8942f 0x21022fcc9a30b96 0x286625c84b7088e 0x1c2250dc52f0b4d)) (q (w 0x28543874a1d93be 0x10a422587010cd2 0x1c0c4d189390dde 0x1c244ef89708cd3) (w 0x18fc357853707a2 0x1bec1bc817f0e16 0x19a425c85cb0bf2 0x1bfc4d189390b82))) (q (q (w 0x16b24efc70d0e06 0x170c38888f90736 0x1c1c37e87ed0e1a 0x14dc50e47ed9346) (w 0xde431f89710e16 0x12d42fc817f0d5e 0x1c342e586fb0786 0x277c38186ff0fda)) (q (w 0x28564d189390b82 0x1bf450a89d71081 0x24e44ef87ed0e0e 0x1fb64d186ef1346) (w 0x268a48dca171235 0x16cc4bd49319262 0x1c040bb868f1346 0x19a441e87030e1e))))) (q (q (q (q (w 0x1bf4383845d0fda 0x19a425989310e0a 0x1c3249cc9310e0a 0x268c49c86fb0b96) (w 0x170c4d087109273 0x268c49c870d109a 0x1fb437e87070cd2 0x23e237ec9310e0a)) (q (w 0xcec440470787c6 0x13fc48d47118dfe 0x1c2c38889c70e12 0x18fc1bc83d100ea) (w 0x1bec334817f0bf2 0x1c0424a86ff0b96 0x172438287030d5e 0x1bec18586fd1346))) (q (q (w 0x19a42ca89a30b96 0x19a611585a88bf3 0x17e4384c4a70615 0x172c2e486fb0e0a) (w 0x1bbc38686fd1346 0xf342a645f99346 0xdb40f685048ddf 0x1bf6279854c8df7)) (q (w 0x1c462ea85ed0401 0x1fb634889330e3d 0xb92440c463122d 0x7cc11a491b8416) (w 0x24e61e6882a9263 0x12824bdc463093d 0x120c25049a3887a 0x20411a44838866)))) (q (q (q (w 0x277e12b830493af 0x285623a84710665 0x94c0ce4a1d8966 0x44368425184a2) (w 0x16b2129c725002a 0xb442ed46d188de 0x28860ad893e943f 0x281601682411409)) (q (w 0x1c9a129c00b04a5 0x8341724a2392b2 0x92c462824c944b 0x28a64998690944f) (w 0xe541c14a2b8e42 0x94a516c5270a42 0x17242de42538e4a 0x28be08a81408e4b))) (q (q (w 0x51a518c5cd0b79 0x16b2519c143017e 0x70c1234a358456 0xb9406382e0946f) (w 0x28362bb8a0c9473 0x1a2a51dc37908b1 0x7ec287416382c6 0x28f60d882368a1f)) (q (w 0x153251fc29f0525 0x264c2d34a4184be 0x291616182ac9487 0x2912523c0c5032d) (w 0x72c15d45bb8b76 0x6540c9824c948b 0x292e42987b69493 0x13a427881e903a1)))))))) (q (q (q (q (q (q (q (w 0x293612b87b483a3 0x1f0a527c1fb0f7d 0x293c39e4a51850a 0x22a629e88a8949f) (w 0x147a46dc3d111b5 0x13ba109c5270426 0xf7c3264a5386da 0x295e42b830694ab)) (q (w 0x6d60dd81b51171 0x16a445cc39d08f9 0x9643214a598b56 0x2976279854694b7) (w 0x227c3ea4a5f8b2a 0xc44302833e94c3 0x298e12b897c867f 0x137a532c29f0b51))) (q (q (w 0xbc27844df8372 0x95c11a4a67805a 0x1fe63fc869a94d3 0x1ef2535c1b10465) (w 0xd145294a6d8372 0x9541824a538a7a 0x1c1e3838a1894df 0x1552538c3451081)) (q (w 0xf445204a73897e 0xf444b84a418b96 0x1cdc32186b314eb 0x1dc040863894ef) (w 0x1ae4039864a94f3 0x22142fc4a7b94f2 0x29f619d83ac910b 0x1c8253fc3d10a99)))) (q (q (q (w 0x17244d64a6d94da 0x3942bf84229503 0x2a160a381189507 0x1d5c35a815b0c89) (w 0x1c7c2bf8798950f 0x1d4404086b49513 0x241629d89049517 0x2a3632e82690ec5)) (q (w 0x1f44008800b0c29 0x2a4629489a6951f 0x2a4e13282610015 0x2a5613282610db1) (w 0x1b5254bc6c10029 0x2a663a080110016 0x2a6e008800b0dc5 0x2a762fb86c10021))) (q (q (w 0x2a5c54e86c10015 0x18c61bc8630952f 0x92412380551321 0x2a6600a8a989323) (w 0x26461728a391321 0x15aa54ec3ff0aad 0x16b454fc5a9082a 0x4400a86d69543)) (q (w 0x1d5236bc75b0016 0xd2401b4aa386f2 0x1d541ff8752806f 0x2a9e309834a954b) (w 0x2aa63ae833b0ea5 0x2a7e2988a9f138d 0x14d2555c33509e1 0x2ab62d585a9073a))))) (q (q (q (q (w 0x289a557c2270a69 0x1482558c24d040a 0x2ad61028ab38a62 0xf7c3c94ab78a76) (w 0x10f433c4ab9879e 0x14fc2e04abb8f72 0x1cf42318692957b 0x2b0611f85c0957f)) (q (w 0x1a62561c53b1459 0x14dc27746999266 0x2b1e10382e4958b 0x247a564c03b0135) (w 0x2b0a1bbc37b06ee 0x14ec1d84ac3841a 0x2b2e10685268763 0xfb61f683ef0665))) (q (q (w 0xfc61cd836907e1 0x2b3601580310495 0xaec15b8a470b7e 0xe6620a8398959f) (w 0x16442c9836d12d1 0xd7c00e803c92d3 0x249c02d82e2803b 0x8ac123403d853e)) (q (w 0x240a568c5bf044e 0x16cc2504ad384ae 0x166c35e45b98b72 0x17341834ad58d92) (w 0x16a41cc85ac95af 0x26162d189848733 0x156256cc5650b51 0x29ec11a4adb87fe)))) (q (q (q (w 0x2b7e2ba84da95bb 0x47a20fc837083d 0x16fc1dd4ae180ba 0x165436543b98772) (w 0x140a1ddc4290862 0x10dc3354ae38a7a 0x10dc33d4ae58e5e 0x10cc3e24ae78862)) (q (w 0x19da573cae70d12 0x140a574c79b087a 0x14ec2e04aeb86d2 0x2b9c57487a895db) (w 0x2ba614f82b695cf 0x1f0a444c53f1111 0xc22577c6870866 0x15c1234af184c2))) (q (q (w 0xadc062829495e7 0x83c4174af58576 0x2bce579824a905f 0x14457bc3a100dd) (w 0x5060a081470b5a 0x2be62e5825f0a95 0x2bee214859515cd 0xb8c172820b148d)) (q (w 0x179400181be95fb 0x13ec30d861d0bd6 0x1afa001c4cb03b6 0x5ae414863902d6) (w 0x152a30dc20d124d 0x544499461d91d6 0x159e2b383329053 0xb6a475c8230b79)))))) (q (q (q (q (q (w 0x33c0834aff821a 0xc742634b019386 0x18be115862e898f 0x21b2045c08b13c9) (w 0x5ac543486d8a76 0x24d60bc893482d7 0x724f2c31b13ed 0x14e44fd401d83b2)) (q (w 0x1b6600a86d883b3 0x28324fbc4911505 0x14fc51b49fb8912 0x18f6268863c946f) (w 0x1ab2491c48b1245 0x12444df46ad8916 0x121e2438a30937f 0x2a7a4ddc5c91375))) (q (q (w 0x16842874a838352 0x2a1e2e18ad28a1f 0x25a2417c53b105d 0x6b45804969913e) (w 0x259e24a8966953f 0x262a3b9c4930ee5 0x122422d498b8922 0x12362468a1095a7)) (q (w 0x25420dac18b0369 0x17c1c144918922 0x1b6202fc51f0a42 0x15dc4df46d9835e) (w 0x26ee24289ba92a3 0x298a4dfc4851501 0x12143924a118b96 0x1c9624586e6890b)))) (q (q (q (w 0x27824c5c5711315 0x172c40944898912 0xe1602e838493c3 0x1802531c7411531) (w 0x8c0de4a8187f6 0xcbc26a805e8047 0x74a54cc4d1037b 0xaea580c2950012)) (q (w 0x72c4b44b038056 0x260a583c2bb160b 0x184c2824983879a 0x5fc31c44eb89d6) (w 0xf341e885058d7e 0x17f62fe84fa9613 0x2c2e32883d10f15 0x16aa569c3ff15a5))) (q (q (w 0x23c4604b0d88ee 0x150443848c18a82 0x2c4614682b6961f 0x2c4e3ed84f50fd1) (w 0x2a4c00880151491 0x29261308265035e 0x2c00880150c55 0x2a9c2784a938faa)) (q (w 0x1c1c085d2954f 0x1eac4fd879a8ba7 0x129c2e04b158f86 0x2c660618118962f) (w 0xb8a58dc05505c9 0x1bac1714b1d8186 0x2c7e0d4889d0dd7 0x2406181d30569))))) (q (q (q (q (w 0x2c8e11382e09643 0x462592c17f0615 0x540cc4b278012 0x1346268800b0022) (w 0x1b62594c1f305c1 0x540c94b2b8516 0x2cbe0d78011165b 0x2cc632e83d10f29)) (q (w 0xc22599c4bf0ab1 0x2cde44e8b358476 0xc2259cc5e30be5 0x17408c4b3b84ca) (w 0xeda59eca3905ca 0x2a5a4a5c94b0632 0x21c1264b3f84da 0x2d0e1338b2a9683))) (q (q (w 0x149629189d50a49 0x2756135826d1655 0x7145a2cb2b0571 0x2b9c24e4b478062) (w 0x2d2e43684c69693 0x2d36281836d0b25 0x27ea5a7c4f314fd 0x11dc08c4b51886e)) (q (w 0x2a84504856a96a7 0x149c29a4b55955a 0x2c0e0168b0296af 0xda61b483670b29) (w 0x3aa5acc3470771 0x7241264b5b8896 0x2d7e06182e696bb 0x151a5b0c2910572)))) (q (q (q (w 0x14ec2934b638a52 0x2d541158aa096cb 0x2da63ba855496cf 0x2caa5b5c1cb056d) (w 0x2db615c82bb038e 0x1ae251bc265146d 0x10c424e4b6f8676 0x2dce4a6859496e3)) (q (w 0x229a51bc20d146d 0x14f443848a78592 0x4400a866690e3 0x199e33f800b0cfe) (w 0x77c1af842b1075 0x200c24f838f043e 0x26404d8305060e 0x2c31641df8b9a))) (q (q (w 0x87e3e480150022 0x6521afc2031471 0x1b6a1c7c0150016 0x1e3400a80110016) (w 0x1e3c0dc871a8cff 0x2dde086869c96eb 0x8da539c28514e5 0x7ec2884b7980e6)) (q (w 0x167445545118b42 0x2dde0898b769157 0x19da5bdc3790c65 0xab25bec0e501ba) (w 0x1ca25bfc2850af2 0x16f25c0c71303f6 0x118c3714b838b8a 0x1b925c2c6270dca))))))) (q (q (q (q (q (q (w 0x2e1e00880150016 0x2e2608881130d15 0x2df433580df0e39 0x54c0ab86509717) (w 0x2e3e0088018971b 0x2a3a3ddc7bb170d 0x1cc4704a8f802a 0x190c3a186b3170f)) (q (w 0xa2420280ba9723 0x1f72202c0c901b6 0x16f25c9c72f0372 0x7ec3f94b95904a) (w 0x2e6632e86c9172f 0x47a5cdc493075d 0xaba5cec013002e 0x8245594b9f81ca))) (q (q (w 0x20419d8b9a9567 0xb0c0aa83029743 0x2e965a382ba9747 0xc401e8b1d0325) (w 0xf614f82b70572 0x1e6c5d3c5770f85 0x2eae04082369753 0x16f45d6c5651135)) (q (w 0x2ea43d585a3104a 0x2ea63b8803d0e7a 0x1f0a5d7c5790f85 0x2ebc5ca4bb18b36) (w 0x1eaa5d4cba90e42 0x2eb45d44baf9762 0xffc47f4ba9975e 0x15e42bf87a691ff)))) (q (q (q (w 0x2ec657f86ba975b 0x135e26b84d30b1d 0x14b6479852d0ec1 0x23ce2e585c70fcd) (w 0x1a6c23a876b1241 0x7ac1374bb38f3e 0xc325dac0b3015e 0xc325dbc17f04d2)) (q (w 0x2c3434d4bb984d6 0x72c5684b0d85da 0x8b411580b295a3 0x2ef603986ba9777) (w 0x6425dfc20d1321 0x27c4314419187a6 0x161c21c829b0abe 0x1b7a14dc3030b16))) (q (q (w 0xaea2afc26304ce 0x840df458781d2 0x287a010c233046a 0xc1440982eb05d2) (w 0x70436f49f184ae 0x2f0608a8832943f 0x862ea85eb0041 0x2f0e3d4856d0f4d)) (q (w 0x1372454c0891151 0x17ac27a89450046 0x44c3cc40238baa 0x299e5338aa6928b) (w 0x23321a1c60b0685 0x112c2c94bc5849e 0x4fc5d98100978f 0xfb25e4c12102e2))))) (q (q (q (q (w 0x12e425a847188e2 0x1a6c451c8a31242 0x11c434d4bcb8c9a 0x112c25a84b90c9a) (w 0x19dc0a48159029e 0x1dac3cf8ba30606 0x53c5e5879a88e3 0x1e7c0a4815d02b2)) (q (w 0x2e8e0aa86770ed6 0x19da5e5c1770615 0x5440ab869b02de 0xf44424879a979b) (w 0x152c3b5879f07be 0x2f3e2d187989093 0x172c3d24bd18b7a 0x2f5642684b297a7))) (q (q (w 0x2be2205c40b0ac1 0x2eb42de456187be 0x2f4c3d3859d15f3 0x211c0b8883e97af) (w 0x2f663b5879f104a 0x1ce438e875317ae 0xa142ce8bb097af 0x1d4c176871d0f4e)) (q (w 0x1a6c1768afe9763 0x167435d875317ae 0x1ce438e87a7050a 0x2ec65d8869a95ff) (w 0x2e2c1618b7f0f4d 0x1c7439c8aff0cee 0x12ea57fc6bb0ea6 0x2f5e225856307da)))) (q (q (q (w 0x12d425b844307d9 0x2d264128b4897b7 0x170c411883717a1 0x2f4639c87a90f4a) (w 0x1e1a52aca55093d 0x273436f4bdd879a 0x2f44184826504c2 0x9a452a4bdf95fe)) (q (w 0x1e942e4883708ba 0xc2435d879b179a 0x285a52acbdf15fe 0x1e7c3b58841088e) (w 0x2f3457886de979b 0x2f4457f8a551676 0xde42884a5597be 0x2bfe12b87a48a23))) (q (q (w 0x7e40db81b304f5 0x17345ca4bcd83ea 0x57435d4bd18f36 0x1554205855897bf) (w 0x17ec31483170817 0x175a2fdc5d50bb6 0x13ea5f0c07d00f2 0x8842a5854706b6)) (q (w 0x17245ca421d843a 0x1c745d6879b0f4a 0x1aea5cac739179e 0x20dc2de4be39716) (w 0x2f9e2e187a497cb 0x2fa641187a917ca 0x11c2423c8470b79 0x16f2238c5bd08fe)))))) (q (q (q (q (q (w 0x16ec2de4bd997b2 0x1a6c5ec86771716 0xa1435d847105da 0x2ec2238cbd30e3a) (w 0x1e7c423883f02e2 0x16ee38e8bad0ed6 0x25142dd83011155 0x2eb423882c30cee)) (q (w 0x1c7439c86bb0f4e 0xc063a98be9172a 0x1aec4a288ab0e39 0xbc441385fa88e3) (w 0x193434d807304b2 0x1b743ce817f02ee 0xa6416381b90616 0x19dc5c588e50562))) (q (q (w 0x160435d847110fe 0x11c638e82850f4a 0x13b656284c709d9 0xc043d38bad08e1) (w 0x1c0438e873917d2 0x2372180cb9514aa 0x2f3c180447180e6 0x184421f43018e72)) (q (w 0x8ac291443f8bca 0x277c3d245bb8446 0x18462e683048bcb 0x291a423c8990b79) (w 0x291415b8af3159a 0x211c3d048dd8396 0x28c24a2c8dd11cb 0x2bcc5674a559132)))) (q (q (q (w 0x287e50f8af4959b 0xa6e2e6829b060d 0x97412d82e90045 0xa6c1838303097e) (w 0x1e743d0881f09ea 0x173418082a50dba 0x28c2011c7390f52 0x96e40f8739179e)) (q (w 0x2f0c3d3859d17a1 0x2094507425d8e72 0x1ce42d0879b0b9a 0x97612e87528537) (w 0x1e9c44c859d1461 0x11f2181c7a10e72 0x16ac29789751352 0x27242b284fd0b52))) (q (q (w 0x1e7c18181cb15ea 0xc043cd88250ed6 0x27242b28b4c8607 0x12741e989ca959f) (w 0x9fc21485db0942 0x8642aa85530b2a 0x156c27984f709f2 0x7044b484dd0dbe)) (q (w 0x1e743b48af50362 0x22643d383010dba 0x2b3a27bc7390f42 0x1e9c25f84f7034a) (w 0x16843cd88250f42 0x159455644f78e72 0x2bd44e5c1a909f3 0xc0c3d184f70396))))) (q (q (q (q (w 0xc0438087a504ba 0x9763a9879b0b9a 0x1fe2181c8130f49 0x13de3b5879f1352) (w 0x1e6a3fcc529150d 0x96e3a9882504b6 0x10e42a984090939 0x186430183170aba)) (q (w 0x20ac4f883d307b2 0x13643d3856d0b3a 0x141c3d2825704b6 0x1ce436e879d0ed2) (w 0x1d4c3cd85cd104a 0x1e8a12dc7a904ba 0x24543d343178536 0x186648885ac8abb))) (q (q (w 0xc1a48ac1fb0041 0xbac12b891505a2 0x173426c89df05d2 0xc0415287a90f4a) (w 0xc5c3ce86dd0e72 0x1e6c3a9825b0f46 0x22644cc425b84ba 0x24563d087a7062f)) (q (w 0x1e6c2e688250e72 0x2d361b184ee93e3 0x1b7c27e81c712b6 0x16a42d6856509ee) (w 0x113a5d8c7390602 0x158c4e181c7169a 0x27242c885950dbe 0x23b25a6c76b0f3e)))) (q (q (q (w 0x2d3427e83331352 0xbb434d8bb10a5e 0x1ce43b5879f060a 0x2d363cd85cd0602) (w 0x117427b84fd16e5 0x27c45a685310b5a 0x1e6c2e688250e72 0x1d4c12d87a504ae)) (q (w 0x18a420544f784ba 0x1340da85db0512 0x144c413823303ae 0x1e9c44c84bf060e) (w 0x168436e879d0ed2 0xc1417582e903f6 0x1e9412b85810f42 0x13e436f404d8f46))) (q (q (w 0xc0402684c712ba 0xa2639c879b0b9a 0xc0427cca6b15e9 0xa240d487a504ae) (w 0x96c27b87a303f6 0x96e3a9873904ba 0x97627e844d0b29 0x1d4c3cd8bdf04b5)) (q (w 0x1ce429b891484b7 0x14fc50742898b9a 0x16842e6870109ef 0x144e2e685e50e72) (w 0x8c1e682ff1055 0x14fc2a087a50f0e 0x8e28987a90e02 0x1e943c382571271))))))))) (q (q (q (q (q (q (q (q (w 0x1ea4011829b0a7a 0x20943cd82890f46 0xa6e22e89ba8047 0x1e8439c85a114a9) (w 0x1e6c14487a30a7e 0xbfe3a9825b104a 0x13e2289c04d0e71 0xa6c12b85ab0aca)) (q (w 0x144c29e87a50f0e 0x8c17f870103f6 0xc0439c82890f46 0x1d4c3cd85cd104a) (w 0x1d4c3cd8bdf04b6 0x228c29783f28047 0x16b441f84b7116e 0x1a6c33b847702e2))) (q (q (w 0xc1418382ed05a6 0x2bfc2e3876b0f3e 0xa2644c87a084b7 0x1c0214dc8050e71) (w 0x263c3d342ff95fe 0x1e642d1855c896f 0x1d4c39c87a90b8e 0x144e2b28af489f3)) (q (w 0x1dac182824f1289 0x1e642d187530602 0x70457a455d8e72 0x209650f83008bcb) (w 0x209456882890535 0x1a6c2b284770b5a 0x1ce42ae82ed161a 0x17043cc87530602)))) (q (q (q (w 0x1d4c5e984f90046 0x2c340d885128513 0x1e9412b8305046e 0x1e1c04087530602) (w 0x1ce401186bb092a 0x8dc0d88af48537 0x1d4c5e9829a8abb 0x1704144870109f2)) (q (w 0x168c27b428991ea 0xa6e3d485c70f32 0x96e3d485bf04b5 0x1ea42e3853d141d) (w 0x16b4294851089ef 0x277c176869b08ee 0x96c3d184f70f0e 0x171c3d2829b0e02))) (q (q (w 0xa2401187530f52 0x96e39c87990b46 0x1e943d085cb108d 0x1e642d1829b8a7e) (w 0x168c29b88e489ef 0x172c02644f98b96 0x275c35d404d8f4a 0x7ec026853d0f0e)) (q (w 0x1c043d284f90f46 0x1d4c39c825b09ee 0xbfa026c7990512 0x1e642d1804d0536) (w 0x13614487530e72 0x13212dc17b17b5 0x2e8c35d404d906e 0xa6e41387a28513))))) (q (q (q (q (w 0xbfe2af80cf028d 0xae45e480c71065 0xfc07b80fb0106 0x1ac17f80b70166) (w 0x1dac3cf84bb1242 0x2bc07d814681ef 0x1dac3cf89ea81f7 0x110c38080810536)) (q (w 0xc0425d80f70892 0x1ce43c381490046 0x564326814f0d36 0x13435d81550cee) (w 0x2940a3429b8ea6 0x12a41f680d1020e 0xa6a17fc76b0f3e 0xbfc07b870104ae))) (q (q (w 0x55434d864d0cee 0x125435d814f02b2 0x8c3a983010b82 0x3de3d2804d0292) (w 0x1a6c14dc14f0d75 0x8c3a980f708ee 0x16fc1444023809a 0x8e02687530046)) (q (w 0x15dc3f4404d8616 0x2bdc0a240f78ae2 0xbfe12a88cc8513 0x13de00681c91599) (w 0x13ba27cc0d913f5 0x89c1724511866a 0xc4418a84268abf 0xc56039864e8623)))) (q (q (q (w 0x10bc21583d50c05 0x127420e8456904b 0x211e59c82f89057 0x243a302c6050681) (w 0x1fca45bc49d08a6 0x21d430a48e584aa 0x23d62bd85770fb6 0x24562bf85770e59)) (q (w 0x40a270c33b09c1 0x8345a049398086 0x27c62bf8972928b 0x164a50fc5010b29) (w 0x932501c4291406 0x266c3e14a55811e 0x6940d4827095a3 0xc2257fc29315ef))) (q (q (w 0x2dc43f34b0d95ee 0x192c1e6865a9673 0x88c1724ab99572 0x266c3644b418612) (w 0x2dc621887e6969b 0x23925b9c5771539 0x13fc27748e583e6 0x261e4c386409763)) (q (w 0x2f2607282c50559 0x113a5e8c13105c5 0x164c2c8840f06da 0x2f6e0d8851097b3) (w 0x2fa65c580e10cc5 0x2fae13381c10495 0xe3e0d78011071d 0x45409889cd0525)))))) (q (q (q (q (q (w 0x193c18a88bc97db 0x261a5f7c5f90d7a 0x1f82472c5f911ca 0x23c45bc49878412) (w 0x1f6c396865d0372 0x167c4c386d912b6 0x23962fc88e50b36 0x23924e7ca17139d)) (q (w 0x14bc03748e5942e 0x3c0668215028a 0x2fc62d68293044e 0x1b121ddc5010775) (w 0xeec36c82090dce 0x2fc447286b71352 0x218417281f317de 0xeee2148a1702da))) (q (q (w 0x1b9e3d989970f6d 0x3140814bef8412 0x164c2b18293112a 0x261a5f9ca170086) (w 0x16f44c3c59b0b3e 0x1b645f7cbef17eb 0x155a5fbc86105ca 0x1d8c5fcc3ff0b36)) (q (w 0xeec3aa85930ab6 0xeee214827917da 0x61c5f989cf17ed 0x24542148a170776) (w 0x1af424486c88777 0xee419a87ed125e 0x4c04289c307ca 0x4644308187167a)))) (q (q (q (w 0xb7c0638bed139e 0x102423644898292 0xf6c1ea89f7093a 0x29bc4b9829903be) (w 0x1db4327831504aa 0x1fb638f87ad0dc2 0x2396172886111c9 0x2fc44d480170525)) (q (w 0xc640e88502925f 0x26a42c8831d001a 0x24bc0d289cd0aca 0xb943f688e5089a) (w 0x16fc090816d10c2 0x1fb613c85f90292 0x1b62472c2270c31 0x18624e7ca1717e6))) (q (q (w 0x270c30cc2150a5e 0x2fce1498017001e 0x22e64e688b915b1 0x273a5fbc9df0f69) (w 0x2fca5fdc86111ca 0x2fec22288e51172 0x22e60a4886105ca 0x1f924e7c4d7139d)) (q (w 0x22e40c34bf384ae 0x1fb61dd84890fda 0xb9450b891117e1 0x26a44e6892e9173) (w 0x5b417288b9089a 0x22e635b86c10292 0x24be35e89330d15 0x52424487ed1172))))) (q (q (q (q (w 0x27ec3b144898776 0x1c543aa80e50fdb 0x7cc45e48b98d6a 0x2fb417286410df2) (w 0x1ac451485f902da 0x22e4244857f1512 0x2dca1ddc1490776 0x156c3e184898b36)) (q (w 0x2c5245cc2790b26 0x39445c88bd8852 0xeec35f87ab0e42 0x40c00688548777) (w 0x165428081ef0666 0xc643fd83b89173 0x11344e183f5001a 0xe3c297851b1172))) (q (q (w 0x4b41138563042a 0x21844e685ad0b56 0x2f4417182e110d2 0x2fbc1c7412d82da) (w 0x46406180bf1272 0x285c17182e110d2 0x4625f6c42909ae 0x1f825f7c0150022)) (q (w 0x16f45f8c59b0b3e 0x147c18d89e297f7 0x24e45fa87ba93c7 0x21a408c80c3017e) (w 0x1eac50b82e305c2 0x2fb648a8bec97fb 0x24e41c788e517f9 0x30c43082e1142e)))) (q (q (q (w 0xb8c4348119017e 0x1866472861897fb 0x1f0c472c0e513f5 0x270c30c87ab0e42) (w 0x5c43082e117fa 0x186617188690232 0x186630c892f0d7d 0x1eac497c98d0f85)) (q (w 0x2fde5fb85f897fb 0x4b40c38bed0c31 0x2a2230cc1490776 0x2fb430c857f1456) (w 0x5241dd812d030e 0x95446b87b4825b 0x13cc2fc87550c9e 0x2d8c11743bb8b2a))) (q (q (w 0x4be5fa82e5025e 0x14b40978bf90fc9 0x156c13c85f904e6 0xeec2ca84f30b26) (w 0x2fc44d88614825f 0x235e2de86198b36 0xeec0978b2b0986 0x4be0b688a1113e)) (q (w 0xeee35e8bf90d91 0x2b42515c429025d 0x1eac5b1c7c30b36 0x28ae0968a2b17eb) (w 0x256c17282071655 0x15dc47a87db022e 0x227c2148a2b0af6 0x1ed2515c12d1142))))))) (q (q (q (q (q (q (w 0x2ffe3278bf9927e 0x2fc41728131138d 0x235a4c3c5bd130e 0xaec5ff8987168e) (w 0x227c0a4812f01ea 0xe3a097c16d1142 0xb94263820712ba 0x23d43ed81171362)) (q (w 0x227c2df857b0aee 0x2fd24c3c28b1142 0x4b44c38a2b025e 0x164c2ad83ba825f) (w 0x89c0f481ae8777 0x27342d681950b2a 0x2f44170886901ea 0x4bc15c82b712fe))) (q (q (w 0x148a097c12d1142 0x16fc1048531167a 0x28ac4cb87b29457 0x8442978522932f) (w 0x166419987b306fe 0x140437185bd0026 0x1edc4cb8b2b0986 0x158c450889f0b7e)) (q (w 0x2fea4cbc5950b26 0x4c4a94bf59456 0x2fc430a895393c6 0x140426285bd0b36) (w 0x2fd459584c312b6 0x228444f85bf132e 0x10a42c985630b2a 0x1b9e5fd86e697eb)))) (q (q (q (w 0x2d1c26289530dc5 0x16643d98a2b16da 0x1edc44f85bf0b7a 0x3d422684450576) (w 0x1aa24a9c8a1132e 0x2fc424e8463153a 0x18525ffca2b17f7 0x14bc1998013141a)) (q (w 0x2fec26280d913c6 0x130c4ad89390a02 0x9e4450889f0b7e 0x158c44a855b0b2a) (w 0x2ffc59549398b26 0x227c2c9855b1272 0x14cc23e493984f2 0x2ffc2ad85a90b56))) (q (q (w 0x4c5c2849c941b 0x2fec4f1852f1386 0x2d1c26289690ab6 0x228444f85bf16da) (w 0x24e4222844d04f2 0x3d42228a0d0576 0x2d8c13c81491272 0x4bc0c38bf512a6)) (q (w 0x43c4154187825a 0x1f0c35487b708c6 0x5240c385b70aee 0x25341dd4187825e) (w 0x1a2c36484630aee 0x9e40c386bf0d7a 0xb8a0c3c12f0292 0x4bc0c388690232))))) (q (q (q (q (w 0x1d82096c12d1142 0x61e2e6812f8b92 0x1d5c49cc5cb0f81 0x4b60968187830e) (w 0x22fa4a9c93105c9 0x9744d485ad0a52 0x166c2de88990f42 0x5b432682550f4e)) (q (w 0x17343b5879f0bf2 0x28362cd87a6917f 0x2be638e8af90f32 0x101c21f4b638b9a) (w 0x127c1ec8457093a 0x164c2b18333070e 0x1da42c0814901de 0x118c3b5879f0f3a))) (q (q (w 0x166c35d869b021e 0x253412e87990f4e 0x263444c87a108c6 0x1e642e6869b0f4e) (w 0x1e6445f87a50292 0x4b6096879b0ea6 0x1e9a203cbad0e39 0x2f243aa443f931a)) (q (w 0x208435e87b90e3e 0x253610d8234917f 0xb045c2c2bd108e 0x9540398a6f12e6) (w 0x2f243e986f50cbe 0x216449f872a92e7 0x5244b9864117f7 0x9e443e85f905ae)))) (q (q (q (w 0x18125ffc1211042 0x6e41fb83d507b6 0x108c21284a1036e 0x1c5421880e50562) (w 0x1d643a687650c8a 0x17e41d2814917fe 0x1816410827910fa 0x1ac436582ff0c71)) (q (w 0x5240b686050d6a 0x4b443e8279117e 0x2f243f446058bf2 0x208413c85bd0b36) (w 0xb3417a819c8e9b 0x204c3acc30505a2 0x21645144bc984ae 0x1d3643e874d10b3))) (q (q (w 0x1a545ffc4311265 0x21f43a68c018eca 0x300e5ff868a8e9b 0x22fc302874d0d96) (w 0x9e4096887d0292 0x1d362cc87b28c0b 0x1ee4327843117f1 0x2fe64c687e8917f)) (q (w 0x186454184c30015 0x3dc45f85bd17e2 0x30160a4816d10c2 0xf641fc86011791) (w 0x364400890f07a6 0xe0429384c516da 0x1ed426186e30422 0x16643d98a831656)))))) (q (q (q (q (q (w 0x3dc14885bf0b7a 0x1ebc3b686e10f5a 0x5243dc84310f6e 0xe042914bc98bf2) (w 0x2f265e4869c980f 0x2634604c9330d51 0x2f2407b8bf90862 0x26343b14bc98292)) (q (w 0x301407b8bc90eaa 0x21f430282910516 0x300c35e4bc9825a 0xa2c6028bc90d96) (w 0x21f40a486050522 0x10c449f4605825a 0x197c2b087e69793 0x24fc3f245618a52))) (q (q (w 0xf7c3954c038cba 0x10c446684a10c82 0x2f243b045618ac2 0x14b42b087650c8a) (w 0x5240b68bd10b5a 0x118c59c45618bf2 0xcd44fc47658d4e 0x6e43d884250b16)) (q (w 0x10c41628b9f0362 0x1ee438f875501ca 0x162e41085bf0d7a 0xaf430182f50bb5) (w 0x204c1e983050582 0x10ac3b2882184ae 0x118c24f849d085e 0x1f4c37a872f0d56)))) (q (q (q (w 0x204a4fcc5f90f06 0x24cc3538b39858a 0x27e42188a290862 0x15842c58c010bf2) (w 0x4b443e85f90292 0x21a437145618c0a 0x301a2c5c8a112fe 0x162a4fcc5bf0422)) (q (w 0x300a2c5c5610c0a 0x3dc5fc8431131e 0x20aa514c14902da 0xf42d4482b8b6e) (w 0x300641585bc97a3 0x118c087882b17f1 0x300e0a486cb0d56 0x39c49988690c4d))) (q (q (w 0x300c21882b901d2 0x15842c58a290292 0x1586096887d0c0a 0x1eac2c5c98f0f85) (w 0x4b443e85610f8a 0x181649882e08ac3 0x12de3cc84b70f51 0x4b6096887d0ac2)) (q (w 0x15860d4822713a1 0x2a3a375c6eb05c1 0xe3c290487d8fa2 0x125a4e8c5bf09a2) (w 0x2ae4250412d825a 0x2a3e2a587b49453 0x44601c193056d 0x3a45d24c058016))))) (q (q (q (q (w 0x157c5504ba5913e 0x218417186d9180f 0xcc423e88509817 0x8445aa4c0d865e) (w 0x1c943624c0f85ca 0x2fc20c80d69823 0x35e02a8118817f 0x304e353810f0f69)) (q (w 0x196a236c7ad08d9 0x305632f82c51026 0x248a60bc2ff0f51 0x15e44c6492388c6) (w 0x306639587b50fca 0x306e1c78bef05cd 0x11ae23584690c05 0x30761728a390231))) (q (q (w 0x300260fc9bb0fc9 0x8d2610c1130b46 0x16f453782d985b2 0x1cec327831504aa) (w 0x20143214c239512 0x17e437c80730afe 0x77c1ef8746984b 0x190c12a87f5057a)) (q (w 0x1c4c36987330e7e 0x30a648a85bc984f 0x308c6128c270b46 0x24e2611c0230bf2) (w 0x26343a44c258b9a 0x137e19d84de984f 0xbfe3dc82ff0c9d 0x1cea615c5a3090d)))) (q (q (q (w 0x15dc3a44c2d984e 0x30b60968023185a 0x2afc087882b184d 0xbd40eb82d4957f) (w 0xc14183823705e6 0x168c4cd865c984f 0x30be2fc8073062a 0x1f92618c5771331)) (q (w 0x1f3c32e81df07be 0xba461886f10efe 0x52461788f1060a 0x23c6616812d0046) (w 0xbb634e82ed17ed 0x118c2d1899b0d51 0x5b4176c2ed1842 0x4b4011814911e2))) (q (q (w 0x15dc36448f1985a 0x1af42d18b4c97ef 0x30ce2bb86a8985f 0x8c61688f1185d) (w 0x30c43e148f1825a 0x4b4478873d0046 0x30b6499869291e3 0x16f2617c1c715e9)) (q (w 0x11ac24e4c319036 0xbcc17a82d10bb6 0x121a61ac305060e 0x309447842d985b2) (w 0x168c43785bc91e3 0x4b447887310eaa 0x4be0978756825b 0xaea096c12d11e2)))))))) (q (q (q (q (q (q (q (w 0x1c8c16a4731947a 0xc143d6884691e3 0x211a612c15d0b9a 0x121c612859b0f9e) (w 0x86c14c88f10552 0x1fd4182818b03ae 0x5742e68237046a 0x1cc12a85810242)) (q (w 0x1e64072871e8553 0xb5c07782a891e3 0x193c2cd865c8553 0x19042bf85bd184b) (w 0x17342fc82a90c9a 0x30de07487308553 0x16643d989b10dc6 0x17343db85770b7a))) (q (q (w 0x1e6403982551142 0x18460ae86109873 0x22844c3886911e9 0x228461b8618930f) (w 0x14a442487a4986f 0x1e8412e89a90b5a 0x16f444c89870ed6 0x9540398c39186e)) (q (w 0x16f2424c89f0b9a 0x19346128c37930e 0x17e409682a91092 0xbfc38f42a98b9a) (w 0x25ca17fc15d0b9a 0x5742e68237054e 0xc1c5fd807304aa 0x48416b815d0b9a)))) (q (q (q (w 0x95452b82551046 0x1902424c15d0b9a 0x5742e68849182a 0x22fe0ae88be9093) (w 0x3a42618a831689 0x16f445f861917e2 0x173443088a101ee 0x173425b85f91092)) (q (w 0x17343fa42a98552 0x10ac24e484982ba 0xf541ed846b0c02 0xb040ef85db033a) (w 0x29bc3fa82f305ea 0x1b843b6869d0e3e 0x9540ae85cd0f5a 0xd0421348bf80e6))) (q (q (w 0x142f08401063e 0x12410085ef0bfe 0x86c1728a390232 0x167c188823503e6) (w 0x16f40c581b9036e 0xb0415e8a6f046e 0x5742e680e50afe 0x16039825505ae)) (q (w 0x1c8c3678c270d21 0x140c5c15d0b9a 0x95403988bf1092 0x160415485f901de) (w 0x10ac410865a800b 0x118c499849f085e 0x18ec32986410c6e 0x17e4002864f0c8e))))) (q (q (q (q (w 0x2be4154815d0b9a 0x176c41240058b9a 0x1aac17a81df1266 0x29bc3c187d30dea) (w 0x212416282c1057a 0x1cc12a815d0b9a 0x77e0ae85cd182e 0x193432f8bff0c6d)) (q (w 0x1417f885903be 0xaa40ae85cd0bf2 0x1b84613869c800b 0x5742e680ef0f5a) (w 0x17e40398255054a 0x17344ce41df8b02 0x1aa43e78c2685ff 0x3bc0ef82ff0de2))) (q (q (w 0x17340398255054a 0x77e2c0815d0bf2 0x1e7436e8c270d35 0xa94077858103be) (w 0x17e42e6807304aa 0xf6c61a41df82ba 0x1a743dc84311006 0x17343d686e10eda)) (q (w 0xc462fc825502ba 0x309a17fc2ff0d51 0x127421887d30dea 0x3bc18882ff08c6) (w 0x17340398255054a 0x1fd217fc15d0bf2 0x10e41ea86010eb2 0x118c24e849f0876)))) (q (q (q (w 0x1b743cc87a90d36 0x77c17f87690f3a 0x5742e685f904aa 0x20ac4c6865c83bf) (w 0x193c231864d021e 0x5742e681df0c6e 0xe3a002c2a9000a 0x1b620efc2e11646)) (q (w 0xaa643081df0ac2 0xbfe0ae85cd1025 0xb8c00581331171 0x2ed414986e300d6) (w 0x6742e882190172 0xf0c1e9860110be 0x1db437087ad0f5e 0x16643d989b110e6))) (q (q (w 0x28c415e82c10f6e 0x10bc03882ff1342 0x12742148a170856 0x17340ae807d00f2) (w 0x2a243da85f90e3e 0xc4610489d28433 0xac218fc2a913a2 0x180a11cc2391162)) (q (w 0xc1411a82bd140e 0x173412b881307a6 0x8e40d987b502ba 0x127424f842f0856) (w 0x5742e685f90432 0x2a243b686e10f5a 0x165210cc8f10e3e 0x8e6214849b0dfa)))))) (q (q (q (q (q (w 0x102419c838b08d9 0x8e44fb84251006 0xce63b685cd04ae 0x1ed21eac2a90b59) (w 0xce638f81210672 0x10a450b895b07a9 0x79444743d58f62 0x256c03580b51386)) (q (w 0x2eec1548bb50086 0x27342dc85ad0786 0x16fc03883d50b7a 0x1ec43d7815d0b9a) (w 0xc1c0d98b848553 0x95c1548237060a 0x48416b815d0b9a 0x117438f86e10f5a))) (q (q (w 0x8643da85f90672 0x137210cca8911e2 0x5742e6849f0322 0x10ac2ca84f30372) (w 0x1dfc24e8429085e 0x28c42cf859b0f9e 0x1cb20c8c15d0b9a 0x644154c5bd0b36)) (q (w 0x8e448741918b9a 0x95c2e68a3108a6 0x173415441918322 0x1f920c8c19101ca) (w 0x6460c88a310b36 0x21844ad8a17063d 0x27da18fc7db0fc2 0xc7c214849d08a6)))) (q (q (q (w 0x5742cd859f0b9a 0x17342de859b0e5a 0x24542fc82190322 0x22c4119419196c6) (w 0x95c07282198562 0x243c1aa83408673 0x2f843db840312a2 0xbd42ed819d0c16)) (q (w 0x17344098305057a 0x1eb4072807d02ba 0x95c34e876d0dc2 0x10a44e78bec86ab) (w 0x6e40d9835487ab 0x1ed42fc8a310672 0x39410c85f88673 0x1aa421489328433))) (q (q (w 0x16f42cf859b063e 0xc7e0dc815d0b9a 0x8662fc82570432 0xce410c85cd1831) (w 0x28ac1ea89168433 0x118c600859f0e52 0x86438f8691021e 0x80210cc15d0b9a)) (q (w 0x1edc08c85990092 0x178451c82e50bde 0xaf416082f503e6 0x95c4098305046a) (w 0x1eb416b815d0b9a 0x16f43da869d0dc2 0xb062e689150bf2 0xc7e12b831f046d))))) (q (q (q (q (w 0x24cc1ea8a2b0fbd 0x16f42cf831f0d4e 0x245410c85f90582 0x4b40c885cd02ba) (w 0x95c39542c1800a 0x245410c82c10316 0x6442c085f901de 0x62e5b1812d000a)) (q (w 0x1ee43da82c505fd 0x2ce43f441918bf2 0x5742e68a310b36 0x22dc2de421996e2) (w 0x17e40c882190583 0x646072815d0b9a 0x247c2ec80e30845 0x156c2c2835b0c06))) (q (q (w 0x1174230845f0b56 0x1f403c849d0942 0x644154871e8433 0x6460c588230b9a) (w 0x215c0ae85cd0605 0x62e0c585f90322 0x1a44e183e5015d 0xfc0748ba5020a)) (q (w 0x20e20c8c00d113e 0x642154c2d711ae 0x261c15441918112 0xbfe45081171066) (w 0xc0e5da83e91351 0x1b8c3db89b10e99 0x173461b431f8c32 0xce64508191063e)))) (q (q (q (w 0x21410383030285 0xce43b5883300ca 0x17340c882ff05ca 0xb9a0c8c89f1142) (w 0x43c60042ff97ea 0x266c181c7b70d52 0x1edc23186a88673 0x173419c8a310aee)) (q (w 0x16643db435582ba 0x2fba1adcbf10f66 0x13144e1895b142e 0x28ac4fc85270a5e) (w 0x4c02e889f0b7e 0xf56450811900b6 0xf561ea835b06a9 0x14bc17389c3132d))) (q (q (w 0x1b8c00989f90422 0x28ac5d2889f1142 0x302410882fe85cf 0x2e94173859b0c2a) (w 0xd542db835b1456 0x22840ae85cd07aa 0x115c03e89aa85cf 0xe1c24f83d9184e)) (q (w 0x3bc2c985630666 0x227c2c0815d0b9a 0x95c231810f0b36 0xd560ae888085ff) (w 0xa941aa842905fd 0x1dac08c80490f4a 0x263444c87a104ba 0x173436e87690d36))))))) (q (q (q (q (q (q (w 0x22843ce87990f4e 0x285c4ad801085ff 0x20cc56389330852 0x22643d082ff10ea) (w 0x1e9c3cc869b131a 0x228444f819105ce 0x5742e685f9025a 0xda0c8c18b000a)) (q (w 0xfc0748089039e 0xb9e08b8bc0806f 0x128417fc3c3015d 0x41407e84290266) (w 0xf5607b85bc86ab 0x2241aa44398b9a 0x454154803f01d2 0x12dc0ae85cd01ee))) (q (q (w 0xf5441942a98b9a 0x130c148831f181e 0x276c6058c0705c6 0x2c9a154c5cd0552) (w 0x2cac434431f800e 0xfa44058a0e86ab 0xd6c5508bbb0766 0xd540d48a2b098e)) (q (w 0xd560428c0d0b7e 0x13bc262852716cd 0x2b41d981e503da 0xd540d28043015e) (w 0x21402d805100ba 0x17342df88a10232 0x140c581910552 0x104c44a40ad825a)))) (q (q (q (w 0x3a44bf810501fa 0x263c30a4355807e 0xb8a1d9c62b0dc6 0xd6c21c43d59656) (w 0x10e410882e48873 0x22841aa83b3096e 0x306a154c2a90b9a 0x2b415443558db2)) (q (w 0x62c002812d0322 0x89409e4005892e 0x3b408040ad85ca 0x2c00a8b8e8317) (w 0x141d284968323 0x1c004811e800b 0x54008811e844b 0xf9448880fa8553))) (q (q (w 0x5742e684291386 0x2eec1d140fb80d2 0x1b341998ae107ca 0x40402280d1019a) (w 0x2e7403480fb020a 0x3ee44f822510aa 0x10a424e845d1465 0x21408f80cd0202)) (q (w 0x5742e6806901f6 0x2ed207dc22510aa 0x270c08f83e5010a 0x3f408280cd0266) (w 0x2e7407d82a90086 0x3ee44f822510aa 0x270c02285670b25 0x308436a43a3953e))))) (q (q (q (q (w 0x11ec2d543b38dc6 0x3ec1d1c5650746 0x17346118b9d10c2 0xac07640fb82ba) (w 0x11408280af0873 0x10ee23d89a91386 0xece00680130765 0xecc4d483e90875)) (q (w 0x4f40a180cd08ba 0x5742e681ab00d2 0x117429a85ac8877 0xc6c19283b30426) (w 0x16fc18e8013002e 0x41400580ec8767 0x158c19980450a02 0x12de4e185950b26))) (q (q (w 0x158630a89990da9 0x2ed40428089122a 0x12de01184b700d6 0x26a42b3c06b027d) (w 0x10c083844d1386 0x12de25b80cd002a 0xc6c10989151861 0x16e62df831d0026)) (q (w 0xf9419989c31341 0x16e41d184b707d2 0x308c07d843b0046 0x3ee2e6815d0046) (w 0x1d043d7845d1841 0x5742e680fb10a2 0x1409684970046 0x1ac4e1810681f7)))) (q (q (q (w 0x33400a813f0086 0x10ee063881687d3 0x97428086d9129d 0xacc08244b7913e) (w 0xccc12e8371129e 0x270c2ca85930ac6 0x11ec4ee45b9913e 0x1de412a8b968bb3)) (q (w 0xc6c10980190daa 0xc740068013002e 0x16e457a42138b7e 0x9560d481a30bb2) (w 0x16542c984b713cd 0x12de44f89c3142e 0x16e62ca81e915e9 0x2bd40e38a0b069d))) (q (q (w 0x227c15485b90852 0x47c02a8ae1044a 0x33c0a0411f8876 0x4400581928283) (w 0x64e44f85b915ea 0xae2112c6d91809 0x19c09f80f3052a 0x64c11284c3033e)) (q (w 0x3f2033c47b113e 0x39c00a82bb03ce 0x50408f8067019a 0x95425b832908f6) (w 0x227c0ae85cd0426 0x5c47a85608283 0x64e12a800d0026 0x11ec08f83e900cd)))))) (q (q (q (q (q (w 0x227c1d184b70652 0x5742e683b280cf 0x17e40a0819300ce 0x4b424b815d0b9a) (w 0x19e07d80050046 0x1a4a07dc1971805 0x5742e6873b157e 0x19c0ae85cd05da)) (q (w 0x28c2033c0050046 0x1d2c0728431116e 0x5742e687130e76 0x168c46687b8823f) (w 0x4b60ae85cd1462 0x121c0a0c5a30f69 0x1c7a096c12d04ae 0x17e408f812d1856))) (q (q (w 0x86208fc8230046 0x10c439f87330da6 0x484423821b14d2 0x1b4c0ae85cd0bf2) (w 0xb44616873b0e7e 0x5742e68ad7059a 0x1734182873b0862 0x1d1a096c74702ba)) (q (w 0x218c3a5812d04ae 0x78427d412d8bf2 0x180430f854d060e 0x1e0c2e6842f0936) (w 0x1ee4230845f0fa6 0x7840ce41938af6 0xf643008547060e 0x1e0c0ae85cd1002)))) (q (q (q (w 0x1f8a0cfc6f50fa6 0x14a40cf41e7918e 0x117c17582e90b5a 0x11742de819308c2) (w 0x17343dc8c210b46 0x64e30887e702ba 0x17e40c982570fcd 0x67e2b884868327)) (q (w 0xf4c1ec8a8117c1 0x1734487880105b2 0x2f84398421382ba 0x67410980d901c6) (w 0xbac1748ad705a2 0xc14218857102ba 0x1eb40ae85cd033e 0x17e43da876d0dc2))) (q (q (w 0x15c461585f9149a 0x47c011812d0326 0x1e6a002c00500ce 0x1449c800515a2) (w 0x38e21489fa80cf 0xb84434897f0329 0x145d78066823f 0x155c4748456800b)) (q (w 0x168c3d5406787fe 0x64e00286bc825b 0x28b20cfc5bf14cd 0x263436442138b7e) (w 0x142e686bb0afe 0x64e00286b10326 0x2f0a10ccbf70d75 0xe742d5425581ee))))) (q (q (q (q (w 0x270c2ab855b0b52 0x218435e83bb07fe 0x228408f86c904f2 0x1b2435e859b0d6e) (w 0x1af208fc6bb0432 0x47c43286c9131a 0x64c35980050b9a 0xff422b411f800a)) (q (w 0x167c3da419388b2 0x15fc27042a98fbe 0x4c00b860e859b 0xb6616287b885a3) (w 0x4400580150c4d 0x1e842bb87da85d3 0x30cc34d42eb9132 0x1114068810085db))) (q (q (w 0xece40286bc8747 0xeee08f80050b9a 0x4400580150c2d 0x10ee1428ada87d3) (w 0x1eb4370876d1075 0x145fb802288c3 0x47e1dd811f05ae 0x2cca1ddca6b0575)) (q (w 0x47c35f44878aee 0x16fc5594005800a 0xccc29789e2823f 0x12de28083328937) (w 0x13863aa859b0ec5 0x19ca2b0c1b11555 0x54434a43f987f2 0x16d42d985588b9b)))) (q (q (q (w 0x17fe0fd89648bdf 0x2632305c24f1755 0x143aa876310de 0xe3a002c005025e) (w 0x88c4e9412f8446 0x189e53d82368c23 0x1dca31dc8b30611 0x1684359464786f2)) (q (w 0x56c31b45a18d8a 0x6a4556465382a2 0x1b3e4bb85ac8ce7 0x1b4e3a381fb0fbd) (w 0x8960d780150449 0x58e32981630c71 0x194e39b80810d65 0x1f5a36aca5b0e8d))) (q (q (w 0x96432546fd8aea 0x26e4413464b8f26 0x117430e88148e63 0x6f41c74741893e) (w 0x6f626885bf0426 0x1b2c31c8bc90d75 0x15c43cb42138d8e 0x93c3f9865a8e9b)) (q (w 0x1b1c185830902f2 0x17e461485c90da6 0x1d6640d8b95000a 0x1afc3d58a510bfd) (w 0x1d643df87210e7a 0x122ffc81b0bf2 0xdfc469475982de 0x8ac2dd85ad0b52)))))))))) (q (w 0xc2c184817904e2 0x17fc3ac87f58b7e 0x18422ffc005092e 0xc240bc827115ee) (w 0x17fe00285ff0616 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,297137347494770285183347638311),(2,8265145753303577206878),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,1188999232510689289),(16,16949685320931284596141119062757670946),(17,12886425686),(27,8523328107792261324935),(30,1103488573884522677),(38,12483559510),(39,584376614952234360226876350603),(47,8781713157805590560972),(51,302093037140485943987827785754),(69,932325396946477102),(86,6899861494274374975636),(95,1103480875222524053),(107,85772310036623),(113,977344347165614102),(123,16643973207),(125,873798942822842502),(141,12483526811),(142,1076465869292830766),(143,1058470172212813997),(150,123153557487675),(151,1026919682966642856),(160,8255307835),(177,85771571437601),(181,123158188392481),(183,12953297049),(195,15033958529),(197,65288709594692868663033990),(200,8412526040113757683728),(201,166076904738331099237004008921442000519174),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(206,14905419600110310195234),(207,8523413698178970861711),(208,873797843311214726),(215,107214464712872),(218,2089335797133173826439968242941962),(222,71032620078056829302931594),(223,10847144912192706764806),(232,71939609680754869359984774),(233,1035923583082487942),(234,1035927981531652230),(236,8670969628123868012742),(239,8744783614469786189992),(243,9150639005139001606187),(254,2170465435547780508135207559380998),(255,2150183021712667094620374800023562),(256,10994736881380184383498),(265,9150233632238901395486),(266,1053937981860438154),(267,1053944578930204810),(268,974878),(270,891355518339429006588332318760),(271,1053941280395296874),(274,1026921332435419304),(284,75260355146453626219339824),(296,122105197422654854925770786),(297,819754099772031030),(298,2031735),(301,68917073752787108832157841),(302,136904701452441),(313,105564995960976),(314,4353900032388126662703),(317,16616688732438838669006218255830958086),(321,508932598966394894),(324,586850075887736166076705276042),(329,100067639189650),(330,102266662445202),(333,47283362340893),(340,15704481904),(352,2596440612436604687426689681326102),(358,3800470679781707800623),(360,126456924520550),(362,2434136757675242939008448914014232),(364,1116942189973676087),(371,842259452384034902),(372,8412526040113757782044),(373,1884279),(374,10469957660),(383,5903611203607747166289),(384,12483739734),(385,25922542368326954486022046178496217119),(392,1058448728984551597),(393,2028466290842674116885172300431366),(394,648567827518971919),(395,576523981135003707),(399,10470252679),(400,14794739153262386675778),(412,3164372847695534233471583204409375),(415,247614002861602096447494873094),(416,12027736546106405347334),(417,15053002578592818323462),(421,113263121064070),(422,1035941177416278150),(423,4665506392969185958954794556178566),(426,8412557569709464420508),(429,1917051),(431,102816082665619),(436,16711819465),(437,63174011941252126548869255),(443,2028466291749516073564784185065478),(446,12175328519691929477130),(449,113263389532298),(450,128656552321179),(455,1026919682631098536),(459,62871706699349633019265160),(460,1062974870412394690),(463,8154384215269987958920),(465,9187437903399454187670),(468,3948026620171965292614),(472,1058448728514674830),(473,576525629798178846),(476,936862535504150670),(477,824241198402494506),(490,8412557571358731862170),(500,1026919682631073904),(502,8412728724089973784721),(504,1067481219825541326),(508,156546505898354161178027518096747805097990),(510,2332724719933924086383570313297926),(514,284753714274889124271362351123),(515,12214788182),(517,921064265893571236389594759218),(527,531473140380483654),(540,100065692762255),(541,302093037140503958386337341495),(543,576525629798441046),(560,27203930336646697224339496),(565,123314123386407213708361757),(566,28110846098317551004565532),(568,508932599234945041),(577,4722803379867624931353),(578,549504033309335631),(579,36876480731324933842026546),(580,522480784801194034),(582,4243161012903637934105),(584,4353827965996116467737),(589,589330491504476598005464105154),(603,75264229480686291741327529),(608,125903880405126),(609,100616656593031),(610,1884387),(611,1917155),(614,1639370194860736556),(616,124806650757288),(619,16711983320),(623,35667149065317487917588527),(624,12885909568),(629,9150657044280012767398),(630,127558852591782),(635,8781654582419776725127),(636,680106771759169623),(637,13282196222757367775272),(641,128108541313192),(642,869283245211238416),(647,486447590205251631),(648,1071984270166507591),(649,1121531009873404070),(658,129758144315562),(662,864786795630829615),(666,130307833036972),(686,6863013053111030112270),(687,130304678666394),(688,1071983720074371111),(691,66498483964537087903039633),(693,136355885252788),(707,100616455266439),(709,8264717872301079248987),(720,128655343706142),(732,9187451428493732511913),(733,1071985917487882413),(742,7084252339176946802719),(743,14905550241887463145536),(744,14351864145614343323654),(745,71939757272735053362872459),(746,14315123789751604543522),(747,14942159955973048975366),(748,13758734493),(749,15089887040847405711394),(751,14499591230488700059682),(752,14647165183078376472610),(753,14794739135668052885538),(754,837770148085883049),(755,14757976289297786732608),(756,1004405532986228875),(757,3186983),(758,3186987),(759,581027580426731570),(760,783706608773414958),(763,80273610948638),(764,11677712430),(765,1360508812254935739502189928356846109486022690),(766,2434149150677748454006948261855266),(767,67708073966026909212155998),(768,14942313105852063088706),(769,15052993570294320398402),(770,842270990074765326),(771,3318087),(772,3318097),(773,797180567908302879),(775,1035908187906162790),(777,1071983720075436198),(778,80273610948722),(779,80273610948720),(780,6899789428982211895387),(781,1103511113872875695),(782,990862294349643824),(787,927820691297132582),(789,1116972981198831736),(790,1053922586415644778),(791,130307833077937),(792,4169446099150908809230),(793,414381198463688735),(797,106106026541070),(798,1071986468921237643),(803,4169446095851568226321),(805,927820693310414895),(809,927843781712404495),(819,810742502202212376),(820,16376012973),(825,16376479925),(831,927840490828922958),(838,396364600662482975),(843,4243165518152532975642),(844,4178562654333706465385734193397792),(854,3948067152569081397327),(870,121508115734677),(871,8707439716875834621984),(872,15839535317),(873,1053944574902657067),(874,837748699420827695),(875,864790096045736000),(876,1026919683100868776),(877,927821796849270862),(879,98967590600790),(881,80273610948698),(882,1008886590141939808),(883,128651451351134),(884,36876185524866912287866959),(885,1053945129088696492),(887,4722875446808652931120),(889,71939720343210412343918790),(891,15503966415),(892,6715398548333900587023),(893,136355079987377),(894,1053968764628787306),(899,616563056637872162360201330848),(900,123710025212097),(904,2150183023526277184971203076702218),(908,106114617548960),(914,576525630670856271),(920,869253555914399758),(928,47152829768354253729300512),(934,1117005965272211534),(946,5030423857687630039026178384912416),(953,508950193568473105),(954,16712007797),(989,1008905284121591904),(1013,8264925050529462878257),(1014,7083959600254909153302),(1015,8781650092016033931406),(1016,544997684231815238),(1017,216198623455862801),(1018,4766920921400994664843247973793945),(1019,9150621011627119288416),(1020,8744301688622559010863),(1021,783720353071489158),(1022,71939757236698009872507022),(1023,4722875425365424341009),(1024,4722803380417380745247),(1025,436897547735801887),(1026,576525629798441019),(1027,752166015937077346),(1028,130857723322563),(1029,74962182506742967994745030),(1030,8412670175645416308881),(1031,100617059246215),(1032,941322698448764976),(1033,4722875425365424463904),(1034,85769423954013),(1036,4169401061505165893649),(1037,15704998011),(1038,15436030071),(1039,16644882551),(1041,16644489335),(1043,481917598943272974),(1044,38689205319406831901335581),(1046,4464643552723060965414),(1047,1062978716488294539),(1048,16375980203),(1049,80273610948694),(1050,4722803382616404000799),(1051,95),(1052,707150362641645626),(1054,8412728726288862822560),(1055,8412728721340187803801),(1056,1026944424931295426),(1057,819718358059868190),(1058,1013397887356977230),(1059,247606446115881701997610811420),(1061,14899863727),(1062,8412728724089973891266),(1063,8301989711202151415872),(1064,1876188),(1065,4353949547791886106646),(1068,41210611579740937163839757370727514144),(1069,136905573671081),(1070,136354475204704),(1071,14315123807345938333762),(1072,229),(1075,106115422896301),(1076,12550815883),(1077,8781708627814328426662),(1078,1062978718233223343),(1079,12885876800),(1080,15503990991),(1082,127005875183751),(1083,136352327802993),(1084,15033442334),(1085,136354475286641),(1086,98967590600818),(1087,15101075609),(1089,12953428139),(1090,13825851438),(1091,1044962120432017583),(1092,1040432130981970062),(1093,126450683011155),(1094,837755300248821821),(1095,130857387450534),(1096,62264033538115550323064846),(1097,8634085096041432768608),(1098,116560246309013),(1099,1008892084880662555),(1100,974951),(1101,16644833409),(1102,102816619602090),(1103,2040037),(1104,102816619372691),(1105,564568668182714883271296229521),(1106,123159598211216),(1107,4464643538426188316697),(1108,8523395675534191108231),(1109,517946946456313882),(1110,38690090871222505516228633),(1111,12550750259),(1112,12549775403),(1113,97309933518862),(1114,4722875449006535073809),(1115,2596452991836997541229438672568342),(1117,97309933486094),(1118,123159865720854),(1120,8191291231260732743815),(1121,4464643520832861315094),(1122,1053944579265749130),(1124,463901001343385614),(1125,1071985919098216587),(1127,4722875446807511818257),(1128,693617570573901875),(1130,1802357),(1132,4722875446807511965743),(1133,8744333213818339852305),(1134,8781690617264579412143),(1135,136355885293748),(1136,463901001410535438),(1137,4353683833214512390169),(1138,4243161012903638130719),(1139,14765433011),(1141,1116992771736944734),(1142,16711909589),(1143,797207510372941904),(1144,100061598179351),(1145,16644055105),(1147,8412710712439907877058),(1148,9187505493132019597506),(1149,806211407468380186),(1150,8633940980853356912704),(1151,302093037177474007727421743159),(1152,1049403591276150822),(1153,4722911480554212614192),(1154,1058442130840731787),(1155,1049436031634735248),(1156,119310837670022),(1157,38689795628729638756548625),(1158,4538335941879778246681),(1159,553991138517336086),(1161,100617461874835),(1162,12214788183),(1164,549504033309311041),(1165,102816082509963),(1166,1121530462735163553),(1167,2028466291749516060052333485178886),(1168,8412728726838417309849),(1169,3948040130970779901981),(1170,4501487493027436552234),(1171,134702725243050),(1172,8781650092566124912779),(1173,3579091732100301447185),(1174,100617260769449),(1175,8264717870651811807323),(1176,94011465785358),(1177,38689205319406831901343773),(1178,106114214731921),(1179,1035925232752582790),(1181,100617260589203),(1182,16376340693),(1183,4169401061505165950993),(1184,15772401871),(1185,8412728721340188074137),(1186,71939757079054428111249543),(1187,36876591452328371157786706),(1188,8781650092566125297799),(1189,71939572769262770536964298),(1190,274745968703152142),(1191,1035928531555958952),(1193,842257795935232014),(1194,36875705900513246224801823),(1195,1067476821644869837),(1196,15772475614),(1197,136904701575337),(1198,9187550532427431993513),(1199,71939646596776409689555138),(1200,8781690634858375987335),(1201,71939277558301698171396231),(1203,581901340111485294469973606594),(1204,136905574105255),(1205,544999334170386520),(1206,1998957),(1207,123710025179329),(1208,360331405596811281),(1210,16711917781),(1212,1013431976244936864),(1213,38689205319406831364472861),(1214,4722659247085215547417),(1215,12282380423),(1216,4353868498943659786262),(1217,4722875442959758254112),(1218,3468402267056396263453),(1220,6604483882421530288210),(1221,544983389170819097),(1222,576525631207751771),(1224,8781523980229606236330),(1225,9039454100151123853394),(1226,2434149150677748508063339809095720),(1228,576525631207751739),(1229,576527830231007319),(1231,15772426447),(1232,16711876821),(1233,38690090776634817572503577),(1234,16711876725),(1235,1933405),(1236,1026942224498704541),(1238,38689795628729638756933664),(1239,102815746990219),(1240,129205166907531),(1241,129205167038618),(1242,65289816489413132611166344),(1243,3948026620171965292558),(1244,1581105),(1245,508960090381475872),(1246,8006463442074871660576),(1247,508960090113040416),(1248,1121523315976560841),(1249,9187505488733100589209),(1250,136904701575369),(1251,15772385453),(1252,16712007861),(1253,16712024245),(1254,16711909557),(1256,71335294353921087464898728),(1257,102816552485034),(1258,68915893003520062491336849),(1259,355810761995796511),(1260,136903694917813),(1261,102816619602074),(1262,14765629613),(1263,4722875425365692899360),(1264,508942495779250208),(1266,1026942225639629000),(1267,9187582055974079889602),(1268,9187505490382368080066),(1269,8670996656319037505730),(1270,614090199169038882007928152262),(1271,1008927826257715356),(1272,391843957598208031),(1273,9187577533127898046572),(1274,12953297041),(1277,517963990832963606),(1278,1581089),(1279,1121530463137759433),(1280,8781695141206782566535),(1281,75260133808052635177730098),(1282,100067437764751),(1284,130307833110700),(1285,7711315536895115788319),(1286,8255135830),(1288,4169256924873861890073),(1289,8670996659067816575170),(1290,8412728729037172129949),(1291,16711876789),(1292,75264044999740253590274208),(1293,134156190974157),(1294,564568668182813988854263464093),(1295,136903694819497),(1296,4169401061505165942801),(1297,1058467970437398582),(1298,129205167055002),(1299,71939720181062681064751242),(1300,62264992948960715774558240),(1301,1058468520529338524),(1303,8117409653533988520083),(1306,14765400237),(1307,8671010152272834715817),(1308,12550750355),(1309,36876185524866912287842330),(1310,91812442529806),(1311,134702389682322),(1312,508963937799643153),(1313,71334740474159586953936978),(1314,127005875363990),(1315,873796744135131270),(1316,71939498851661743459262606),(1317,4353836957801201844246),(1319,8634085135073625366571),(1321,1040450824827379878),(1322,8781582520427289559175),(1324,134155452711068),(1326,1049409089505689648),(1327,9187451396603197095984),(1328,1876088),(1329,837768498281513018),(1330,15839174835),(1332,508942495175229454),(1334,8486511180284925698087),(1335,4722659249833927507985),(1336,69823878811473872481214658),(1337,302093037177474016524588507191),(1338,508950193300037649),(1339,7600896307071447253050),(1340,79170139185167),(1341,113259361722383),(1342,3800452665383265624078),(1343,4722875446807444717585),(1345,16644923565),(1346,66496823735047507567280266),(1347,4464621031976145002543),(1349,927847080649941007),(1350,797233348962942992),(1351,576520131971776560),(1352,893021),(1353,1116991675178483832),(1354,564559297937638673671957897362),(1355,98967590600734),(1356,130857656164558),(1357,8412526040113757700186),(1358,36876591452328370083913778),(1360,16644931764),(1361,864749957629435968),(1362,105560834465856),(1363,8781690634858308878470),(1364,1035933472713662528),(1366,16376479916),(1367,130307833036971),(1368,71937949244090909535092874),(1369,1071985919098577069),(1370,1071985919098478765),(1371,129207784300717),(1372,113259362132049),(1373,1116976276981891161),(1374,15503966383),(1376,122057670385835),(1377,8670987641421523443850),(1378,1058473471284658342),(1379,102815948292235),(1380,24181209833117721066348558),(1381,8781708649256550097071),(1382,71939314388726255191449766),(1383,136904634179752),(1384,8264717872850835062871),(1385,4501523517975896342554),(1386,1007646),(1388,16712040629),(1390,927820691297132586),(1391,517971138665267270),(1393,1076488417939357864),(1394,9150404799260976144438),(1395,136354475475033),(1396,134702456807590),(1397,128108541386920),(1398,15772401839),(1399,1008889887065841751),(1400,12953444525),(1401,1071953480082833547),(1402,102266863780006),(1403,99517682008208),(1405,127558382452825),(1406,7158178969947227742342),(1407,6715421084482033303696),(1408,69520097627382948394500263),(1409,12282093703),(1410,1121530459916198055),(1411,1121530459916198038),(1412,7121168354119737008158),(1413,8265069165717538734161),(1414,106115020210320),(1415,15101190319),(1416,100617462005907),(1417,1117019159076413545),(1418,123151745482774),(1419,130856985010337),(1420,85772310077578),(1421,102815746875531),(1422,102816283811987),(1423,8633918500243850543278),(1424,69519986937908557700620435),(1425,130304678707373),(1426,15101075601),(1428,12550815787),(1429,8412557571359201657000),(1430,564559297457987292910505246854),(1431,8412526040113757872262),(1432,927820695726858321),(1434,106114617532583),(1435,7121285486199667286183),(1437,12953444521),(1438,111612980969628),(1439,7121253957703136583710),(1440,106115422855322),(1441,564557181948514961897437888657),(1442,8412557571358731862166),(1443,8412557571358731853959),(1444,74961665642069549325713440),(1445,1062974320186712239),(1446,576527828821663774),(1447,8596759261228663439377),(1448,4464630029828476837910),(1449,1013431422596300938),(1450,136355146793132),(1451,71939831041687053751648426),(1452,7674777890850203615367),(1453,9187491977930661314694),(1454,8781474434036232470663),(1455,842270998262898835),(1456,102816619511955),(1458,1058470170803429546),(1459,136355146793137),(1460,75264192109764900800970802),(1461,127005875388591),(1462,8523422685585472848022),(1463,927798153926205470),(1465,4501528034769931788338),(1466,8486430115490425069607),(1467,85765866643483),(1468,216198623187427345),(1469,3948017612972643278879),(1470,83566574952471),(1471,517946396499173398),(1472,8633913996085943459883),(1473,549505682912321630),(1475,3800277003555106447377),(1476,85768014356507),(1477,100065758928919),(1478,1008885483583037465),(1480,69520097465186833368743983),(1481,9150620988537844391975),(1483,3947868970543292342289),(1484,5313175762413703004207),(1485,355825057190371342),(1487,4353823445353052291103),(1488,3800421135787424604191),(1489,999846400638591007),(1491,123153289052247),(1492,134705208270944),(1493,355810761995763743),(1494,974903),(1496,9187550532425552830630),(1497,8302030247994227081244),(1498,515041091202301341315915432076),(1499,123708011569297),(1500,106114483224721),(1502,47282154250255),(1503,8781708631663357329583),(1506,6530723929370300702752),(1507,136905574064281),(1509,15101075613),(1510,2028404386284037923464322595741730),(1511,8255094843),(1512,1062956177238188213),(1513,8657748033),(1514,564568668182832007651624870082),(1515,5050926650845589515663179785642129),(1516,1121530462668038296),(1517,1071984270165729319),(1518,927803652155555921),(1519,53332085841953),(1520,122406174417886809864421391),(1521,100065759379479),(1522,8590934134),(1523,8658034774),(1524,819738700904062999),(1525,8781474434036165386382),(1529,62676525260847),(1532,9150161587290858307675),(1534,1008876693194801246),(1542,15369765020),(1544,8633652752125667172382),(1545,85769423413275),(1548,100064148979806),(1550,102815746982026),(1551,513463690008846368),(1559,1040433780786364585),(1560,1053944575976980574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521772,get4 s2521772 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521772 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f92308c3df12f5 0x394396475987fe 0x1d0240bc59b116e 0x205c410c64f07be) (w 0x58c60c85bd15aa 0x23943f24817922a 0x172439586c70f6a 0x17244c64817902e)) (q (w 0x1e643d287a7175a 0x165421488170e3a 0x205e184824f02de 0x197a109c1630425) (w 0x22dc3a0843107be 0x58c42c876501ca 0x84e44d88eb0426 0x1d060b188210f69))) (q (q (w 0x1a6c3d286110c99 0x205c44d87410426 0x58c184824f03da 0x142ff893502de) (w 0x1d9645e895a8427 0x1d943e2889b0b15 0x1eac11b81b90f7a 0x1fac3cd86bf01ca)) (q (w 0x1afc32880730f82 0x24d42fc82130e42 0x2d32109c0050bfe 0xc2c0a4835b0672) (w 0xce60b785ad08ba 0x1f945b988af0e8d 0x1ed432d87df172e 0xce42d985c90d8e)))) (q (q (q (w 0xc2c0bc8309049e 0x88c2fc85a90ab6 0xc24138822b0fea 0x125c0b7830b02f2) (w 0x17243084339800a 0x1a6c3cc87a50c9a 0x5240bc83390bff 0xce6002816f0616)) (q (w 0x7942ca80f50575 0x1846184830b03da 0x2fe406c84310581 0x79412a87410576) (w 0x58c3088309049e 0x84c19c816f126a 0x1d6422b42c1800a 0x205436387b51826))) (q (q (w 0x5bc16085b30b92 0x24d40b185ff000a 0x58e002816f0672 0x1fd43df859f15a1) (w 0x140b787ab0f36 0x24ba160c49702c6 0x1e6c3b287bd0af6 0x8dc0d882bb01b2)) (q (w 0x1cc3d587c10fd6 0x1c1435f89350ca2 0x84c1608163000a 0xb042c587c48583) (w 0x1f0a160c1630f56 0x6c415b827900ce 0x93c3288073046e 0x1eac185830902f2))))) (q (q (q (q (w 0x16d42d9816f112e 0xce60f6830880cf 0x1afc3cd80670581 0x1410981630e0a) (w 0x19e5ec85aa800b 0x168c3a441638aca 0x55c33742138b36 0x16743db42c182ba)) (q (w 0x198a2c5c2130e76 0x1a1a2ffc15d02d2 0x22da308c6790b36 0x1d0606f85bd0866) (w 0x19bc160875310de 0x8c400287550d6a 0x206432e47598932 0x1d9621985770fca))) (q (q (w 0xf7c2508239093d 0x93c3b2864d0f4a 0x193c40c87b48473 0x1e623b2c4330e82) (w 0x8e611c8765087e 0x184433b899b0d0d 0xc2418581730472 0x8e624c8231000a)) (q (w 0x27d432f88190fcd 0x20643d2443f8ae2 0x10fc3b2c9f50c9a 0x1264118800515ce) (w 0xe2c204846c887f 0x262c250849d07b6 0x2a6a1edc76d0c9e 0x27d41ed446d802a)))) (q (q (q (w 0x1d9409087410f72 0x8c40028ae7087e 0x18442de43db8932 0xf6c33b86890ae2) (w 0x126411880050472 0x5cc48586388473 0x1aec219830b0d8e 0x8c400282390cc6)) (q (w 0x89211cc9fd0932 0x60c136826b02c6 0x58e24c83090616 0xf6e3dc89330d55) (w 0x15c434d89330f31 0x140b18ae707b6 0x58e24c8c0d0462 0xae21edc58b0b79))) (q (q (w 0x275417188691632 0xf6c184830b0306 0x140b18499181a 0x58e24c82390462) (w 0x10fe0ab81510cc1 0x10fc33181610d15 0x1411c816302c3 0xfa20b1c4990462)) (q (w 0x58c3ac42398f9a 0x1e1c4d687a482c7 0x19d421e879687d3 0x167e2cf8a3a887f) (w 0x1d2a236c7af08d9 0x4c42d64759887a 0x1fd64d186ca8ecb 0x64240bc38f05c1)))))) (q (q (q (q (q (w 0x1d6433641918caa 0x56c0b386628cab 0x18e40ab863482cf 0x1d343c3475982ce) (w 0x50c20b80d48e9b 0x298436c4417827a 0x1e244d687b49033 0x1e544d687e49043)) (q (w 0x20962bb843302ae 0x1704412853d05d5 0x174a412c2fd02c6 0x27544a745d39196) (w 0x2cac58f8b549057 0x1d04410483b90c2 0x1b9a410c43302ae 0xbf40b188211282))) (q (q (w 0x5cc0264821904a 0x21261158308904b 0x16f242ac4e30b29 0xf3c32e485785d6) (w 0x69461743cf8f2a 0x218e1458b1e90b3 0xadc432c9d50611 0x15d43ec4873913e)) (q (w 0x15d43ca48818fca 0x1bf43f045758f1e 0x225e10885268dfb 0x440d7800b1659) (w 0xf3434c8788915f 0x27d424e84a1102a 0x58c37b86999452 0x2ab245bc15705fa)))) (q (q (q (w 0x168c3c446698cd2 0x138c28948b98e6e 0x10a42e085950b26 0x1f8c04087308a27) (w 0x3bc2898655087e 0x22dc37b843d12b2 0xa5221fc2fd02c6 0x7a40e9894f0012)) (q (w 0x16542c9856515ea 0x207c4cc87e88e63 0x10a421e87310caa 0x55c07782310d32) (w 0x11a419f4655887e 0x137426d869b0376 0x143c3268545104a 0x12fc1ec83df07a6))) (q (q (w 0x1ce43d184a1093a 0x1e9c17587a10f4a 0xbf40b189410f3a 0x30c20ddc3a502ae) (w 0x10a43988941103e 0x8c417e81630376 0x6ee410843f0caa 0xb9219fcb670611)) (q (w 0x88c115843f8eca 0xadc4398b2b0306 0xc2c4ad859509c6 0x10a419f88610612) (w 0x25642e0886307d2 0xbf40b184990462 0x11a6136882a87d3 0x218411883091452))))) (q (q (q (q (w 0x4c44d944db87d2 0x27545958183138e 0xc2c2ca81ed129e 0x2aea271c8610612) (w 0x2caa287c5bd0b36 0xc2415c82bb03ca 0x143c3f4454590c2 0x17042a184e3103e)) (q (w 0xfa426d8429087a 0xbf40b184990462 0x6ec410815701de 0x1bdc1ad88568377) (w 0x6ec17e81631282 0x59c4fa86388377 0x26b435c416182c2 0x6ec07786c702c2))) (q (q (w 0x144c17e81630dee 0x1b22077c2fd02c6 0x1acc07786c3062e 0xf343fa80ef8376) (w 0x1704363853d0d72 0x27f40dd82fd02c6 0x59e1d986b282c3 0x1b2c0b086c30ade)) (q (w 0x1aea077c1bb01de 0x166424281618aee 0x256437b86c50d72 0x1b1c36482fd02c6) (w 0x8ac59f43178376 0xf7c2d689cd0c72 0xc2424e84a108ba 0xece363830b0292)))) (q (q (q (w 0x84421ecb210231 0x219441d82e105c6 0x18e44fa826b04da 0xc2436083b3127e) (w 0x3bc363830b0292 0x3be0dd83170462 0x6ec07784330d75 0x1cc12c882681df)) (q (w 0xc5e01989088377 0xc0a1d9c22b04e1 0x39c48943038aee 0x1ce44dc8b9689b7) (w 0x233a271c7a30c9a 0x74a287c4f507be 0x2c0457a4513806a 0x1cc2ae4655929e))) (q (q (w 0x93c31a8af70d33 0x198c118830913ea 0x19da360c0ef02de 0x16f407786870aee) (w 0x3bc33686870b3a 0x1fd60bc830a8e63 0x1eda410c3cd14f9 0xc0e181857708c6)) (q (w 0xc0c27181790099 0x58c4ac881b05da 0x2564618404d85fa 0x1cc402682fd02c6) (w 0xc0e42b804d8d82 0x1f6c3ca80811041 0x194c41044e38fca 0x16743a387430e6e))))))) (q (q (q (q (q (q (w 0x2f3c39c44e389c6 0x2504026830309c6 0xbac61882fd02c6 0x1aea026c9fd009a) (w 0x58c4ac85a1169a 0x59a181c04d05fa 0x136026830305d6 0x10fa0b3c6a105d1)) (q (w 0xc2413883b30446 0x1212174c30b0306 0x19d41f485990aee 0x58c4ac86f70d06) (w 0x134185814905fa 0xc0e07786850d0e 0xc2c0a489bd0b29 0xfa4287868887d3))) (q (q (w 0x1a141ef83030d02 0x8c431a82e903da 0x13418480ef0932 0xecc55c86ce85d3) (w 0xbf40b182310dee 0xc0e18581490612 0xd6a1f4c3690731 0xbac2de8b3d0a4a)) (q (w 0xc0c13883b30446 0xba40b783090462 0x152c40a4303809a 0x14a44a08ab9093e) (w 0x3d42ca8aa116ce 0xc2c0a4824f0a8a 0x7b40d181a502de 0xc0c17e816305d2)))) (q (q (q (w 0x10f2174c04d0612 0xb8c431821112b2 0x9b44ea866705c2 0xba44fa817904d6) (w 0x58c11883090616 0x13443080ef05fa 0x165407a8544809b 0x10cc3d240ef8616)) (q (w 0xe4c1c242e98d0a 0x2fe15080be8607 0x14b2002c47f0009 0xa945f442a18462) (w 0x10f608b8ac6870b 0xea221fc48f14f9 0x14e43fe43a98916 0x12162a08a5488ff))) (q (q (w 0x2c72247c5bf09ed 0x15fc5cf44e3818a 0x143e29f88dc89ef 0x2b32296c5c31205) (w 0x132c2fe45a18b7e 0x17f62b988a68997 0x2f32329c59b11fd 0x5b44514667831e)) (q (w 0x84e30c82128d43 0x77a30cc4811051 0x56453741df89aa 0x10ee2cd843a8d83) (w 0x9ea0cdc19b0439 0x124c2de418f831e 0x9ee240897a843b 0x64a240c599090d))))) (q (q (q (q (w 0x14ec4a241938b36 0x124e245859e890f 0x16e22cfc57f0ca5 0x15ec26f45b9834a) (w 0x10ee2bf843a89bf 0x64a13dc15104f5 0x135436c41938916 0x122e44e852105c2)) (q (w 0x205a329c52d0f69 0x12fc30746cf8db2 0x19342b8865e8e63 0x208611182148ffb) (w 0x2ff2412cb6f0d85 0x7cc31d4827809a 0x190c2d1864e9053 0x1e6c5d388269057))) (q (q (w 0x1c0754827809a 0x85414885451077 0x215e17282e31682 0x7cc075831f05c9) (w 0xadc15d82350522 0xc2412782370362 0x5dc373899f14f6 0xf6c413887f02fe)) (q (w 0xaec18f80ea87b7 0x7cc51c82370362 0x21c41278a7b046a 0x21fc118830910ae) (w 0x1cc14146e792b2 0xa0e2bb865d0fca 0x1e8c3d281bb0e71 0x2bd40d882830c9a)))) (q (q (q (w 0x8644ac8b0d0dce 0x5fc0bb823105d6 0x19620ddc3db104e 0xa0e0fd86d304b2) (w 0x149429085390705 0x193c0a9867887b7 0x29fc3ca46e78d7a 0x6ee0dd830a8e73)) (q (w 0x21aa413c3d1087d 0x13aa42bc1c10a76 0x122a275c1cb0a7e 0xad2245c53b041a) (w 0x1482435c1190186 0x10c44b548738a76 0xf761ee86009147 0x1ce632e8b130e71))) (q (q (w 0xf72453c24f0a59 0x6942f243dd87ae 0xcfe431833e8bcb 0x1f92329c6530f71) (w 0x194c3d847398e72 0x207c2de87390b36 0x11a45868aa10a52 0xcfc29c8861049e)) (q (w 0x227219fc3090b82 0x215a234cb67047e 0x122e541848b04ca 0x122c2e084690611) (w 0x253a19fc33f098a 0x168c3d84469925a 0x6ec2fc448b8e86 0x4b6096873c8377)))))) (q (q (q (q (q (w 0x16763f4859d0e95 0x207c2de8aed1035 0x6ea19fc33f0376 0x2bf20ddc33f157a) (w 0xcfe07580170186 0x16f615b823b05c1 0xa2c54a46539656 0x72c15b850f0522)) (q (w 0x1d0e16989e08e73 0x17fe16085ff0d69 0xf56172820707a9 0xb9417182910329) (w 0x22760f98a6890af 0x22de3ca859b0f11 0x22f639b88050f11 0x2141c085390779))) (q (q (w 0x3340b680fc810b 0x17362e686b4917f 0x2d92463c5410781 0x16c02e835b098a) (w 0x5940ae868a919b 0x5043a341658b9a 0x1f6c19d87948283 0x215a2e6c9fb084a)) (q (w 0x239c14a48cf9236 0x235e554875091a7 0x25821fcc40307f1 0xeda201c1cf0a7a) (w 0x1fc21dbc3190636 0x12fc56f47f1897e 0x23960398a9691bb 0x149a1c2c38517c5)))) (q (q (q (w 0x1df41994527967a 0x304435c48e98f9a 0x20dc4aa48eb8d7a 0x1ba641b86e891eb) (w 0x1d6433d8b8d0d7d 0x23fe0ae87548eb3 0x1af224fc837093d 0x53c34e48ff91fe)) (q (w 0x52c35a49038d7a 0x19820a5c6950cde 0x20dc24e490982aa 0x242e1f784b8893b) (w 0x15f63ec857d0e55 0x1f62484c14f1211 0x20dc22b456f8ade 0xfbc0bd84b888af))) (q (q (w 0x21dc479876087df 0x1a7c0a786be90ef 0x1f9a0b2c1650eae 0x20dc402456f8ade) (w 0x23ce19489ee900b 0x1e4a47ac5a311e9 0x1f7a488c7970b86 0x1ed2489c7e30b86)) (q (w 0x1b1a48ac7b90b86 0x242a48bc6cb0b86 0x170c3ec490b82fe 0xf4432f47dd8fba) (w 0x27d457b491b8b86 0x2e2416d492d8612 0x57c34545a38b46 0x52e0a589090cc6))))) (q (q (q (q (w 0x57e32b81b90c81 0x1152484c8371255 0x70c5d84455906e 0x10f400841c38a7e) (w 0xb945a082149257 0x24ce55c849e925f 0x21b249ac24f1321 0x1caa49cc39d0726)) (q (w 0x2e0a4a2c7d90372 0x24d41834951906e 0x255613286d8926b 0x1afa484c3791211) (w 0x1efc3e086510c8e 0x12b418549618f56 0x128641b84a092cb 0x109222cc83708b1))) (q (q (w 0x20dc2134425906e 0x108e41b8422884f 0x108222dc83708b5 0x20dc1d54421906e) (w 0xeb641b83ac8757 0x24fa1d7c837075d 0x20dc2fc493f906e 0x25ae41b89848bf3)) (q (w 0x58a3a0c8370e81 0x20dc48c4163906e 0x13641b804c9233 0x6ea4b9c837136d) (w 0x20dc2e641bb906e 0x22f641b88bc8b9b 0x93241bc8371441 0xa4415981970056)))) (q (q (q (w 0x25ee0158b5c92ef 0x12424c2c5c90fc9 0xe1435849878b6a 0x16d420f43859716) (w 0x262e5c88712883f 0x1952070c0e10849 0x11524a7c94f053e 0x23843d0498d86ea)) (q (w 0x2ef4326471d8e3a 0x98440c881691c3 0x2af4281498f84ca 0x164c2c88447132f) (w 0xb824ccc30904ca 0x263c4cc829f1582 0x263e1848581113e 0x12ac26b89cd06a9))) (q (q (w 0x984132898f094e 0x132a4c7c1770612 0x26662a6854b0442 0x1532350c6a10d51) (w 0x266e2ca84f30b6a 0x93c4cec50f0bf1 0x93c12c899c9347 0x26ae43882ea933b)) (q (w 0x268e18289df1345 0x266404d83570759 0x1ffc3608299059e 0x1b0612b80810b6a) (w 0x112c2ca84f31481 0x197459886c10d0e 0x1e543f285810de2 0x3aa360c6c91356)))))))) (q (q (q (q (q (q (q (w 0xaec51c81bf0036 0x175401085eb03e6 0x75c17982f5111a 0x2eac18283070362) (w 0x1b040bd81750d52 0x16d437887cf0292 0x26ac3ca8bad0e5a 0x6e3f282570d92)) (q (w 0x142c21083f706f9 0x13ec3018547085a 0xeb41d783c9078a 0x17ac0df8001067a) (w 0x176c2ea860d0c42 0x75c14c82350436 0x37c5d58305060e 0xb52000c2570102))) (q (q (w 0xc1c11081d70532 0x95c2a38237060a 0x112c2ca84f30043 0x1dfc3e780010d0e) (w 0x16045d685b50de2 0x26ac3ca80810fca 0x6fe26c87a70d92 0x39c57a843d0c29)) (q (w 0x27641d181b110fa 0x21d425d83ed046e 0x974225895b142a 0x5540a786870d52) (w 0x1cb43c087d1037e 0x26ac3ca8081175a 0x6c3f282570d92 0x564360401b89b2)))) (q (q (q (w 0x1364364801b0cba 0x6fe57485928037 0x231427885190b51 0x3ac003897b0066) (w 0xadc225828b053e 0x2c440df8a450a1e 0x17e40e5853f0f02 0x8865d6872d0036)) (q (w 0x111c52280330695 0x2a9a16ac95b0386 0x25ec4bb80591696 0x2bd4111822b1112) (w 0x14fc522850f056e 0x88416a887d0396 0x26ac5d6872d0f02 0x164200dc01b0bf2))) (q (q (w 0x93c546829f169e 0x72c2878af5056e 0x16d43c087d10e72 0x1665d6872d0ec6) (w 0x1eda110cb250cb9 0x12ac4ac87e112e6 0x13cc2ca80810616 0x2cc43c0899d14fe)) (q (w 0x1643878b250cba 0x16d43f289ab0f2a 0x2eb4396801b0ec6 0x13c200dc2eb0d92) (w 0xd244ac8059898e 0x95216ac53d039e 0x95c3b1401b8036 0x2eb439685b5009a))))) (q (q (q (q (w 0x61217ac01b0f86 0x266a034c0b100d2 0x1f941ef8781133a 0x6c3e18bad0e5a) (w 0xe340f1899486fb 0x152c2a6809b093e 0x19720f1c3df02b6 0x131a1bec2eb06fa)) (q (w 0x3a45238aa7041e 0x72c4448a45056e 0x1e5404085f90a7e 0xbac5d6872d0f02) (w 0x158c2ec83328747 0x164c4ad825d10fa 0x1f4423186a9142e 0xebe00d87c30f02))) (q (q (w 0x82c1fbc1bf15e9 0xee400284e51112 0x118e2ca853d077a 0x279a285c5b71319) (w 0x974285846307ca 0x6c3c087d10b26 0x1cb401b8615075e 0xbac20e87b7175a)) (q (w 0x6c07b8aef06fa 0x5bc35440378852 0x1f0c0ae81510ec6 0x285c43e43af8036) (w 0x1e04287826304ce 0x26621f2cbad0e5a 0x76c001829907a6 0xbd411b802113c2)))) (q (q (q (w 0x1e044d183e50e1e 0xebc3f286f10f9e 0x6c3e187f50ec6 0xe2da8bad0e5a) (w 0xc03880370745 0x15ec364842906fa 0x10ac219842f0ae2 0x6c57782eb0f86)) (q (w 0xe342a5402181ee 0x174442f83d3093e 0x1f3c001807d00f2 0xbd405c86f10efe) (w 0x1343b1815d0fca 0x16d40738a450e1e 0x6c3e18bad0e5a 0x197403981e28007))) (q (q (w 0x291438782f50006 0xbac3f2802101ce 0x3dc57784330856 0x1f3c2bd8571085e) (w 0x2eb439685b50efe 0x1b24214801b0f86 0xeb2010c7a70007 0x1ce41fb40378102)) (q (w 0x24fa07bc2eb0396 0x143c546830b0292 0x16d402685f90f02 0x1cb43b1801b0f86) (w 0x76e21482eb175a 0x17e43c087d101ed 0x6c3e185b5009a 0x76c5d6872d0ec6)))))) (q (q (q (q (q (w 0xbaa07bc7e504aa 0x2eb439687810a1e 0x78e14f8aac83b7 0x88c105820f052a) (w 0x1cb40e58889056e 0x23400781db175a 0x282c1dc429585d6 0x25ec27884c70a3a)) (q (w 0xadc5238b030692 0x1e9c17580030396 0x16d43c08541052a 0x1b240ae8bad0e5a) (w 0xa5600d87c301ee 0xa7c4dd845d0b5d 0x131c00587e50a32 0x25ec0e184f10446))) (q (q (w 0x72c15b8a470066 0x1e043e882eb0a7e 0x5740ed8bad0e5a 0x6c3e180f70d92) (w 0x200a0e1c2950f2a 0x83c4448083079e 0x14fc0e58aa7098e 0x1cb43d382eb0006)) (q (w 0x1f0c07b86c9175a 0xa540e180070036 0x20c52282ea8107 0x1b22041cbad0e5a) (w 0x20c12a41c382ba 0x1c00780ea8107 0x6c0e187c283b7 0xfec210429581ee)))) (q (q (q (w 0x181c3008be10682 0x186417c434180fa 0x8cc26681fb0f6e 0x6740f081d70a8e) (w 0x17d430f86250336 0x1bc43bf87cf0682 0xf6406c89830ae2 0x1b2400184a107a6)) (q (w 0xc1c14c801b0f86 0x20c38782f5060a 0x66e2da80f7052a 0x11ac26681fb05f1) (w 0x176c2f986230a8e 0x86c2f185e10996 0x66c11b823503ae 0xf4c18383050532))) (q (q (w 0x1f3c250849d07b2 0x1f0c2da86f10efe 0x15c414a80f70036 0x20c38782f50006) (w 0xe3d388990fca 0xc120cdc5b50941 0xb3c128819d129a 0x86c1dd42338596)) (q (w 0x20c3878bad0e5a 0x66c3e142518006 0x1a405a419b8036 0xa5619a803680d3) (w 0x176c301845f0939 0x1449483d48597 0x1f4416582cf0d0e 0x16d4378877f0f9e))))) (q (q (q (q (w 0x20c07b801b0f86 0x18543db8bad0e5a 0xae40d181cf0522 0xa641288b6d0576) (w 0x1c3c17a80030fa2 0xf4c1ec83c30106 0x66c1e687950a7a 0x1cb43f2801b0f86)) (q (w 0x1c3c07b89e1175a 0x21f20cdc7e50106 0x1cb442c82b911ce 0xeea128c003175a) (w 0x9444e387e103f6 0xbd40018bad0e5a 0x1f943a480830e1e 0x16d424e845d0336))) (q (q (w 0x16d44ef801b0f86 0x20c38787e501ee 0x3dc0e182eb0042 0x2f94001c01b0f86) (w 0x862e48be48037 0x1aa2041c26d10f9 0x56c0a8865d13ea 0x3de0e187630d92)) (q (w 0xc3a0cdc1570d91 0x170c5f240838106 0xb2e09b80ae84a3 0x8da053c0a7028d) (w 0x9443f441478cce 0x1d8c0ac86c884a3 0x1a82167c65d13fa 0x27f43b186c9029e)))) (q (q (q (w 0x1f0c3e882cf0f02 0x55436440f781ee 0x27f43b180f70d0e 0xb3e57685f881ef) (w 0x162a17ac52f0a49 0x35217cc35b1362 0x50c209829d01f2 0xb941718053028a)) (q (w 0x2e6a07cc117001e 0x24c429243418102 0x14a41ba85090fc2 0xeac2a58003043a) (w 0x1d0456a8be486fb 0x24f21c6c0030f4e 0x248425d43a38822 0x10ac3d343af82f6))) (q (q (w 0xf3e1ad8be48777 0x1e9c218895b0fd1 0xdfc17a43e58852 0x1f441d1833285eb) (w 0x843e143f78f02 0x172430c86c88043 0x26a43db86a90fca 0xca43c087d10852)) (q (w 0x1a1c0cd849c87f7 0x16b422e83fb1386 0x17243c087d10852 0x1d8c16184f687f7) (w 0x6c450283090d92 0xd9c1b18a530772 0x270c1fb86870f4e 0x1cb43c087d10a5e))))))) (q (q (q (q (q (q (w 0xd9c1fd87e486cf 0x1f942e4838c86cf 0x1f0c4e186870336 0xe363e8878111f2) (w 0x12721fbc5c90e81 0x10a42d6845d0b92 0x1edc1c6852f0fca 0x56c546850e87f7)) (q (w 0x1a1c364800502ba 0xd9c1fd80f70336 0xe341bf87810932 0x267c3e1415b8f6e) (w 0x1d04343415b82b6 0x1f0c00180050f4e 0xefc044865c86cf 0x172424f83c307be))) (q (q (w 0xd1c07b85390f86 0x45430a87e50113 0x1f444d4847708ba 0x1f6a08ac2110f02) (w 0xa3c43e83e51192 0x217a1c6c70f05c6 0x1e403e85d10776 0xf4c05c872d071a)) (q (w 0x127424f819510ae 0x4543f285c90112 0x1174378877f0f9e 0xd4423b87c303e6) (w 0x8243c087d11352 0x3dc106870f0422 0x66c1fb87e48113 0x22400287a70d0e)))) (q (q (q (w 0x1f0c3db8003041a 0x25dc15d408988ee 0x14ec10681c1056e 0x1f4459582e08173) (w 0x24e431e8382822b 0x271c08f89b310da 0x2e20cdc5bf0a62 0x1e0408a81c10bd2)) (q (w 0xed4444438d841a 0x47c0cd886d098a 0xd6c1c6820d0a62 0x16cc1b3438d8b16) (w 0x1264002868702d2 0x1c3c2d9816315aa 0x17320b1c7b7071a 0x37c2488bab17b6))) (q (q (w 0xcd406c842482d3 0x114589837316da 0xebc2d288410b1e 0x1f440b486871242) (w 0x1e542df80030f02 0x13cc3d386c9092a 0x1fa42c18306876b 0x1f441d785a50b1e)) (q (w 0xeee21484f30f02 0x10b418386010465 0xf241da83bb0d0e 0x151c1e18b31078a) (w 0x1dfc3e78bf30a96 0x1edc2c585b30de2 0x2043d3852f0a62 0x1f0c36484950f2a))))) (q (q (q (q (w 0x14a41ad87e502c6 0x1fa2119c38d0e1e 0x10a42d9843714be 0xed452e8168876b) (w 0x1c3c2df85b30006 0x1a1c4dc8795071a 0x1edc119876310fe 0x1f0c3d386c9092a)) (q (w 0x5a629487e502c6 0x21f451784c30425 0x16ac1f6803d01a2 0x1a1c32e8477075e) (w 0x53c0aa81590d52 0x5a40a4830b0ec6 0x14bc0b187c30d92 0x162c3db835b0a62))) (q (q (w 0x21020b1c7810fa2 0x13120b4c4a3143e 0x2cf4292421384ba 0x5a443e82090467) (w 0x1f4455085ad08ee 0xd6c2c58bd10f02 0x65a1dac1630f02 0x2d7a1ddc485011a)) (q (w 0x2a8c1d543c58522 0xf4e22889568793 0xefc1dc85390605 0x2f921fdc4af07cb) (w 0x1584213441d8b36 0x27c2210c5bf0562 0x123435a442b850a 0x109c4ad88d6885f)))) (q (q (q (w 0x1d4c1ff84950b6a 0x37c3b181870eaa 0x1d4a218c6b50ea6 0x10a4228c7550fda) (w 0x1d4c35a80df0862 0x5ec53a86448863 0x14bc28f83910976 0xccc56f84bf0ebe)) (q (w 0x14043b184c51082 0x1d7446b89a109e6 0x112c4ad85950ec2 0x1d6c2df84310cde) (w 0x12543a886b50e9e 0x235c46e4431830e 0x2e842fc445f8eba 0x10c6218887688c7))) (q (q (w 0x112c33780df08a1 0x1ad4214887708a3 0x117a235c1870ea6 0x1d7c4f4876309fa) (w 0x285c36b85310a66 0x61c3a7875b092a 0x21dc23584f30862 0x10c42d285928863)) (q (w 0x2b7a218c87708d6 0x1d8c262805f11fa 0x11cc27e875d11ae 0x1d3c3ad85bf1082) (w 0x10c42798187092a 0x10c621885ad10ee 0x21dc2ca842908a1 0x10c40c387530d6a)))))) (q (q (q (q (q (w 0x1e9454e87e48863 0x16cc0ef82790f6a 0x156c21885cb0b6a 0x61c23b85ad0b56) (w 0x11461bc8ad283bf 0x1e4c4e387df0fca 0x172c24a85b30472 0x77c01184770862)) (q (w 0x1ed43a38113030e 0x77c21885cb0d8e 0x16d42d9855283bf 0x1f6427f895e88bf) (w 0x131c194845f097e 0x1df40d185350fbe 0x117e3d287e507fe 0x14bc47c8a1f11d1))) (q (q (w 0x1ed43be856308be 0x16ac2ad81df10ee 0x172c24a85bf0b5a 0x61c23b88510862) (w 0x16ac2b287e683bf 0x171c0c3847703be 0x116a0efc4310b96 0x27ec3f2446b86f2)) (q (w 0x10a4225868501be 0x1e943da86c70b26 0x14cc22f82388987 0x11ac3ef445f8a5e) (w 0x23e450f82390a62 0x1f941ff845f11d2 0x130c2ad85650ac6 0x1f343da85bf0b66)))) (q (q (q (w 0x1e9424a87930efa 0x12f428f87de88bf 0x116c2a9837506f2 0x1f941ff85b50b66) (w 0x128c2c944c38ab6 0x1e9422f84c30b4e 0x304c43b87b50f26 0x12542df81df0d8e)) (q (w 0x77e21885cb030e 0xe0a20fc3ff083d 0x8dc2fc43838726 0x1efc5cb86be8863) (w 0x24a408c445f8ca2 0x172c47444c39472 0x27a2265c187109e 0x132c198832708de))) (q (q (w 0xe940c383e707c6 0x172c3b1433190ee 0xffc3da43e78fca 0x2a942e584cd8f4a) (w 0x12fc4d285528a13 0x16cc3af875d0a17 0x142c3ec450f8b6a 0x142428785cb0fbe)) (q (w 0x21dc1f385b50b66 0xedc53886f28a17 0x11cc285853d09ae 0x77c19881870966) (w 0xcc60c3899f10ee 0x135e11c85cb0dad 0x109a22dc10f08b5 0x111c0c3450b870a))))) (q (q (q (q (w 0x132a287c33110ee 0xf8e0c383a507c6 0x172c3ad874f0665 0x16d413a44cb91d2) (w 0x1c5427c82ba84eb 0x25a42c884f304ea 0x12fc4c9875d10ee 0x4743af83e707fe)) (q (w 0x16cc4a589670eba 0xcbc21483a50b6a 0x132c19281df07c6 0x1d543a9850f0882) (w 0x21dc19881870b96 0x1b1a08ec18710e2 0x1ed434283e7091a 0x61c225811d0f4a))) (q (q (w 0x476198842910ee 0xf9c1ff84bf1485 0x21dc220818684eb 0x143c198837f0996) (w 0x10bc1f3432f823a 0x10a40c3844b0cde 0x21dc19887550ea6 0x1f6413a87de86ff)) (q (w 0x23e41ca87a50f6a 0x16d42d989e5065e 0x172c08e831b0a1e 0x1f3443b833106fe) (w 0x4760c3837f0b96 0x9d635385cb0d29 0xcbe3aa85cb0f69 0xcc636385cb0d69)))) (q (q (q (w 0x47608e8871030d 0xdfe34285cb0cdd 0xf9a1f1cbd30ea5 0x16cc217c4570a12) (w 0x1f62265c32f08ba 0xcc227cc75d0b96 0xf8c225837f01be 0xffc211818710ee)) (q (w 0xf9c1f184290b6a 0x142606f842286ff 0x1e4a1bfc37f065d 0x143e08e87510b96) (w 0x5d623b81750969 0xeaa1f3c9fb07cd 0xcf419b842306ee 0xcf603a85b512e2))) (q (q (w 0x1b5c32389c70ebd 0x13e412e895b1082 0x61c1e88075087e 0x285c3b0874f0eb6) (w 0xf9c1bf80df0cde 0xfbc420437790ee 0x19bc1bb864504b6 0xdfc0ef83e701be)) (q (w 0xdde3a7875b030e 0x5d413a810f0995 0x5d60ef837f030e 0x12cc1f3c9a107d9) (w 0x1d3c0ba84cb90ee 0x77c1bf81870eb6 0x271c50b84d682eb 0x29d43af88d712b6))))))))) (q (q (q (q (q (q (q (q (w 0x1d8443b811d0c8e 0x4761bf81750c8a 0x43c53a841b08ad 0x47422e847704ea) (w 0x16cc1bb81750c8a 0x17e208ec761030e 0x4741f14175846a 0x9d603a83aa823b)) (q (w 0x476198811d065d 0x172c1bc89590fbd 0xdde0ef832f023a 0xeaa1f1c1df1579) (w 0xddc1f185f900ee 0xcec27c84b30786 0xdfc08e85cb0cb6 0x21dc1f3818703be))) (q (q (w 0x4742e587cd0efa 0x61c0ef837f0966 0x77c1bf84ca86ef 0x1dc16743e3830e) (w 0x196c1d483ad0fbe 0x1f343be837707c6 0x12cc1e1811d0b96 0xcbc0c381df06fe)) (q (w 0x1de08e85cb0f4a 0x16cc1988c13085d 0xcbc08e85cb08ba 0x1de0c3807708ee) (w 0xb8208ec5630b2d 0x61e2da85b31312 0x117425983c30755 0x143a0efc3790926)))) (q (q (q (w 0x206c5f2407780ee 0xcbe2cc8be4859f 0x1e22198c07717c9 0x5544be4377883a) (w 0xea60e085a086ff 0xd864af836109d1 0x2db21d6c495116d 0xeb45f240e781ce)) (q (w 0xeb624a89110e9a 0xf8e42080451369 0x271c4d9805d0705 0x9321f3c5bf0b76) (w 0x6c40f984bd033e 0xa1415882dd0ab2 0x1e2408985bf07fe 0x125435c878701ca))) (q (q (w 0x2dac142871a8837 0x15dc25e855904f2 0x10be3c3879507fe 0xcc15d841b0e35) (w 0x16fc21784f1154e 0x15dc39b88b90f12 0x106e24a87870f2a 0x1c6c217c0e510a5)) (q (w 0x1cdc20d81b10396 0x1e1c3ca85770d72 0x15dc217441b892a 0x132e1848076885f) (w 0x285c52444d797ca 0xc2c18484ab0482 0x1dc24a878d0b7e 0x15dc45c83ad17ca))))) (q (q (q (q (w 0x140a274c4950f0e 0x6fc27cc591088e 0xadc2f28af5053e 0x13e627c85928a1f) (w 0x1e1c3c4859f0e6d 0x38c2c9451d892a 0x1e1c1d6851d0ab6 0x1c6c07284950f12)) (q (w 0xeb435c87870a1e 0x12543ca841b09d2 0x1c6c5ba842e81c7 0x10be4a784f88837) (w 0x16e4255830f0661 0x10bc0d28af503ca 0x1cdc45c83ad0836 0x1e1c3ca85770d72))) (q (q (w 0x106e24a80e3110a 0x1e1c3ca85771179 0xecc2d6442f892a 0xc2c184817f094e) (w 0x38c42c842f00ee 0x247418540e38836 0x1474217855b00ee 0x1e541d680e30e36)) (q (w 0x292412540e3892a 0x25bc2ca441b8b7e 0x27ec06f8674885f 0x1e54255c4290896) (w 0x1ae43c387890b2a 0x1da274c3ad092a 0x143e5f284f98616 0x21044f489dd0cfd)))) (q (q (q (w 0x1e343b384fd09fe 0x147627483ad092a 0x159428e89470f1d 0x15dc2cd83ad0ab6) (w 0x1e243c3879507fe 0x164a28ec4950f22 0x1ae428e84ab8956 0x1e1c3ca8789075a)) (q (w 0x286c47c451d892a 0x1d4228fc5930946 0x19fc0f683091232 0x1d9c08f851f0aca) (w 0x15dc28e84950f1a 0x1e243ca859b0f0e 0x13a424a879301c6 0x12ac35c40e3875a))) (q (q (w 0x1e1c3ca8789075a 0x15dc2cd8993092a 0x1e243c3879507fe 0x38e07184bd092a) (w 0x16b21d6c93b05c5 0xeb44348b2316a6 0x129c28743ad85c6 0x1edc2d685770957)) (q (w 0x8ac26b450f8f32 0x1e643db85770a1e 0x147624487e48a1f 0xc2c25388490b59) (w 0x1dc10c88ea8aa7 0x9544ff82ea8ac3 0x46400988410662 0x16ac17284a308ee)))))) (q (q (q (q (q (w 0x21022b8c1ab1062 0xbac2bb876b138a 0x15ac5f284a30006 0x15c40d5807708de) (w 0xeb60d483ad0522 0x27142b8c2eb17c9 0xc8c195856b11f2 0x160e0d581a900ee)) (q (w 0x27a42c7c25517c9 0x169e2d681ab0a66 0x169c3b58b730f01 0x143c2d580770ab6) (w 0x249c4e9450f8aa6 0x16be2d5820d0b4f 0x2bc459d86530611 0x14a443641ad835a))) (q (q (w 0xa6e14d87528b73 0x2cc2e3c05705c9 0x28541d745cb80ca 0x2cc05a83a1008a) (w 0x17365ef879a8167 0x3fa14dc9fd0535 0x1dac57e813d013a 0x1a6c4fe80230292)) (q (w 0x159c490409d8536 0x27404945d18946 0x55433b8833019a 0x1d4c35d829b0d36) (w 0x11d42b3409d93fa 0x11457e80fe88eb 0x2940834567942a 0x4f42b380a5875e)))) (q (q (q (w 0x1dac3cf85d10046 0x20cc06684751746 0x1d4c35d81550cee 0x52414d869b13fa) (w 0x1e7c3b580a48acf 0x3fa052c0cd08ea 0x29450a804509c6 0x20cc06685d10046)) (q (w 0xa6c34d81550cee 0x2e8c3b5879f0292 0x2964fe87530d76 0x29409f84a51769) (w 0x2b42e8809d0ace 0x1e7c3b58833019a 0xa6c34d80230292 0x55433b8ba3092a))) (q (q (w 0x2764fe87530d76 0x2854052c045020d 0x1e7c3b585d1027e 0x1940aa86770292) (w 0x1aec5d1829b0d36 0x2ba066c9fd0ea6 0x1b7c2e581eb0b8e 0x33406880cf07da)) (q (w 0x1dac04e8065087a 0x1a6c01181490f3e 0x1aec0aa86770536 0x1c7204ec9fd0ea6) (w 0x33637d8b0309de 0x2e8c2df84bb0896 0x93c016802f00e2 0x2bc0438701016e))))) (q (q (q (q (w 0x19dc06883ed007e 0x27f43a986bb02aa 0x1e7c3b5829b0d36 0x412067c09d0292) (w 0x2bc01580cf1766 0xfb404e803f0292 0x1aec0aa867701a2 0xa6c34d89fd0ea6)) (q (w 0xeba067c79f0ed6 0xfb4067806b0276 0x1a6c3cf876b01a2 0x1aec0aa86770536) (w 0x41a067c9fd0ea6 0x27401f80cf0ba2 0x1aec5d181550cee 0x1d4c0a4879f0ed6))) (q (q (w 0x27614d869b13fa 0x2e8c0a484a9020d 0x1aec0aa8677007e 0x1a6c04e82e70ea6) (w 0x33e4fe80230536 0x1ac057802b01f9 0x1e7c3b580cf075e 0x55433b803f0292)) (q (w 0x27417387530d76 0x27f4011829b0d36 0x3fc01580ae80d7 0x1ac5d984a5026e) (w 0x19dc01f8ba30292 0xb9c3a986bb02aa 0x8c14d869b013a 0x334380406b93fa)))) (q (q (q (w 0xbc016824f0896 0x2dc25d8071010e 0x4cc09a83ed015e 0x19dc01f806b01a2) (w 0x1aec5d181550b7e 0x1e7c3b5809d05ce 0x27f43a980230292 0x1d4c2e6829b0d36)) (q (w 0x5bc3a9402f93fa 0xbc32686bb02b2 0x1a6c0a686ba80d7 0x1ae017864d00d6) (w 0x1ac33b81530d75 0x20d2035c02f0c9a 0x9ba043c02b05fe 0x127a04ec1a50352))) (q (q (w 0x9844c840cd87be 0x1422740cf8406 0x3fe2038be481a3 0xdfa082c17d0009) (w 0x10743cc410784ae 0x1e6c3d385c9080e 0x101c5068be48267 0x2c9409941358f32)) (q (w 0x2bdc49889d28267 0x193447082590612 0x4ce09983010e02 0x4cc09ac0770269) (w 0x4ee07184b28267 0x7404d83c307a2 0x11241f7401d8852 0x24d209fc25b1082))))))) (q (q (q (q (q (q (w 0x274a0a6c20d0a76 0xf8c5eb41538352 0x5ec50b85930ac6 0x7360e6848484b7) (w 0xf7c0668a910a95 0x1e8c2cc80fe8537 0x1ea44c7830a81ff 0x4cc2e485c30f36)) (q (w 0x1e9c09a80ff0602 0x296445283b881ff 0x139c57684a7092e 0x1dac4c882690762) (w 0x14ec512830b0262 0x2d942d48517041a 0x4c451c80d7167a 0xbfe106830b144a))) (q (q (w 0x4c417f84c50a4d 0x274c185829f11ce 0x83429d8a2505c2 0xc04099813501fe) (w 0x4ce4e1859681ff 0x1e9209ac1050b81 0x114439440ff81fe 0xbfe396871f0e36)) (q (w 0x12bc42084ad06e5 0x1ed460984588603 0x2d443f2437388ba 0x1f9c3da87a501be) (w 0x1dc363817d0d0a 0x4a21bfc7c109f2 0x12421d7c0cb0812 0x4ea1a9c35906a6)))) (q (q (q (w 0x1df41c383c711f2 0xeba09dc3c30f9a 0x10b40788423012e 0xd4c09d86010196) (w 0x173c1b987a501be 0x16d42d987cb0ef6 0x1a9c0bf865b05fa 0x16040be868502ee)) (q (w 0x13e4363814906fe 0x1b1c60987c100ee 0x1f0403b84f902ee 0x10b419085e6812f) (w 0xbf43e5877b130e 0x16043d286c700ee 0x5fc32d83cb074e 0xe241bf817d0d0a))) (q (q (w 0x1f0403b84f9012e 0xf8430485ce81e3 0x1dc17e85b506a6 0x5f434280f10f4a) (w 0x25c1c4837f0b02 0x1f0403b84f90d8e 0x3c61bc8274812f 0x12fc2ac83ff0f49)) (q (w 0x23345b287b50fbe 0x1f9444084c500ba 0x28e4170861704f2 0x1df446781cb0fb2) (w 0xaa45f2405d8392 0x272c03b856f0277 0x80c11d838f0612 0x7043e6805d041a))))) (q (q (q (q (w 0x2cd45b0405d8396 0xaa602e82ba84eb 0xacc126805512ed 0x91454a83308643) (w 0xb843e6877d00aa 0x25ec30b435385ca 0xaa429d820d078a 0xd6403b813a86b3)) (q (w 0x4ee3f287a50aee 0x291c30b8275056d 0x2caa13ac2a90efa 0x9d401882b71676) (w 0x4ec15487cd15e2 0x3c44083528277 0x1f943ef85990416 0x4ec2f48aed157a))) (q (q (w 0x17602e82b70516 0xcc209dc9030ea9 0xb043ab427584aa 0xb0644d8be48553) (w 0x27c42c4854f0845 0xd4e21b80dd0ae6 0x6b45788b3b0321 0x2bcc247801886b3)) (q (w 0x7042f443738b7e 0x15543ba865e870f 0x166425f830705a6 0x19640aa865705d6) (w 0x2e431a88870c72 0x64006880f0066 0xdcc12781ed070e 0xaec13c82910cba)))) (q (q (q (w 0x7043228077056e 0x10dc070401986b2 0xe041078b6481c3 0xdce1c88396841f) (w 0x11b21c3c2570a95 0x1af21c4c87d0b36 0x28fa1cbc64f0fe6 0x166c60f43a7809a)) (q (w 0x11c411043af916e 0x22d21e2c52503e6 0x2c941e3c65d1662 0xd6c2d983c50a52) (w 0x86c0eb8710878b 0xc1c11a823705e6 0xf142708bf3060a 0xb5c2d9837506f6))) (q (q (w 0x1bc41ad85070b16 0x1aa445b80810f9e 0x30721bdc59b08ee 0x17542f682010092) (w 0xc1c179821b03ae 0xb5c2d98237060a 0x1bc41ad85070b16 0x53c5f981f30f9e)) (q (w 0x1852100c59b0d52 0xefc04283471472 0x38c45b83ed0a72 0x1c403980810cba) (w 0x11bc0f9835b0b16 0x8043e887811082 0x1b22042c59b08ee 0x284430842018102)))))) (q (q (q (q (q (w 0x216042823485e7 0x1f441ad83a313d5 0x1f4442084b30f02 0x3dc3a143a38f02) (w 0x112430884470fd2 0x53438743c58fca 0x1fa430882d3078a 0xd6c2d984470892)) (q (w 0x53607b87810b16 0x16e2169caed0e1d 0x2cc43b9854b06ea 0xd6c2c585b304be) (w 0xe8a12fc65d116e 0xdec1d5414d829a 0x25944858b3115aa 0x22dc10080f70f6e))) (q (q (w 0x1f943e887811082 0x2fcc04286c886f7 0x22dc100837b09c2 0x25041ad42018f6e) (w 0xe8e4a088b686f7 0x534259837b0401 0x2041be414d89c2 0x2fcc45b86c90b66)) (q (w 0x5341bd83c30fca 0xdf6592814d89c2 0x8d40f984c305c9 0xf161ad85390b16) (w 0xc2c56a807302ee 0x1f941be865d04b2 0x2cc42a543cb829a 0xdf432e82590796)))) (q (q (q (w 0xdf63f285b30a52 0xdf42d689410401 0x12bc185420186b6 0xdf6100814d0b5a) (w 0xc2c0bf88b50cb9 0x8041e1837d0a52 0x5362d9814d0fca 0x14ec12481e50761)) (q (w 0x5341694201841a 0x96c3f4414d86b6 0x83412f8935058a 0x128c2df858b0b66) (w 0xd6c3e887810fca 0x53c1da872d092a 0x53456a84770d52 0x20412b808484bf))) (q (q (w 0x97c1618610810b 0x214387820d126a 0x16cc1da814f0e5a 0x22dc2df87b70b16) (w 0x1f9423b86a915aa 0x53424a835b0f02 0x53e18584e0810b 0x2160a684a7010a)) (q (w 0x16bc0bf83c70bf1 0x14a40b187e50616 0x53424a85b30b5a 0x58e2c5835b010a) (w 0x7cc12fc5a70b55 0x2142c582d3846a 0x125445b8081076a 0x13845f9814d15aa))))) (q (q (q (q (w 0x16bc387416382c6 0x53404283b502c6 0x2efa042c35b0b16 0x162c1ad853b0f02) (w 0x2e605c89d2829b 0xf7c13d86a905f2 0x21f413387e50cba 0x1f0c3db87810b66)) (q (w 0x162c1ad820d010a 0x1cb20a6c14d146a 0x4545df87e9178a 0x5340d281a9139a) (w 0x83429d87810b66 0x1f0c0ae858b06b6 0x271c1c44115810a 0x45608a86c8829b))) (q (q (w 0x16cc294854b0fc9 0x4541b3837a82c7 0x1b240ae87b70b66 0xf3445b80850f86) (w 0x57604287c30fca 0x17e45f981630b59 0x1e9a08ac15d022a 0x5e456a86110e82)) (q (w 0x16cc2a583df0cba 0x2143e187b70b6e 0x5243f285ad0a52 0x26e408a84e10616) (w 0x170208ac11509c2 0x16cc5df8ad506ce 0x14e43db87810b16 0x1f0c3f283cd116e)))) (q (q (q (w 0x93c0aec35b010a 0x2143e185b3093e 0x127a0b1c11508ba 0x117404287c30b66) (w 0xd9c56a427b822a 0x57424f42f98b66 0x117404287c30b66 0x2cf41de415d822a)) (q (w 0x22dc051853905f2 0xf7c1e6865d151a 0x9ec09887e50786 0x1f0c3db835b0616) (w 0xb940ae8115010a 0x1972051c58b09c2 0xe3c3f2826d019a 0x57408a845d0fa2))) (q (q (w 0x162c1ad80a30412 0x138404287c30b66 0x5e4456861086f7 0x2b642ad830b0fd2) (w 0x13439685b70b52 0xd6c051820d0bf2 0x2143e185b30b16 0x2b521bec37b09c2)) (q (w 0xef403883c50112 0xf0c1e688b705f2 0xdf428d851504f6 0x2143e187b704e2) (w 0x8240ae8163022a 0xd6c051820d0bf2 0x1f941bd81a50b16 0xebc1b389408113)))))))) (q (q (q (q (q (q (w 0x1edc1ad85b315aa 0x45422e80850f86 0x1cb41c68aec8147 0x58c2d98307058a) (w 0xd6c05187e90112 0xe0c0e686148113 0x21cc436863d098a 0x285a0b1c20d0a76)) (q (w 0xe241d8896902b6 0x197445b82670116 0x169413d83df079a 0x28e43f281630a62) (w 0x8c41068089144a 0x1f0c1ad858b0146 0x2260ae8115010a 0x52418581c309c1))) (q (q (w 0x21604287c30112 0x97a044c2fd11fd 0x193c5df82e11686 0x2b54481815908ee) (w 0x2243d5883f0336 0x2142cd876f0f5e 0x162c1ad820d0a76 0x56435e40898292)) (q (w 0x23fc09f87aa8117 0xbf4044808b0c9e 0x2142cd876f0f5e 0x1eaa044c149029e) (w 0x239c43f845d019a 0x1ed41348a950c9e 0x16cc1708bbf1472 0x83429d876f0f5e)))) (q (q (q (w 0x16cc22e80cc8117 0x79419082ba8147 0x271c2d58277147e 0x22404580a3022b) (w 0x83451c82e1144a 0xd6c29d8bbf0f6a 0x2142cd858b0ede 0x4545df40a3812a)) (q (w 0x28e41708a250a76 0x84c4394115841a 0x8342d289270ad6 0x274c1908102829f) (w 0x14c413b81a503d6 0x248444a814f0b52 0x11dc239846f1082 0x25405187ab022a))) (q (q (w 0x2894044808b0f5e 0x14ec5df820d05c2 0x2142cd876f06b6 0x2484052408b8b16) (w 0x2b52051c17b1082 0x20e409b80fd010e 0x16cc479804502da 0x1eac22e858b05ae)) (q (w 0x3b2043c0850b36 0x2cac51c8103063e 0x21c199840f1352 0x224512829d0146) (w 0xe2447389390f5e 0x22c327826704c6 0x166c3b7853b177e 0xd6c10682e1010a))))) (q (q (q (q (w 0xfc0c540a58b16 0xccc20780a50152 0xa7449c80a3010e 0x98c1c48b2b11ce) (w 0x28e4045864f04ce 0x1ebc5df8a2505c2 0x224106853b0ede 0x162c1ad80850b36)) (q (w 0x1dbc1278bbe807f 0xd6c29d80850b36 0x15405c40878b16 0x1dbc0d28201144a) (w 0xd6c10680850b36 0xf9c55e40898b16 0x25f4262871f1656 0x121c04786e71586))) (q (q (w 0x16cc12080550dc6 0x21c01f86110f5e 0x166c3b7853b177e 0x28e41708a25010a) (w 0x162c1ad820d0112 0x72c2628ab4810f 0xaaa045c53b1656 0x6c4045871f0586)) (q (w 0xb8413c80870762 0x166c3d785b70112 0x162c1ad820d010a 0x60a043c03f0c22) (w 0x239c0988269162e 0x28e454a830b05ca 0x14ec5df82e10f5e 0x21c270820d0ede)))) (q (q (q (w 0x166c1ad858b007e 0x31c06b403f810a 0x2260268afe810f 0x22e038803f02e9) (w 0x162c04382e503e6 0xfc4a985f88147 0xe9c2d540a58b16 0xc2c0bb81310f56)) (q (w 0x16cc05180a5018e 0xfc2fc80850b36 0xb82051c9b900e2 0x1c401f85f91052) (w 0x1eaa051c0a30b16 0x27840a488ff108a 0x24c47183a50c22 0xfc2fc85b715aa))) (q (q (w 0x166c38f80a309c2 0x2c0c37140a5810a 0x2142cd82e500aa 0x652054c58b0522) (w 0xa443b782111606 0xd6c042859b0152 0x25f430840a98b16 0x193c41b87aa8173)) (q (w 0xb9206bc16d02e2 0x40c21480d7010e 0x16cc4be861101fa 0x2142cd871f0b16) (w 0x2a4149829d15aa 0x138412b80250056 0x9601f85f90146 0x5240aa80fd0c21)))))) (q (q (q (q (w 0x35e16188e2810f 0x3f4080836f11ed 0x9458d86e281db 0x1ebc2c580ed0292) (w 0x2b5406b86110ede 0xa7413c85b70e3e 0x1384042859b0f6a 0x14bc14988e70146)) (q (w 0xd6c0548a3f0b52 0x402012c0a90872 0x292050c1030142 0x270c3da87b9058a) (w 0x24404982f50142 0x2400780c50182 0x2b5406b8611004a 0x1dbc3d7835b0b6e))) (q (q (w 0x9e405184e1007e 0x2142cd80a90e3e 0x17e453487b4804b 0x166c01281f3007e) (w 0x1c405184e1010a 0x94594808a804b 0x17e405184e104ae 0x166c3da858b007e)) (q (w 0x95c3024025810a 0x28641f87aa8117 0x28e22184491425 0xdd42928529151d) (w 0x166c1ad85b30756 0x16cc40940a5810a 0x55c55d849c8153 0xd4c3cc40d78b66)))) (q (w 0x2142cd85b30592 0x5e41cb40ed95aa 0xfc2fc80ed0c22 0xc2c184824f03e6) (w 0x3b6042859b0e3e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,784727521906925493936798759194155609304510331978695041049),(1,974962),(2,123160269013145),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,67404514350054094280982544),(13,8590934130),(14,359375568468302382328865543746594619400206),(16,1008873394660065393),(17,12886425686),(18,1171579),(23,9731489825),(27,360331405596942367),(30,1103488573884522677),(31,1433723),(38,869295341987176495),(39,584376614952234360226876350603),(44,1071985369678397606),(46,102816619552880),(47,8781713157805590560972),(51,136905574056088),(52,4543774792309250267780996622565512),(53,704545),(59,1572993),(65,7121253954953552207986),(66,1007730),(67,45340179084351585728602143),(68,3914948289540224200449944313405487),(69,6899883986427813683214),(75,70926016970833),(78,105565264421038),(80,68916409543866677621162074),(81,8670996659068152070297),(82,6272446971801181224974),(83,66498631615052520713519249),(84,4538407984628328947744),(86,6899861494274374975636),(89,322625571402986735983021675814746875633806),(92,45943904065817270269902880),(95,134700644655253),(102,4722875442960026304529),(103,8781523983528879317165),(104,8265145767050023076014),(107,614064203205029914138584014873),(112,4464643538427195088921),(113,15101321294),(115,69823878640316193571020947),(118,869294795117256825),(119,75264192429558412059443353),(120,3948013103325701726225),(123,14899101729),(124,990911227583766667),(125,873798942822842502),(127,1491030),(130,1004408831453962393),(131,38689795484593007452479513),(141,12483526811),(142,136904768684245),(143,1058470172212813997),(150,123157785567328),(151,1026919682966642856),(153,75264635327079107953967257),(154,1071962825864519833),(157,105563585986593),(159,8412728729586524954769),(160,12483256432),(163,2028404386284037923464872620023822),(165,105563586494497),(166,1058466870792093819),(169,102816552427690),(175,8486322008206566809616),(176,7986896926),(178,123158188490785),(179,810742502202245148),(180,75264044999740804218503337),(181,123158188392481),(183,12953297049),(195,6899847966430310850642),(199,2028404386284037923462673126735878),(200,810742502202146832),(201,2332724720236450689190755142156294),(203,873796743799586950),(204,124804368777350),(206,14905419600110310195234),(207,8523413698178970861711),(208,873797843311214726),(214,869297544702107823),(215,107214464712872),(218,2089335797133173826439968242941962),(221,1117014766332076160),(222,71032620078056829302931594),(223,1121515066753458342),(232,71939609680754869359984774),(233,1035923583082487942),(234,1035927981531652230),(236,8670969628123868012742),(237,10201784459),(239,557140121030885110659537911822),(241,128655008620716),(243,9150639005139001606187),(254,2170465435547780508135207559380998),(255,2150183021712667094620374800023562),(256,1058448728514699406),(263,1058470171138973835),(266,1053937981860438154),(267,1053944578930204810),(268,974878),(270,576527830432210975),(271,1053941280395296874),(272,123708011069456),(274,1026921332435419304),(281,1062978717226451100),(284,98967590600816),(296,1116959785716957297),(297,819754099772031030),(298,2031735),(301,616563056637845128114630500497),(302,136904701452441),(303,120958829904042),(313,105564995960976),(314,16644571258),(321,70729023284802011896602667),(324,586850075887736166076705276042),(329,100067639189650),(330,896260311613825055),(333,4722875442957073514513),(336,105562780344367),(340,8265006119717513207839),(352,136354475229302),(357,547232367410423296172934414472),(358,3800470679781707800623),(359,128655343747190),(360,126456924520550),(361,8117409665621300731918),(362,1040453573606301831),(364,1116942189973676087),(371,842259452384034902),(372,83570400698457),(373,1884279),(374,10469957660),(377,45943719553340536900673568),(383,70729761325736383285215258),(384,574473095302164718967770587272),(385,128657693171867),(392,1058448728984551597),(393,2028466290842674116885172300431366),(394,648567827518971919),(395,119310837670039),(399,10470252679),(407,70376663965803),(408,12885901430),(412,15637946537),(414,175602318527068736271817242003670432923665),(415,842269347787497606),(416,355825057190502431),(417,15053002578592818323462),(421,113263121064070),(422,1035941177416278150),(423,4665506392969185958954794556178566),(426,8412557569709464420508),(428,7121285486199264378896),(429,1917051),(431,102816082665619),(432,71939646596776409890930882),(436,16711819465),(437,63174011941252126548869255),(441,7564079388915934544008),(443,927811899902287950),(447,136348099805280),(449,121509860958346),(450,12215058455),(451,4722875449006535221295),(452,98967590600827),(459,648567827586211882),(460,1062974870412394690),(463,8154384215269987958920),(465,129207515439182),(468,8228121655819296432297),(470,557140423447190313805792256122),(472,1058448728514674830),(473,1067450430144184464),(475,1071978771065200835),(476,936862535504150670),(477,512565815771121345115649622159),(484,7084031653450363699214),(487,15704522870),(489,614089896642395531977132933272),(490,8412557571358463312011),(493,8707921672961845969034),(494,122407908650548009959440401),(498,67103537386355034053369998),(500,1121526064889864386),(504,1067481219825541326),(507,292188005004832083847026040857),(508,19109680895795185690677187267669344262),(509,557140121215802970188746547342),(510,2332724719933924086383570313297926),(513,1040455772629557383),(514,284753714274889124271362351123),(517,921064265893571236389594759218),(523,54407565547911714012545164),(525,68916999835184433292689550),(526,70376663965787),(527,4759777935007897280582),(528,4685796234743261126791292644638742),(529,531473140380483606),(530,531473140380385302),(531,531472590289027094),(533,4243142982560129671199),(535,1121523865665396929),(536,95660733153294),(541,4243192539750297198647),(543,463918595744325646),(554,549489738181656650),(555,549489738181656602),(556,549489738181591066),(557,4501415426636164358173),(559,70730425237371955458736175),(560,27203930336646697224339496),(561,6419930856246601138207),(564,1035928531555983534),(565,4501487489178541875226),(566,98967590600794),(568,508932599234945041),(575,8670969627573977489550),(576,4243233078744013488178),(577,4722803379867624931353),(578,932341341542989959),(580,522480784801194034),(581,126456320450662),(582,4243161012903637934105),(583,1004403334030155911),(584,4353827965996116467737),(585,481935743771074586),(589,589330491504476598005464105154),(590,576514084792107040),(591,576514084792041504),(592,576514084523606048),(597,1013432526536917110),(603,75264229480686291741327529),(608,125903880405126),(610,1884387),(611,1917155),(613,1441921),(614,7718436947),(616,124806650757288),(619,11812159606),(621,100617461899411),(623,3837386685927263756335),(624,12885909568),(625,12550594707),(628,127558450143310),(629,9150625516330956480680),(630,127558852591782),(635,391843957598109727),(636,1310849),(637,13282196222757367775272),(641,128108541313192),(642,869283245211238416),(644,4353827965996921774105),(645,6715299454850662285382),(647,68010305592081646332362802),(648,1071984270166507591),(649,1035937327380496551),(654,522479135533752370),(655,75264635340589908245602498),(658,129758144315562),(659,8781708649255543324828),(662,544997684567400496),(666,130307833036972),(674,869297544702034070),(681,123710024982701),(686,6863013053111030112270),(687,130304678666394),(688,128656686448670),(693,136355885252788),(695,136354877857904),(696,15436087418),(698,126457662595150),(702,126456051982448),(705,74055008405074044037472378),(707,100616455266439),(709,1523835),(711,16644046970),(718,136351925100664),(719,4280162589091381600311),(720,8228121655819296432294),(721,702611573675876402),(733,1071985917487882413),(734,842273747579052207),(745,71939757272737253393293451),(747,14942159955973048975366),(748,13758734493),(749,15089887040847405711394),(751,14499591230488700059682),(753,14794739135668052885538),(754,102266863739049),(755,14757976289297786732608),(756,1004405532986228875),(759,581027580426731570),(760,783706608773414958),(763,80273610948638),(764,1425454),(765,1360508812254935739502189928356846109486022690),(766,544983387358937113),(767,105563317608481),(768,14942313105852063088706),(770,842270990074765326),(773,797180567908302879),(775,1035908187906162790),(776,10201554968),(777,1071983720075436198),(778,80273610948722),(779,80273610948720),(780,4722803382067185049629),(781,1103511113872875695),(782,990862294349643824),(787,927820691297132582),(789,1116972981198831736),(790,1053922586415644778),(791,130307833077937),(792,4169446099150908809230),(793,414381198463688735),(797,106106026541070),(803,4169446095851568226321),(805,927820693310414895),(810,8486340044054479618216),(820,16376479921),(825,16376479925),(831,927840490828922958),(838,396364600662482975),(843,4243165518152532975642),(844,56221802931085558679855121),(854,3948067152569081397327),(870,121508115734677),(871,1026923531458674856),(872,15839535317),(873,1053944574902657067),(874,837748699420827695),(876,1026919683100868776),(877,927821796849270862),(879,98967590600790),(881,80273610948698),(882,1008886590141939808),(884,4501487489728901693519),(885,1053945129088696492),(887,4722875446808652931120),(889,71939720343210412343918790),(891,15503966415),(892,6715398548333900587023),(894,128658296463466),(899,616563056637872162360201330848),(900,123710025212097),(904,2150183023526277184971203076702218),(908,106114617548960),(914,576525630670856271),(920,69518621698681124309262435),(928,316948316947814207631476908057),(934,136353267245134),(940,123155504037921),(946,129753177890971),(953,508950193568473105),(989,1008905284121591904),(1006,136354877939814),(1013,8264925050529462878257),(1015,8781650092016033931406),(1016,4464630041924447559750),(1017,216198623455862801),(1019,9150621011627119288416),(1020,8744301688622559010863),(1021,783720353071489158),(1022,136349106495504),(1024,4722803380417380745247),(1026,70376663769147),(1027,752166015937077346),(1028,130857723322563),(1029,74962182506742967994745030),(1030,8412670175645416308881),(1031,100617059246215),(1032,941322698448764976),(1034,85769423954013),(1035,8412557569709867106472),(1036,810746350761476216),(1037,15704998011),(1038,15436030071),(1039,16644882551),(1040,1053939631262097546),(1041,16644489335),(1042,1035941169831927838),(1043,4169428079254035374094),(1045,102264246067216),(1046,4464643552723060965414),(1047,1062978716488294539),(1048,16375980203),(1049,80273610948694),(1052,707150362641645626),(1053,83573018345611),(1054,8412728726288862822560),(1056,1026944424931295426),(1057,819718358059868190),(1058,1013397887356977230),(1059,247606446115881701997610811420),(1061,14899863727),(1062,8412728724089973891266),(1064,1876188),(1066,1121527714358689959),(1067,7158178974345274146950),(1068,127006076756137),(1069,136905573671081),(1070,136354475204704),(1072,229),(1073,1053945129424298158),(1074,8412584595156257628305),(1075,106115422896301),(1076,12550815883),(1077,6752310062981303197834),(1079,12885876800),(1080,15503990991),(1082,127005875183751),(1084,15033442334),(1085,136354475286641),(1086,98967590600818),(1087,15101075609),(1089,12953428139),(1093,126450683011155),(1095,130857387450534),(1096,62264033538115550323064846),(1097,8634085096041432768608),(1099,8781708649256550097035),(1100,974951),(1101,16644833409),(1102,770177663049785358),(1103,2040037),(1104,102816619372691),(1105,4464634545523806445655),(1107,797203662082244711),(1108,8523395675534191108231),(1109,517946946456313882),(1111,1026919682631073959),(1112,12549775403),(1113,97309933518862),(1115,13825433678),(1117,97309933486094),(1119,5792966772361025167496),(1120,8191291231260732743815),(1121,4464643520832861315094),(1123,8191286724913870004366),(1125,1071985919098216587),(1128,693617570573901875),(1129,120958762770578),(1130,1802357),(1132,4722875446807511965743),(1133,8744333213818339852305),(1135,136355885293748),(1137,4353683833214512390169),(1138,6641602578033477296143),(1139,14765433011),(1140,116561924391024),(1142,16711909589),(1143,797207510372941904),(1144,100061598179351),(1145,123160135016604),(1146,414381199000559647),(1148,9187505493132019597506),(1149,806211407468380186),(1151,105559626563617),(1152,1049403591276150822),(1154,1058442130840731787),(1155,1049436031634735248),(1156,3948040130970779901969),(1158,4538335941879778246681),(1159,553991138517336086),(1160,136353267327054),(1161,136355146375274),(1162,16644055130),(1163,16644055070),(1164,67078129066049),(1165,9150233649832362909775),(1166,1121530462735163553),(1167,2028466291749516060052333485178886),(1169,3948040130970779901981),(1170,4501487493027436552234),(1171,134702725243050),(1172,8781650092566124912779),(1173,8412557569709195894923),(1174,106115020210333),(1175,8633945524040168063114),(1177,7600707147089931108384),(1179,1035925232752582790),(1183,508960090112655377),(1184,15772401871),(1185,8412728721340188074137),(1186,1035927977369919527),(1188,8781650092566125297799),(1192,67078330433633),(1194,68915892971992665942253740),(1196,15772475614),(1197,136904701575337),(1198,9187550532427431993513),(1200,1053965467771469903),(1201,71939277558301698171396231),(1204,136905574105255),(1205,414381199000559645),(1206,1998957),(1208,360331405596811281),(1210,16711917781),(1212,1013431976244936864),(1213,8781474434036232544391),(1214,4722659247085215547417),(1215,12282380423),(1216,4353868498943659786262),(1217,4722875442959758254112),(1218,8657977441),(1221,69520097636370898410143791),(1223,9187491964738937938081),(1227,1049460772391215272),(1228,174244512575622116193167329780453809127458),(1231,15772426447),(1232,16711876821),(1235,1933405),(1236,1026942224498704541),(1239,102815746990219),(1240,129205166907531),(1241,129205167038618),(1242,65289816489413132611166344),(1244,1581105),(1245,508960090381475872),(1247,508960090113040416),(1248,1121523315976560841),(1249,9187505488733100589209),(1250,136904701575369),(1251,15772385453),(1252,16712007861),(1253,16712024245),(1254,16711909557),(1256,71335294353921087464898728),(1257,102816552485034),(1258,68915893003520062491336849),(1259,355810761995796511),(1261,102816619602074),(1262,14765629613),(1264,508942495779250208),(1268,9187505490382368080066),(1269,8670996656319037505730),(1270,614090199169038882007928152262),(1272,391843957598208031),(1273,9187577533127898046572),(1274,12953297041),(1277,517963990832963606),(1280,8781695141206782566535),(1281,75260133808052635177730098),(1284,130307833110700),(1288,4169256924873861890073),(1289,8670996659067816575170),(1291,16711876789),(1292,75264044999740253590274208),(1294,564568668182813988854263464093),(1297,1058467970437398582),(1298,129205167055002),(1299,71939720181062681064751242),(1301,1058468520529338524),(1306,14765400237),(1307,8671010152272834715817),(1308,12550750355),(1310,91812442529806),(1311,134702389682322),(1314,127005875363990),(1316,71939498851661743459262606),(1317,4353836957801201844246),(1319,8634085135073625366571),(1324,134155452711068),(1328,1876088),(1329,837768498281513018),(1330,15839174835),(1334,8486511180284925698087),(1337,302093037177474016524588507191),(1338,508950193300037649),(1339,7600896307071447253050),(1340,79170139185167),(1341,113259361722383),(1343,4722875446807444717585),(1345,16644923565),(1346,66496823735047507567280266),(1347,4464621031976145002543),(1349,927847080649941007),(1350,797233348962942992),(1353,1116991675178483832),(1354,564559297937638673671957897362),(1355,98967590600734),(1356,130857656164558),(1358,36876591452328370083913778),(1360,16644931764),(1363,8781690634858308878470),(1366,16376479916),(1367,130307833036971),(1368,71937949244090909535092874),(1369,1071985919098577069),(1371,129207784300717),(1372,113259362132049),(1373,1116976276981891161),(1374,15503966383),(1377,8670987641421523443850),(1378,1058473471284658342),(1380,24181209833117721066348558),(1381,8781708649256550097071),(1383,136904634179752),(1385,4501523517975896342554),(1386,1007646),(1388,16712040629),(1390,927820691297132586),(1393,1076488417939357864),(1394,9150404799260976144438),(1395,136354475475033),(1397,128108541386920),(1398,15772401839),(1400,12953444525),(1401,1071953480082833547),(1402,102266863780006),(1403,99517682008208),(1405,127558382452825),(1409,12282093703),(1410,1121530459916198055),(1411,1121530459916198038),(1412,7121168354119737008158),(1413,8265069165717538734161),(1414,106115020210320),(1415,15101190319),(1416,100617462005907),(1418,123151745482774),(1420,85772310077578),(1421,102815746875531),(1425,130304678707373),(1426,15101075601),(1429,8412557571359201657000),(1431,8412526040113757872262),(1432,927820695726858321),(1435,7121285486199667286183),(1437,12953444521),(1438,111612980969628),(1440,106115422855322),(1442,8412557571358731862166),(1443,8412557571358731853959),(1444,74961665642069549325713440),(1448,4464630029828476837910),(1450,136355146793132),(1451,71939831041687053751648426),(1452,7674777890850203615367),(1453,9187491977930661314694),(1456,102816619511955),(1459,136355146793137),(1460,75264192109764900800970802),(1461,127005875388591),(1462,8523422685585472848022),(1467,85765866643483),(1468,216198623187427345),(1469,3948017612972643278879),(1470,83566574952471),(1471,517946396499173398),(1472,8633913996085943459883),(1475,3800277003555106447377),(1476,85768014356507),(1481,9150620988537844391975),(1483,3947868970543292342289),(1484,5313175762413703004207),(1485,355825057190371342),(1492,134705208270944),(1493,355810761995763743),(1499,123708011569297),(1500,106114483224721),(1507,136905574064281),(1509,15101075613),(1514,564568668182832007651624870082),(1515,5050926650845589515663179785642129),(1516,1121530462668038296),(1518,927803652155555921),(1522,8590934134),(1523,8658034774),(1525,8781474434036165386382),(1550,102815746982026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521772 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc2fc826d072d 0x166c184824f03e6 0x25d452c4101810a 0x15944e689f502fe) (w 0x1ee4080846d04e2 0xfc042859b01da 0xc2c184835b0412 0x1fcc32740ed8b16)) (q (w 0x3b402687ab02fe 0x7cc184830b049e 0x17e4042859b0b66 0x24a2076cad5007e) (w 0xf4445b80e30a72 0x14a43da854b0786 0x16cc59e81190a4a 0xb94042859b06b6))) (q (q (w 0x2f2c2c580ed1472 0x16cc12780890f56 0x28e4170803f0bf2 0x166c327858b01da) (w 0x285c06b4089810a 0x239c52c845d081e 0x1eac30889d3147e 0x27d40bf817913aa)) (q (w 0x28e4184830b0112 0x1ebc2c580ed05c2 0x22656a80850b36 0xa4a06bc09d13a5) (w 0x103c52c40ed813a 0x40c45f80fd02f6 0x1ed41398a110c22 0x17e4042859b0b56)))) (q (q (q (w 0x138456a8087007e 0x260c45b41018112 0x1eac002847f022b 0x10a446f817b1386) (w 0x2844308810301fa 0xd6c2d987b504e6 0xfc2fc876f0f5e 0x2142cd871f004a)) (q (w 0x2242708ad5010e 0x4bc0f58101010f 0x3b4271828f0182 0x2142cd871f0f5e) (w 0x162c01f808901ae 0x23fc23b87aa81db 0x4c416540fd8276 0x53c58c8086829f))) (q (q (w 0x181404088b7101a 0x16a42d684150d9a 0x942fc876f0f5e 0xb8c108824f15aa) (w 0x9bc0f58273013a 0x824042859b01da 0xd6c2c5803f01ae 0x2c64080415b8112)) (q (w 0xd6c2c582110232 0x11e4406814e8203 0x181404088b70202 0x1dbc3d785a50d9a) (w 0x942fc80850b36 0x274171824f15aa 0xfc13781eb04e6 0x2241ad858b0412))))) (q (q (q (q (w 0x29e05580a68203 0x1434685631575 0xcd43cc83330f56 0xef41dc8b59092a) (w 0x29a055c76f0f5e 0x1ebc055880d0832 0x275c45b40a78ede 0x162c16b8839014e)) (q (w 0x2b54012803f0bf2 0x93c042859b0e3e 0x2fc04340a78b56 0x4042d580a71632) (w 0x56c297851b0a2a 0x274139826f03d6 0x166c38f80ed05c6 0x82410881f3010a))) (q (q (w 0x162c01f808901ae 0x2de4327408786b6 0x4ca021c1f10086 0x27656c85650a5e) (w 0x1ebc0a488ff0141 0x270c08e40a18ede 0x14e41df847f101a 0x29c24a8004814f)) (q (w 0x22dc11b80730c9e 0x23c41588551059a 0x95c08386110f32 0xd6c2db85b30f6a) (w 0x2b54012876f0f5e 0x17e40dc808909c2 0x2142cd871f007e 0xac42a884dc814f)))) (q (q (q (w 0x13cc47881b90b6e 0xfc2fc8ad5014e 0x29e042859b0e3e 0x17e40dc85b7055d) (w 0x22427082c5007e 0x23c4042859b0e3e 0x166c56a80a70f72 0x27341c440a7810a)) (q (w 0x278416287b912b6 0x17e41ad845d138e 0x22447f84e1007e 0x127c21480850b36) (w 0x22447f87b10b66 0xbca055c0850b36 0xf3445b83bf000a 0x9401f85f90786))) (q (q (w 0x1ec429b871f09c2 0x23fc24c835b014e 0x2fe042859b0112 0x23fc05f80ab0941) (w 0x1c7c05380890b66 0x2132055c0850b36 0x1ebc3b783bf0da2 0x2940f98396817f)) (q (w 0x152c29480bf116e 0x16cc09f864f00e6 0x2b54012876f0f5e 0x138412b835b0a6e) (w 0x1ec401f85f90112 0x166c05587ab014e 0xcdc4cc40a5810a 0x22440d982bd058a)))))) (q (q (q (q (q (w 0x20411b8307060a 0x1254071879911e2 0x1c7c37085b70b66 0x29405c40bf84ae) (w 0x1c7c56a85b3017e 0x2242708257014e 0x2ac3d5803f0bf2 0xefa052c0850b36)) (q (w 0x2e601288b701c6 0x2d4022884105a5 0x25f4327861102f6 0xf0c05c808107a2) (w 0x1ebc2c585b3014a 0x21c56a80250ede 0x138412b835b0a6e 0x1ec401f85f90112))) (q (q (w 0x2ac3d5871f014e 0xd82022c0850b36 0x2cc28c8bd713da 0x16b412f85ab0142) (w 0x56407e86110c9e 0x162c0a4813b02aa 0x2b54012876f0f5e 0x14dc043808909c2)) (q (w 0x1eac05387b106b6 0x286042859b0156 0x7cc3dc8a1713a5 0x2041838235058a) (w 0x17e42c585b301c6 0x2242708ad5007e 0x296042859b0e3e 0x13f42ee88410039)))) (q (q (q (w 0x4fc27685df0c9e 0x6c40d982bd0436 0xc1c18282350c22 0x1ebc2d9897d046e) (w 0x166c37087ad0ede 0x2242708257010a 0x2e200ec03f0bf2 0x20432788b707d6)) (q (w 0x17e4042859b00e6 0xb62059cad5007e 0x1c7c2d98307003a 0x2840228429014a) (w 0x17e404484e104ae 0x2ac3d580b3007e 0x166c05387b10a6e 0x166c3da835b010a))) (q (q (w 0x1fe4550401d810a 0x14e424d40458f72 0x28422289a08143 0x1ed43b787af008a) (w 0x1160d287b1098a 0xd3401a89010085 0xcd4043835b008a 0x41c3088257003a)) (q (w 0x16dc01f85f90372 0x13842d987b515aa 0x166c3d8871f0112 0xc442364045810a) (w 0x7419a882c814f 0x16dc01f85f90372 0x2142cd871f0f6a 0x75402180a68157))))) (q (q (q (q (w 0x162c1b28347013a 0x21c3b787af06b6 0x16cc0838611003a 0x2eac45b80ab0f72) (w 0x95c38f87b10372 0x1384042859b0f6a 0x2b5401f85f90112 0x140c04e80a68087)) (q (w 0x1ebc1ad858b008a 0x17e408386110ede 0x16cc3da8ad5007e 0x1ee438f808909c2) (w 0x2142cd87b10156 0x2a43da40438086 0x22427080850b36 0x2272022c03f0bf2))) (q (q (w 0x1eac422825f0102 0x55447f80fd0c22 0xfc2fc858b0292 0x1ed404484e115aa) (w 0x292043c0850b36 0x1eac327813f0896 0x1ebc01b83cd07a2 0x7419a8ad50ede)) (q (w 0xfc2fc87b504ae 0xb143dc82c30c22 0x2242708087008a 0xde042859b0e3e) (w 0x210450b895b0299 0x1dbc3d7835b0896 0xb143dc82c30c22 0x2242708087008a)))) (q (q (q (w 0xd14042859b0e3e 0x740218037116e 0x285c4ad80a6806f 0x2742148980813b) (w 0x1e6447880370f56 0x21c02282c50f72 0x1c7c00e83350086 0x166c1ad858b0b6e)) (q (w 0x2242708ad5010a 0x23fc08a87b4803b 0x113406887ab1282 0x16cc21484450896) (w 0xfc042859b06b6 0x95c37740378112 0x144a087b5116e 0x166c1ad85b30f56))) (q (q (w 0x138401f85f9010a 0xdc2ca84f30112 0x5a408f89d08087 0x193c09f817b17ae) (w 0x95c2a38a7f0a52 0x1163b787af0b66 0x256c42089c71655 0x11404584c504ba)) (q (w 0x13cc50b876f0f5e 0x267c45b80810b2a 0xfc2fc858b06b6 0x7401b85930086) (w 0x166c56a808909c2 0x2142cd87b5010a 0x16cc40884b2806f 0x1fe402f404384ae))))))) (q (q (q (q (q (q (w 0x13d402185bf092a 0x21d41a540438f6a 0x1ec429b880b133e 0x2104509832d0086) (w 0x224270803f0bf2 0xdc051801d0f72 0x2142cd87af0ede 0xacc434404386b6)) (q (w 0x2db443a86130dc6 0x7445085bf0f5e 0x1162c580850b36 0x14a40228a870f61) (w 0x1ee42df849500be 0x22427087b51506 0x166c01b803f0bf2 0x10c194835b010a))) (q (q (w 0x29fc4cf88b68087 0x4fc3d8864f09ea 0x1ebc2d9804312b2 0xd6c01b87b90ede) (w 0x2142cd87b504ae 0xfc2fc808909c2 0x95c2d986ee8087 0x25643d884f50746)) (q (w 0x1ee402187ab000a 0x166c3da835b006e 0x17e404484e1010a 0xa643884043807e) (w 0xc1418381d70436 0x1162d98235046e 0x12402289b10275 0x1407186e30102)))) (q (q (q (w 0x13144ac80e710ea 0x2a0c3da82570086 0xd6c28382d7006e 0x166c37087ad0f5e) (w 0x2b5401f85f9010a 0x162c00e808909c2 0x211c0908118806f 0x86c14c804905ca)) (q (w 0xc1c02281f303ae 0x16cc11a8237060a 0x22c148804385ae 0x55412b8081008b) (w 0xfc2fc808909c2 0xd6c28387ad0dc2 0xdc3088ad50b16 0x12600e80850b36))) (q (q (w 0x225c2988b6d0989 0x1ebc10883810a4a 0x162c00e80850b36 0x2db202fc35b0a72) (w 0x2ba043c7af0346 0x4c40e7836b0082 0x4dc37185251352 0x28e429889c71456)) (q (w 0x1ebc0438b4505ca 0x94042859b0ede 0x162c00e894100be 0x714371404186b6) (w 0x2d1415d8b61010f 0x1ebc02084c51566 0x12445b805f0a72 0x166c2c5801d06b6))))) (q (q (q (q (w 0xa440434041810a 0x1ebc5a282b90576 0x10418a8042810f 0x141c04382091472) (w 0x166c37087ad06b6 0x5542c5801d010a 0x95c56a80370c22 0xfc2fc808909c2)) (q (w 0x10602488b700be 0xe2c1ec83f90845 0x16dc2d9890d0942 0x1db43d6843301b2) (w 0x5544cf87ab0dc2 0x11403e80790b36 0x12445b80410f32 0x1eb41ad850704ae))) (q (q (w 0x17e4042859b0dc2 0x5542c5801d007e 0x138456a80370c22 0x2142cd87b50112) (w 0xde5e380ea803b 0x275401fcb1b0121 0x1b641848af10446 0x10644f802b0516)) (q (w 0xc244ea87fb007d 0x10459d802b113e 0x183c44c8be48057 0x10629d8aca807f) (w 0xfa021c077065d 0x14fc049404589b2 0x114168888f0a7a 0x65c159802b00ee)))) (q (q (q (w 0x10404940458522 0x6642cc862d1282 0x65c30a80450636 0x9401f40458522) (w 0x1142df888f00ee 0xa440cb82b30056 0xae5ad80d0804b 0x743718a9d1065)) (q (w 0x17243be403f8c2a 0x12600280ea808b 0xac2c9855b007d 0x2264193832304f2) (w 0x65c2df888f0c1e 0x2da201fc2910566 0x4bc2cc84bf03da 0x104126824b0c5a))) (q (q (w 0x223c3078899007e 0xacc14582790b7e 0xc6c26086150332 0xfe0128291032e) (w 0x2bb429f87310c59 0x1e643f80ea80bf 0x1e437280450099 0xa440cb85f10662)) (q (w 0x7cc49286e2808b 0x10c578895480fb 0x170402f807d048a 0xec4463862d0db6) (w 0x1854159828b008a 0x65c18d83190982 0x9601f80250522 0x7401285771065)))))) (q (q (q (q (q (w 0x16b2012c2910c2a 0x113c42084e911b6 0x105c47985ac807f 0x111c0378aaf0312) (w 0x174208803f0652 0x7b400c85950b22 0x1dc16f820317d6 0x106c4bd824f025e)) (q (w 0xa2c14883b1091e 0x3a4581800d0566 0x6644f85bf004a 0x26142e484cd0aad) (w 0xfe1758be5162a 0x164400e855b0852 0x4c40c2404386da 0x8a417285ad015e))) (q (q (w 0x2194034812f0456 0x1d940c140458516 0x2d04184830b0766 0xc0c5ac849680bf) (w 0x1a405688f280d3 0x8b4542855e80d3 0x17c0c480690b5a 0x10a022cab3008a)) (q (w 0x36413c836d09da 0x10e01280330566 0x13f400584c50089 0x2c0c02185950a02) (w 0x6444f85bf004e 0x3a419580d506d2 0x10e1458291004a 0x154c03b821d0ac1)))) (q (q (q (w 0x38c26282eb1566 0x7428084fd0016 0x10c47c84950b2a 0x94006828b0652) (w 0x143a021c89f0b7e 0xbac1984045803a 0xc240f6842e80d3 0x131c4ae806880fb)) (q (w 0x147c2b189ea810b 0x11436c807d010a 0x3414582791082 0x9400e889f0b7e) (w 0x55c34040858086 0xc3a043c6c30f7a 0x554154408993aa 0x22e2ff867b0d7e))) (q (q (w 0x2260a487590112 0xbac048c01d17c9 0x27644987bc8127 0x16b457d81ed0765) (w 0x4642ad8131007e 0x24bc18589d50cd2 0xa4413c80770612 0x227c01280e901b2)) (q (w 0x24c00e80850032 0x2844ba88ec8033 0x3424b84c5113e 0x21401280190086) (w 0x1ef43a086808033 0xfe3d886c30f42 0x17e18489d500bd 0x271c4d989a90231))))) (q (q (q (q (w 0x13b427f84c709a2 0x227c021801909e2 0xacc14582910b7e 0x660128033001a) (w 0xcc2021c5770005 0x2860218085803a 0x1e92049c0770125 0x1e8a051c0a117ba)) (q (w 0x87402187a50c62 0x120c35d40a58102 0x120c3c340a78cc6 0x29605380a50cea) (w 0x1e643da80010ea9 0x1b8433c86bd0f12 0x28c05287ad0eda 0x24c26c853d0a6e))) (q (q (w 0x1dc00e8581054a 0x3a444f80890b82 0x272000c0250032 0x1e2c2ac85390dee) (w 0x1eac1ff8043043a 0x435f87c30f36 0x7400c82790b82 0x14fc2b8400180ee)) (q (w 0x1dc00085f90b82 0xc22000c01d0032 0x280c24640a3952a 0x19ec3d583ff0086) (w 0x7435f87c30f36 0x1e94174848c814b 0x172436386850f6a 0x17e4052804d130a)))) (q (q (q (w 0x227c05180e904f2 0xa2c012800d0002 0x7b418040018522 0x24bc28a812f0b5a) (w 0x9c08c85c105ca 0xc2c0bb80190066 0x34000889f0146 0xc24148828b004a)) (q (w 0x9e0218be48033 0x27a2052c7071079 0x13f4005884113ba 0x29e00684ed09fe) (w 0x24a054c47313b9 0xcc159828b014e 0x9400c8001113e 0x664e180ea8003))) (q (q (w 0xcc2012c2e90f81 0x24643b140a78086 0x15d45f240ab8fca 0x742ba8330815b) (w 0xa4441d8000815f 0x26ec1d989a68167 0x275407a859503da 0x1abc18481510616)) (q (w 0x1c14347870d0dfe 0xa4443f816f0146 0x227c00080130516 0x14fc04940b38166) (w 0x415985e90b82 0xcca059c0b30bf2 0x742c985630b06 0xa4436c80a90032)))))))) (q (q (q (q (q (q (q (w 0x400980070516 0x2d60a4830b113e 0x158c2ca81ef1369 0x5240a58bc70896) (w 0xb941d08aae8173 0x11dc08b85ad0286 0xa2c05a80b91362 0x2d60a4830b0002)) (q (w 0x156c2ab83ff01f9 0x50c00e80f30b26 0x19407b8043027a 0x5ac0028117005e) (w 0xc2c05a808902ca 0x227c00082790292 0x352017c0b30462 0x26a42e08145000a))) (q (q (w 0x16544ad85010a86 0x11ec07c4065913e 0x158c03280190113 0xb940d18053155a) (w 0x1c4d8811707aa 0x1492032c89f0026 0x163427685430422 0xcb41c9839d14b2)) (q (w 0x14bc2768542816b 0x2d42d585ad0b1a 0xca4196802b0b82 0x4c0038019062e) (w 0x1b0c49186a28057 0x2d644c86fd0f62 0x74057896117ca 0x1dc0028185016e)))) (q (q (q (w 0x7bc2a183090b82 0xe8436c895b03da 0x8c444f828b0a66 0x2de2ca83f10166) (w 0x2bc4b080b50661 0xc2405880af803a 0x8b427e837100aa 0x14d419982e50456)) (q (w 0x158c00980b7155e 0xac2ca83f10b26 0x2cc118828b00ca 0xa441598001113e) (w 0x14bc25b86d88163 0x4c2d680b1138e 0xac2c985630b2a 0x2cc118828b00ca))) (q (q (w 0xa441598001113e 0x2d610882328163 0x2de3ef84930f69 0x26ec3df84930f55) (w 0x10c3c340b7816e 0x2fe03b8be50173 0x2fc068c5c90099 0x7405b87930f16)) (q (w 0x117401782e50212 0xac2c985a5016a 0x19405882b3113e 0xa4414580b30462) (w 0xe7c057402f8002 0x14040f783090666 0xb7c1ea895b03da 0x169405a802f00ae))))) (q (q (q (q (w 0x164c2ca85630162 0xa2c14880650056 0x227c00080130566 0x8ba015c0b30462) (w 0x5c406a402f840e 0xb9402981450286 0x29c3d24053822e 0xa8403b84f30a8e)) (q (w 0x112c12d887f0b2a 0x14c00e80eb113e 0x16ac2d685630a52 0x4c003828b0522) (w 0x14e01580b30002 0x1b642e085530759 0x13f428080b50a86 0x111c2c985950b4a))) (q (q (w 0x14c23b8841003a 0x4009828b0056 0xae0598231113e 0x292029c4411341) (w 0x2b8c2e04057892a 0x3d408288f30b2a 0x26bc1d981830b5a 0xc2c184889f025e)) (q (w 0x64044818280cb 0x68c0f6859501de 0x227c009800700ca 0x275403c830b0612) (w 0xa2c14880a30612 0xac0008013000e 0x13c1fd4019913e 0x2104280836507aa)))) (q (q (q (w 0x165442684b30b4a 0xdc5ad8053014a 0x227c0098007092a 0x1b0c3f98656806f) (w 0x1c2f48048809f 0x12437b80928093 0xac1458019006e 0x614882b30002)) (q (w 0x10c20e402b8576 0x1f0c3d5879b006f 0x19602187248093 0x140d581a300bd) (w 0x226c2c7405f95e2 0x22640f8be480f3 0x151400c801d00f1 0x704112401980be))) (q (q (w 0x3442f8405f835a 0x21a427186170dca 0x219c15c897f00be 0x642c082b714c2) (w 0x18ac2e2804c80f3 0x21a427186e50be2 0x644bf82b900f2 0x6415b886700be)) (q (w 0x206c4a8401990c2 0x8ec40e84c50a42 0xc2414f82b716d6 0x89203cc5a90b7e) (w 0x218459d807915e2 0x9941d440798032 0x168440482168127 0x9940e08af3048e)))))) (q (q (q (q (q (w 0x3a45a440a38b7e 0xc2c15d81490b8a 0x29615b88e708ba 0x3ec482808d1265) (w 0x9a40a485c5014a 0x19cc1858b110612 0xadc473845d053e 0xb44296877c814b)) (q (w 0x16fc052800d111e 0xc2412780790a52 0xc6c1928b56814b 0xa22057c5bf063a) (w 0x30c05e82a30b4a 0xa3426d82b90306 0x2ae42a540b181f6 0xca41cd8395069e))) (q (q (w 0x724134824f0b8a 0x8ec05782410396 0x2cec1128309014a 0x2ce03c84d50a52) (w 0x2de262820f092d 0x2c40e580b30a6a 0x2940e4823b015e 0x894185830904d2)) (q (w 0x2ce03c84d51676 0x2cc2b780b7059d 0x72c11d80af0162 0xc2413480a50392) (w 0x13542e282250616 0x2bc400c80791676 0x1f9c066865e80f3 0xc240a482691136)))) (q (q (q (w 0x222052c0790616 0x29422e88e716d6 0x2bc459d8a931136 0x6403c859d00f2) (w 0x29600c812c80f3 0x1eac402857b0f35 0x1ef42d4856510f6 0x29945b540af8f82)) (q (w 0x2bc405187bb015e 0x13aa051c0190e7a 0x72c0df8905098e 0x14b450b87c4815f) (w 0x1b9404680af0f7a 0x14a440784db01ea 0x1dc404987bb0146 0x2c2046c7c115e2))) (q (q (w 0x7cc47d40af83b6 0x2c60e4848512fe 0xc24127808d015d 0x44c24b80b10146) (w 0x24c3dd86bf0f56 0x1cf40528af10ee2 0x9a4184408d8032 0x1f12046c08d014b)) (q (w 0x1f045838309114e 0xae4522829f0f7a 0x24c3dd830b011a 0x2bc43b880a30a52) (w 0xa7c5838078811b 0x232049c08d0572 0x3d403340a380f2 0x24c0518a170aca))))) (q (q (q (q (w 0x227c11240678616 0x298459d82248127 0x23457880790b02 0x79457a406780ce) (w 0x894046c30900f3 0x28e00c858114c2 0x1afc3d5848d0f85 0x1552057c67b0f36)) (q (w 0x269c319409d813a 0x16fc22f85bb06ea 0x1cf435f822b049e 0x9ac00c80670bf2) (w 0x2c63d580a30612 0x2ce32887eb16f1 0x196a05bc26b0611 0xc24127826b0d32))) (q (q (w 0x19c2fc80b101a2 0x1b1a051c0a30032 0x28c03385f901a2 0x217440240a38162) (w 0x226c026873d0f56 0x19c00c85f90146 0x2c61ff84808147 0x27d4297897508f9)) (q (w 0x272c58685a90b56 0x28c033889b0aca 0x30e1db8766817f 0x1702068c8f90b29) (w 0x3562a08b0f00ce 0x231c31783030b59 0x68417180331182 0x92c339820b053e)))) (q (q (q (w 0x138c2a083b1049a 0x35e2a0824b1492 0xb9447381311679 0x18bc1cc40e785c2) (w 0x2aba076c7ef077a 0x3b418185ad072a 0x92c524829f05c6 0x1504067820d155a)) (q (w 0x2bc40e08b2a81db 0xfea077c2bb0572 0x24dc28985ad1606 0x68c18586f705ca) (w 0x2bc440c40f38612 0xae458381c1053e 0x3d60dd85810576 0x70458285650cfd))) (q (q (w 0x265a07ccaf10376 0x6fc14f859106da 0x1d9c44f8265152a 0xc240dd82b7018a) (w 0x31606a80f501f2 0x3d618c831b0781 0x3e61e08391077d 0x15c2059c0b30d7d)) (q (w 0x170429c853d1036 0x192c53d855c81f7 0x2bdc06285f901f6 0xdda07ec0c50612) (w 0x4063ca87870086 0x3ec3c58b2501f9 0x31606285f9009a 0xa8c20980bd01a5))))))) (q (q (q (q (q (q (w 0x2cba05ec565142e 0x2f4184826d04d6 0xc44fa830b02f2 0xc644f82b70572) (w 0x272a05ecb251135 0x285c1b6850312b2 0x1b6406280bd1392 0x2f401880b7113e)) (q (w 0x9b41844031818a 0x189a018c03101a7 0x69404640fb8c96 0x17e40f38470811b) (w 0x2504369863a81fb 0x41e2fc865b00e6 0x41c2e180fd0cbd 0xbbc2d140fd9282))) (q (q (w 0x41e2da85b30816 0x244448b80d501f9 0x1952062c031018a 0x2c342e080fd8a7a) (w 0x1e444ac8654822b 0x192c53d823503f6 0x17e458681150e6e 0x19fa018c08d0062)) (q (w 0x212c08acaf11396 0x314046803115da 0x74c28989628063 0x16ac4ba885c818b) (w 0x1eac496880514b2 0x17e4026873d1752 0x38c03380bf0146 0x256423440318062)))) (q (q (q (w 0xc24145801910c6 0x6ec59d8114822f 0x2bb406a878b0b92 0x356018801900ba) (w 0x9e42ad85990139 0x1efc33488990f86 0x1bdc29c84690f7a 0x170402683090f16)) (q (w 0x3542fc80310032 0x16b41f483e4813b 0x74c1158b411606 0xaec2a281e50a26) (w 0x45637b84690002 0x6443087710f16 0x45208ec0310612 0x4742e487930efa))) (q (q (w 0x35404e889b0612 0x276018801910c2 0x3bc000805f056d 0xad202fc89f15e2) (w 0xb8459b823d01ae 0xc241328b2b1526 0x1e142a080cf0faa 0x24440dd805d0b86)) (q (w 0x38c018805f0376 0x12243d4405f813a 0x14745f340cf8fd2 0x65a067c0cf0b86) (w 0x16ac25780c31292 0x9e414880cf0ab6 0x149c28d89150ba6 0xc2c0bb84c50a72))))) (q (q (q (q (w 0x1bdc1848aa116ce 0x17c05e8b0d1222 0xc404e80e30376 0x30c43582e28187) (w 0x14e42e983b303ca 0x5dc5b38aa1098a 0x2c3437b830b0612 0xc40dd8911017a)) (q (w 0x2f602f809d01c6 0x3ea015c02b056d 0xc24115822301e6 0x17e407180010a8a) (w 0x274185817f00be 0xc405e802b0362 0x3ec4a086ea8003 0x17e4071800110ce))) (q (q (w 0x274185817f00be 0xc405e802b0362 0xc603b83ce8003 0x17e55781530a69) (w 0x33204ec0bf00ed 0xb5c14140bd8b92 0x30e0d38168817f 0x7fa066c98f00ed)) (q (w 0x55c3a040cf831a 0x35e00e82fe81ab 0xfa05ac9b10169 0x15b4070403f810e) (w 0x3860ab83f6810f 0x17f2077c0810bf1 0x5dc25a40f38372 0xaec01980ea81f7)))) (q (q (q (w 0x1fdc0d884ef1622 0x2042a3823709e6 0x25412785290a0a 0x2c3418583090b52) (w 0x1f0400080050b7e 0x17e402680a31752 0xce44d81bb00ce 0x196a051c91b06fd)) (q (w 0x1872075c65f0b86 0x1b1c5848309049e 0x245c0dd84a70002 0xffc47a41158066) (w 0x119c2328600823b 0x10dc06f833c825b 0x3ac34287cb0dda 0x5f400080df8b86))) (q (q (w 0x4ce08a803302fe 0x5fc24c80a30001 0x1e943da81330066 0xa0405d41338b86) (w 0x4b4189819d01b6 0xff40c984650246 0x7c01d803900c2 0xc24127809b0132)) (q (w 0x28c3b98a750fd2 0x1e0c24c80010fce 0x5f434487d30dea 0x1aac087817f0cbe) (w 0x4cc3dc803302ee 0x163a01dc149022a 0x2f9201dc03b003a 0xd643fe80db9056)))))) (q (q (q (q (q (w 0xec03a80810c7e 0xcc0bf81150002 0x45401d807501d6 0xc2c019800102fe) (w 0x64403a8a968067 0x45643086ce8077 0x16fc0de8a990021 0x28c07889128247)) (q (w 0x3c648a80eb122e 0x1d2a06dc0eb01b5 0x1e92096c7470b86 0x6c40154133887e) (w 0x17e412782370caa 0x6a40198af10612 0x64209bc4d90346 0x10a450b85950672))) (q (q (w 0xf4458486350922 0xcc43f85b50002 0xcfc138413b82fe 0xc242a28b4703ca) (w 0xcc2c08a610056 0x1e60d28078827b 0x419d813b087d 0x79412182708277)) (q (w 0xcc01583090b82 0x50e56787ba827f 0x41d28b0b087d 0x4ec0a180d30b92) (w 0xc2c26c85c90066 0x17e209bc1370277 0x22bc11b81438382 0x298409e8af50362)))) (q (q (q (w 0x50a0a5c0330b02 0x195c0a58af504b2 0xca0a1c13d10b2 0x4fc42c40938126) (w 0x50c43f809d0f7a 0x24c06980930b92 0x256450485b0827f 0x5e404e8bd9089e)) (q (w 0x25620a1c03302fe 0x13c42638b150a3e 0x14fc06c8317111e 0x50c5868b07160a) (w 0x285c56784fd0852 0x4fc0d285651392 0x16045308001074a 0xc2c06cc5c90066))) (q (q (w 0x28f40154137826e 0x17e4127855d0066 0x4dc0d48af10612 0x4fe18f8936826f) (w 0xccc172859509fa 0x2a4029822311f2 0x1dac09e8af10612 0xcc015858114c2)) (q (w 0x25604a818300a7 0x1eea029c17f00a5 0x2dc1368269022e 0x25402986510612) (w 0x21fc3cd40538b92 0x1e6a029c5c900a6 0x17e204ac1370b92 0x93c0d48af10aba))))) (q (q (q (q (w 0x176c26c8342827b 0x1e436f8297159e 0xd5c01c8061027a 0x29d404d8099003e) (w 0x1aec33b864d07a2 0x4127879d0dba 0x48409b80530292 0x2540bf803310fe)) (q (w 0x17e200fc30b0612 0x457880b714f2 0x2dac25688e680a7 0xec2fc8a17159e) (w 0xe940bf808d14f6 0x194201dc0330002 0x20403a8705014a 0x14c01d86bf0002))) (q (q (w 0x45a04ac5c90616 0x138c2de8a1716b6 0x15145958b47022a 0xac184805303ca) (w 0x1604530801f012a 0x1d4363401f8066 0x2942fc40958002 0x25432d86c70102)) (q (w 0x179404940958002 0x23404940a595e2 0x23409e8308811b 0x1162046c01f012a) (w 0x1ed440a811106f2 0x69456789590fbe 0x43e0809d011a 0x1d1c09085b30066)))) (q (q (q (w 0x1842f1408d803e 0x26c04c82970072 0xc2409e824f0126 0x216409987d88073) (w 0x25c342865b0072 0x126443f817f0bce 0x160400082fd011a 0x52437687cb0066)) (q (w 0x17e201cc01f012a 0x17418481b11176 0xcc04a80390056 0x984218401f803e) (w 0x7c1854039849e 0x15945828b0c803f 0x4ec34d40618066 0x1d404981c70d46))) (q (q (w 0x18434580010c6e 0xc2c0bf801f02ee 0xc2430585f8811b 0x5dc345808d15e2) (w 0xc2c0d8801f0002 0x79401c8092811b 0x1afc18480750073 0x1a7c4fa80610ca2)) (q (w 0x7c00085c9011a 0xe4184408d8362 0x1b1c32d807500c2 0xc2c04686a702e6) (w 0xe600f80010362 0xcc01581a915e9 0xcc0158af480c3 0x1a7c4df86a6811b))))))))) (q (q (q (q (q (q (q (q (w 0x23450b892d0852 0xc2c0a4801f0002 0x16204ac0330072 0x285c56783170a7e) (w 0xaec00083a5034a 0x2bb405280598066 0xe4015809d012a 0xcec06c40958066)) (q (w 0xf4434589710d36 0x1a9c31b830b0076 0x45e58061164a 0xcc01c802b003e) (w 0x2bc432a401f812a 0xcc03c8acf0126 0x2bc409f82e48073 0x7942b28093025e))) (q (q (w 0xc2401c802b12d2 0xcc5e5858114c2 0x12b442a85c08077 0x5fc1d985ad094e) (w 0xac18581e50396 0x189a04ac03b0066 0x17e412783a502fe 0x25e0d8830b0002)) (q (w 0x18404ccb2504e1 0x18604a8079012e 0x159402c891d12b1 0x2bc40e5830b0126) (w 0xcc04a807900c2 0x24a01dc3090076 0x72c0338aed00b2 0xe403c803b15e2)))) (q (q (q (w 0x25b44f940398612 0x1343e080330aca 0xec00f80390bf2 0x6c4029823680b3) (w 0x17e402c8093011a 0xc2412780790072 0x7c02680488073 0x242438140498076)) (q (w 0x1c1431f870b0d5e 0x256405b80010092 0x170412181170126 0xac0f2803b0032) (w 0x12601c80330612 0x150c29280b50705 0x24c11585ad0092 0x17041218117025e))) (q (q (w 0xe4015801903ca 0x298400083a50612 0x601d80330b02 0x1b6200cc8cb0401) (w 0x64561403391ce 0xe659185ac8033 0x2f9201dc11308d5 0xeec12640498afa)) (q (w 0x8c00080fe809b 0x1d841e687508047 0x1665c4869680a7 0x18648b807301d5) (w 0x170429e86e90ecd 0x129c3bc876f08ba 0x1dbc00e876b07fe 0x11cc0d583330f02))))) (q (q (q (q (w 0x19e27e8a3508de 0x1e607184f90e49 0x9ac0e8853d07e5 0x153403b801f0e32) (w 0x10c03c84b90786 0x1dbc3bc80670ed6 0x23a4199800d0632 0x11bc0d5824f09fa)) (q (w 0x131c2798a3508e6 0x1e6191850280cf 0x262c47a88430bdd 0x5fc13085f902a6) (w 0x93c01b8077003e 0x13a046c3ff0446 0x61c0bf898b03f6 0xdc1ff8077003e))) (q (q (w 0x15042d485f90ab6 0x23425f878f0de6 0x8ac12780e30972 0x28d4239845d0446) (w 0xd94575801d0dd2 0x117403380791082 0xffc0d58a350346 0x4441728744809f)) (q (w 0x13c35284570212 0x7423b822307fe 0x17e2027ca3508ba 0x98438f864f170e) (w 0x93c03b801f04d6 0x10c00e8be50d7a 0x7e02780670f62 0x2cc413184630d91)))) (q (q (q (w 0x1f941d283790d5a 0x9ac198404f8f6e 0x2e5c4c5408d8086 0x197400081530d92) (w 0x15042fc808d04e6 0x13c07187950de6 0x742398223049e 0x7c3ed87e1146a)) (q (w 0x1e4420836515d6 0x6ac51a81a300ce 0x12fc403802a803f 0x1e843d182eb01fe) (w 0x7c3d384f30046 0x167c38d401f80ce 0x115a027c7890e6e 0x1c7c38983ff0222))) (q (q (w 0x222c22a40678d22 0x13c03384df0f62 0x137c396404f803a 0x17e402787db0f2a) (w 0x14e405a86550046 0x131455b852107b6 0xc6c2ad884109fa 0x7c29285a906ea)) (q (w 0x6ac0d181a909e6 0x11cc23b845d0446 0x7e2ca8a350456 0x1fc2027c4930f45) (w 0x7401340678676 0x236050802280f3 0x1cec0878b890d25 0x9c011409396ee)))))) (q (q (q (q (q (w 0x25600e870900ee 0x1e7c07f83ad06a9 0x1c2403b8095004e 0x12aa013c01d08ee) (w 0x1dac0614095803a 0x9c04a804304aa 0x7450b858e804f 0x9c38480770946)) (q (w 0x2562bb8090804f 0x443f83850841 0x25e142802307fe 0x86404b84bd0875) (w 0x1acc36480230d7a 0x142a04bc0010d62 0x8c35e83ff0432 0x2094364800110fe))) (q (q (w 0x1254011808d012e 0x26e184808c812f 0x10fc0a080a30091 0x2f92024c075104e) (w 0x36a03ac48b0fba 0x2b12024c0750092 0x12448980a3052a 0x10c24c81fb085e)) (q (w 0x12607180010046 0x1d1c4c5851114ed 0x16fc5f282350092 0x10c00e8001092a) (w 0x7b407180810046 0x9942fc824f03ca 0x23404b809b04da 0x1d643f808c8093)))) (q (q (q (w 0x10a400f8a1708d9 0x21c21283090f72 0x10c19d80b10cf2 0x41c280490046) (w 0xa1403a80e3011a 0x222c01d87b0810f 0x1fc48f403b803a 0x116c233843500f6)) (q (w 0xde45bd84251736 0x1edc3e786f10d52 0x25c19d80870d0e 0xe140118043003a) (w 0x1d4071808d0002 0xa141bc87b680f7 0x17e40fd82dd0682 0x13c40038335144e))) (q (q (w 0x1ec01d819f154e 0x24c01184950b7e 0x131c071801d012e 0x109c19d87d68077) (w 0x1ecc14283ff0842 0x8c021803b0fc2 0x38c0468001070a 0x125406b84c700ea)) (q (w 0x24c04680010046 0x285c091403b812e 0x108c2148ae5138e 0x10c396871f07fe) (w 0x1fe46a859e80f7 0x48c043c56504a1 0x16b42d585310fca 0x26e021807f003a))))) (q (q (q (q (w 0x1ee429885650245 0x2dfc16485ad0b56 0x1ec04d86790f6e 0x8c01384950076) (w 0x1d400083850092 0x271c3a2403b811a 0x116c50b837914c6 0x27ec1ff874b0852)) (q (w 0x1cec3a4869316a2 0x8c013803b0cda 0xe14024801d012e 0x1d4071808d0002) (w 0x271c2b288ae8077 0xde43a587450a3e 0xffc157845b0592 0x1cec3a486930e26))) (q (q (w 0x9c42887350cda 0x8c021801d012e 0x23400083850092 0xec0d8807501c6) (w 0x1f943238220813b 0x125403f809b0fc2 0x1240118097004e 0x292c04e80e3011a)) (q (w 0x1d41c280230086 0xec0d8808d0002 0x1ec06b403b813a 0x12403a83850076) (w 0x23400080970126 0xee0118027092a 0xec5f28bcb00ed 0xee0118043003a)))) (q (q (q (w 0xce4288033102d 0x3fc024c1c70055 0x1f403b857100f2 0x2734019801d0076) (w 0xcc203ac03b004e 0x16fc00c84c5146e 0x9540424019803a 0x412f407b80ea)) (q (w 0x1f601d802700f6 0x8d406f82590fcd 0x245c07589150146 0x5f40bf8a7b17ca) (w 0x418580ff0bf2 0x6403e81f300f6 0x9c24a84990066 0x1d412a801d0076))) (q (q (w 0x264184401981c6 0xb8410683310067 0x9c00c81a511ce 0x1d412a801d0076) (w 0x2edc07880788033 0x3fc5aa88e70dd6 0x38c00c807b0002 0x1d401d80270932)) (q (w 0x1e2454e87948033 0x11203ac01d0f0e 0xec00c803904f2 0x2a402f4039804e) (w 0x6401385ad138e 0x742c140458076 0x2a402280010072 0x6601380190b56))))))) (q (q (q (q (q (q (w 0x77a013c0010061 0x1e8c29f88f901de 0x10c175876b0f32 0x642e080270432) (w 0xc605c8074804f 0x9c018887100d1 0x6ac000827906b6 0x271c2d5855b0152)) (q (w 0x89c17082e50212 0x413a40278b5a 0x9e01389c706b6 0xc600e800100d1) (w 0xf6a01cc0190dee 0x14c410484c5016a 0x116054801912b2 0x14447c801f005d))) (q (q (w 0x46405481ab0026 0x150c1af820305ca 0x6a400c8aa10b82 0xe4022802708ee) (w 0x1e6403387b08027 0xbe3db87b90f66 0x124c3f080370f45 0x1741228b05005e)) (q (w 0x117403b85c10a86 0x307417280550212 0x4c2d2822b044e 0x9c23b80450072) (w 0x1dc05680010032 0x4e01c801d0002 0x6a42b588f91389 0x2104009846f0152)))) (q (q (q (w 0x13a009c0270356 0x20c41728109006e 0x114080845d0026 0x9c00080770072) (w 0x9e00180aa8027 0x4e000801d0026 0x7400980a70f31 0x1943b540138002)) (q (w 0x404009876f0ef2 0x403b8039008a 0x95401580228027 0x117405e402f8086) (w 0x11600c84968073 0x24fa027c53d1401 0x443740518866 0x176000808480ab))) (q (q (w 0x2f64469405580aa 0xbaa02fc02b056e 0x1b1a032c05d05aa 0xaa033c65b00e6) (w 0x100a034c031039e 0x403b8089098e 0x172034c069003a 0x1d60e7802b04aa)) (q (w 0xac262811f168d 0x207c02e407b913e 0x194034807500f6 0x19606a86ca80bb) (w 0x174558889f0015 0x150404781c9000e 0x17a003c05d0bca 0x2400382b7053e))))) (q (q (q (q (w 0x1e0e485870392 0xda42c984190665 0x3e444f89c30206 0x14074800d018a) (w 0x7140e7802d000e 0x262c38029006a 0xae44b4829f01f9 0x161c0e781c50012)) (q (w 0x26003805d01d2 0x9436388010f81 0x100c4cf84c68053 0x17e446c8028805b) (w 0xb400380090116 0x13cc00080770786 0x2462003c055009e 0x15400e80230086))) (q (q (w 0xffc284402980ba 0x1f943da86c70d0a 0x10c0048029004a 0x602004c05d0046) (w 0x12cc50e8415178e 0x22a419988f912f2 0x1c004849503b2 0x100c27e84d3098e)) (q (w 0x40068349009e 0x1943dc40078062 0x16dc3d487c50d12 0x19ec2fe87c48013) (w 0x7cc3f9400d8e42 0x1b24387825905ca 0xa63f2865d018e 0x6a016cbb90105)))) (q (q (q (w 0x21f200dc7c3130a 0x6c1ad89b301a6 0xa3c014802d02fe 0x5fc010401b818e) (w 0x7400187e504e2 0x6a40d2830b0612 0x6e000801b0526 0x1972010c0030121)) (q (w 0xc2c0bf86c908e2 0x26143e182e103e6 0x1c3c3f2801b0042 0x864c280208037) (w 0x93c32e8b790d91 0x6e4185830902fe 0x6c01d89590fb6 0xa6000872d0e1e))) (q (q (w 0xc240bf824f1731 0x1f0c01487e10616 0x6c3a4870f130a 0x1edc00188048053) (w 0x6e00d87490052 0x9a014c1470fe5 0x2bb400dc01d0036 0x274c073830a805b)) (q (w 0xc6000820d0082 0x9a016c0190059 0xc0434027803a 0x98443e87e506b6) (w 0x19cc013801b04ca 0x6c132826110fa 0x26144774035804e 0xbf454687e507be)))))) (q (q (q (q (q (w 0x6c01385ad0a52 0x2a343f287c30072 0x6e00d802705fa 0x6e00d802d0069) (w 0x135a013c0190b81 0xe00d801d0006 0x6e00c80210f85 0x860f681e51589)) (q (w 0xe00d80f70005 0x1a1200dc1cb0055 0x334344402d8b92 0x19ec34285c30616) (w 0x170c342402d805a 0x2f431a40358d12 0x9c33d40398292 0x186c2d5845d0072))) (q (q (w 0xc2c34282690a76 0xe61308265022a 0xc2bc802d17c9 0xe41ad80010cd6) (w 0xca41e9402d8612 0xc6c02040398a6a 0x23cc1fa403b863a 0x90427383b9133e)) (q (w 0xec106853b009a 0x114576403b898a 0x28e401885170076 0x2894106813105c2) (w 0x16a42d58aad0a5e 0xb02018c30b04d2 0x159400080ff0086 0x454018861b06b6)))) (q (q (q (w 0x124c3dc403b84ca 0x3fc21b87e30f2e 0x245c24689148083 0x1174020800300f2) (w 0x5f401c802d0b5a 0x407f803b0032 0x15942b4861b0616 0xc414f82e30212)) (q (w 0x3b2016c265022a 0xb0201cc86101ea 0x8ec01680390032 0x15941ad823f047a) (w 0x454018861b124e 0x407f804304ca 0x80c0a9402d8612 0x2ca016c001005a))) (q (q (w 0xc62fc85c914da 0xc439589450561 0x172439040318bf2 0x220c0a940398e56) (w 0x11c4327403b8002 0x1272020c6bd0f6a 0xb8c05782790062 0x60c1b181310042)) (q (w 0x165421484ad089e 0xe1422e80ff0086 0x9b40f68415005a 0x52401d81150612) (w 0x862b280010616 0x1bac10a800f0525 0x42b289d30042 0xc22010c03b005a))))) (q (q (q (q (w 0xec010811510b6 0xecc0bf8bd88063 0xc40d283090616 0x8601085a9005a) (w 0xc63da85c90f55 0x13632887f30d7d 0x1fcc33180510d8d 0x196c0708638809f)) (q (w 0x13e020804f0c6a 0x10c02780270099 0x274c185814903e6 0x145400085f9139a) (w 0x16b401680ff0dd6 0x9b4127800113a6 0x844e681150612 0x2f5456e404d8076))) (q (q (w 0x60c00c85f911f2 0x854297806f028a 0xb7c00b800f0182 0x93c136804d147e) (w 0x274c185830903e6 0x16b44e68563022a 0x218400080210b56 0xab2007c03b005a)) (q (w 0x17f200bc2351162 0x1cc31a865f02be 0x6e416486808043 0x8411b80171726) (w 0x1b2c07986c2802f 0x5a010c6630d62 0x5e00080211372 0x16142a3855b12d9)))) (q (q (q (w 0x1c9c27a85c304b2 0x2b9439786410e56 0x3fc2fc8385002e 0x40078823005a) (w 0x29b40064017964a 0x2445187b4801b 0x114c2d5855b007e 0x2f94487849d08ba)) (q (w 0x5245738823070a 0x17e4006889b0616 0x3fc0078017005a 0x78c5aa40098002) (w 0x208c048400d8dd6 0x5e007889b0002 0xb4007803b0019 0x5c00c800912b2))) (q (q (w 0xb409a830a8013 0x44e9400d8012 0xb4185817915ee 0x2b72007c0090612) (w 0x7cc02d88210a72 0x93c01685f9001e 0x2418581790612 0x57c158400d801a)) (q (w 0x39411a8a7b0a7a 0x43f986410afe 0x1afc2e4829a801f 0x170400786390d8e) (w 0xb940f9824f0bf2 0x41400682e304f2 0xc2c0a4817d02f2 0x3fc01680090612)))))))) (q (q (q (q (w 0x172452740098002 0x3e2fc800d8da6 0x6cc27b81dd046d 0xbec092896a802f) (w 0x175c2f984010176 0xb6c14c819d0bc6 0x63c4f887b30226 0x7e40fa818d05fa)) (q (w 0x17e40fd87770f8e 0x250c34140218b66 0x13dc04082c70f22 0x1de401081b3002e) (w 0x3c2fc81fb0f92 0x2864489400f85ae 0x1e4432c83eb02fe 0x1f243bc808100e6))) (q (q (w 0x3c07f40178032 0x17e416b8b81036e 0x1f7a007c0770002 0x3c11b40218b92) (w 0x2fc362801701ba 0x8c40be817f0d06 0x243a280010e52 0xc2c03b80210f7e)) (q (w 0x9f40fe400f80ee 0xab40d981b7050e 0x1da00bc5b5055e 0x170c39740218012) (w 0xb603b80010e56 0x10241ee8ac90c01 0xbdc093812b00c6 0x17cc064810b0176)))) (q (q (w 0xafc0ce85e303fa 0x1dc17e85b511c6 0x6cc0fb81fb031a 0x1cc06e8237036e) (w 0xa9c00b80028077 0x37403982370076 0x1a4c32186d50d66 0x5f40bb817f0cda)) (w 0x1cfc399800d0da6 0x1dc00080211702 0x13e40a4800f03f6 0x7c8b3001b)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,114),(2,123160269013145),(3,136903090692231),(4,1581243),(5,1026919682631073927),(6,128651517878315),(7,1053939628241182734),(8,1026919682631073931),(9,123707608981677),(10,1026919682631073939),(12,1843423),(13,1121523313359118511),(14,123),(15,1121520016770343085),(16,1532033),(17,1523798),(18,123155503775833),(19,1949921),(20,16616688732438838669024236502429868046),(21,136901748514982),(22,16644055094),(23,12282282103),(24,15033442394),(25,1013416030708793512),(26,136349643448344),(27,70376462442583),(28,123157517180982),(30,1103488573884522677),(32,79170877382698),(33,974935),(34,1827022),(36,1121523313359118505),(41,927847082864812096),(43,9187505493131348426912),(44,5755902115538170208315),(48,1116971881082511375),(51,79172353777679),(53,704545),(59,1572993),(63,8117085356422968336439),(68,136354877931642),(72,1048694),(73,102265050619931),(74,8590876759),(103,262473513392659557448776220682),(104,9187523509180333392066),(117,136349106577424),(120,9150638982046237327439),(125,8302034753247350628509),(127,1491030),(131,61812266179321559904022253621869953053),(138,102816418201768),(141,12483526811),(142,4243165518152532975647),(150,136351925149754),(176,7986896926),(179,810742502202245148),(200,810742502202146832),(215,107214464712872),(218,2089335797133173826439968242941962),(271,1053941280395296874),(284,98967590600816),(297,819754099772031030),(298,2031735),(371,842259452384034902),(373,1884279),(374,10469957660),(429,1917051),(441,7564079388915934544008),(450,12215058455),(451,4722875449006535221295),(473,1067450430144184464),(476,936862535504150670),(484,7084031653450363699214),(514,284753714274889124271362351123),(527,4759777935007897280582),(533,4243142982560129671199),(555,549489738181656602),(560,27203930336646697224339496),(566,98967590600794),(580,522480784801194034),(591,576514084792041504),(592,576514084523606048),(611,1917155),(613,1441921),(636,1310849),(637,13282196222757367775272),(641,128108541313192),(666,130307833036972),(748,13758734493),(749,15089887040847405711394),(763,80273610948638),(764,1425454),(765,1360508812254935739502189928356846109486022690),(768,14942313105852063088706),(780,4722803382067185049629),(820,16376479921),(831,927840490828922958),(874,837748699420827695),(879,98967590600790),(885,1053945129088696492),(891,15503966415),(892,6715398548333900587023),(908,106114617548960),(934,136353267245134),(989,1008905284121591904),(1006,136354877939814),(1017,216198623455862801),(1047,1062978716488294539),(1066,1121527714358689959),(1067,7158178974345274146950),(1068,127006076756137),(1072,229),(1084,15033442334),(1087,15101075609),(1101,16644833409),(1109,517946946456313882),(1121,4464643520832861315094),(1128,693617570573901875),(1138,6641602578033477296143),(1155,1049436031634735248),(1160,136353267327054),(1161,136355146375274),(1163,16644055070),(1164,67078129066049),(1173,8412557569709195894923),(1196,15772475614),(1221,69520097636370898410143791),(1241,129205167038618),(1247,508960090113040416),(1248,1121523315976560841),(1253,16712024245),(1261,102816619602074),(1264,508942495779250208),(1268,9187505490382368080066),(1277,517963990832963606),(1297,1058467970437398582),(1301,1058468520529338524),(1329,837768498281513018),(1337,302093037177474016524588507191),(1341,113259361722383),(1349,927847080649941007),(1355,98967590600734),(1374,15503966383),(1385,4501523517975896342554),(1395,136354475475033),(1400,12953444525),(1429,8412557571359201657000),(1437,12953444521),(1450,136355146793132),(1467,85765866643483),(1468,216198623187427345),(1470,83566574952471),(1471,517946396499173398),(1500,106114483224721),(1522,8590934134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521772 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x5e3a385c90e79 0x1eea007c00f0995 0x18201dc2390b92 0x3c03b84cb04d6) (w 0x226c0198076807f 0x1dc13680608067 0xc340bf8060809b 0x226c01f8033009a)) (q (w 0xce007823100ee 0xee40208335083d 0x3fc2d68535072a 0xc21484b1095a) (w 0x5fc0f68a7b0b2a 0x34000830b0612 0xcc03b800f00e2 0xfe35b8056801b))) (q (q (w 0xfc039864900ad 0x23940c8403f94f6 0x3c03b817f1396 0x15a020c00d0066) (w 0x2a5c040867f10c2 0xcc00789cb035e 0xfa006c041001a 0xfe0d580771772)) (q (w 0xecc00f84ad0b59 0x68c01f817f0996 0x3c1188077001a 0x1724033400d8066) (w 0xfe43c80730ca2 0x1dc135826d0075 0x272c007803f0996 0x226a006c00d0066)))) (q (q (q (w 0xa642fd400f804e 0x7d415682db0006 0x6e4336810d0052 0x8d411b80090366) (w 0x1a141c2807304b2 0x199431a86610cc6 0x16cc33586710cfa 0x3428380010b6a)) (q (w 0x1dc0bb817f0b02 0x13242aa402789f2 0xa142da85b3099e 0xce4ac800c8053) (w 0x1dc00086d51315 0x344244876e807f 0x14bc184827103da 0x16ac2d6855b0a62))) (q (q (w 0x34430823100ee 0x165400f89068083 0x3fc02084ad0612 0x8c40008003050a) (w 0x5fc0198021007e 0x101200fc07709f2 0x9fc16d4033821a 0xcc38f403f85de)) (q (w 0x7d43918717036a 0x8dc38987f303f2 0x8c437c864104b2 0xc03b80010d62) (w 0x434001803f1446 0x1a4435880210e26 0x42d9801f0e56 0x1dc0bb817f001a))))) (q (q (q (q (w 0x7e00c802709f2 0x36006801912b1 0xffc22b845d00fd 0x96446187e6804f) (w 0x3ac48b8b7901ba 0x1f740dc84f902fe 0x7c03b85b5005a 0x21fc00f8035001a)) (q (w 0x16cc013400d80ee 0x3fc43c801f8226 0x2400b80278006 0x1dc000800d0072) (w 0x2442006c00d0062 0x3c29d854101e2 0x226c186817f0932 0xce03b800d0bf2))) (q (q (w 0x244c2ad8a730005 0x14fc29d87dd0cd2 0x4b401685b50b66 0x342fc80330042) (w 0x2b4c07f400f801e 0x176c31481070a1a 0x160403b80010052 0x63445582f1007e)) (q (w 0x75c2d9810f05ba 0x16d409082b116fe 0x27ec07f4021850a 0x45453140298852) (w 0x98459d80211396 0x3c43f8b7d0006 0x8603b800d0bf2 0x272c0b3847701f5)))) (q (q (q (w 0x342fc800f1676 0x84014801900ee 0xc130800116fa 0x1dc00685f910fe) (w 0x44e582528043 0x17e400782611676 0x87a014c077001a 0x2cec01480211396)) (q (w 0x1dc00685f904c2 0x272c01d4021801e 0x342fc82611676 0xc2403b800f0042) (w 0x2bc4236402180ee 0x3c0108b3b1396 0x8603b800d0bf2 0x1dc0068af10bf1))) (q (q (w 0x2cec4e58a968053 0x342fc800f0042 0x3fa010c02900ee 0x11b453185f7003e) (w 0x94c00880150016 0xc4308b3b022a 0x1dc000800d0bf2 0x1acc04984568017)) (q (w 0x462d983ff00b2 0x118402580cb0251 0x152410d83d7019e 0x10ac16382dd1156) (w 0x19e434e88d116ee 0x1cec3d687b50c9e 0x141c2d980110d7a 0xc2c0a48269049e)))))) (q (q (q (q (q (w 0x342fc83090006 0x4608d80770042 0x1ac438f811d0e25 0x13cc28183510022) (w 0x256407f80090b2e 0x6443f8177095a 0x17e4001830b1676 0x1dc000800f001a)) (q (w 0x16ac22e85a90a52 0x9c01c40118042 0x5c03b80310002 0xa5c2b280110012) (w 0x2603b800f0016 0x4e404f839300d9 0x8bc41785230b5a 0x98410285310492))) (q (q (w 0x8429d80090e32 0x2603b800d0bf2 0x24048400b97ca 0x3e021800a801b) (w 0x222008c0090a99 0x2425040158012 0x7e004849e802f 0xda010c0090c31)) (q (w 0x2404a40278012 0x2600483868053 0x74016c00f01fd 0xce43083328063) (w 0x2caa01ac86113d1 0x2184495403790c2 0x7400787688073 0x16540f4802a8077)))) (q (q (q (w 0x10601487a4807f 0x8a01dc03b0c01 0xbac005404385ce 0x13ec01d861e8097) (w 0x12e00e804a8077 0x164a024c04910b1 0x3fc011876b007a 0x19dc0138678807b)) (q (w 0x7400740278006 0x8c00d80fe801f 0x26cc0218a2a8037 0xdcc1dc404d8046) (w 0x17643268071030a 0xcc5bc82370786 0x158c0d884e5003e 0x1dac2ca85930056))) (q (q (w 0x8c00d85f904ae 0x58407f80010ea6 0x13426389c1008e 0x125c003803d0dbe) (w 0x2b9c01280ff05d6 0x6e01384330852 0x11742d685330069 0x13426389c10036)) (q (w 0x3fc1758497000e 0x10cc01e86df0ed6 0x2c2148ae7004e 0x3fc011803f003a) (w 0x10a457380270866 0x6c014879a8037 0x96014806a8037 0x3200dc0030036))))) (q (q (q (q (w 0x6400d402784aa 0xa61d280448037 0x276c024803910ad 0x1e6c01082ed0086) (w 0xa43c38495000e 0x3fc17580270036 0x1e642bb876b0046 0x1e001800d0aee)) (q (w 0xc00381610019 0x72c017800a800f 0x740168007000a 0x2af4002c0190096) (w 0x144ac40078bf2 0x6e00286f68033 0x8a002c0050b81 0x8c42a1400f801e))) (q (q (w 0x8611886ea803b 0x12011c5771231 0xdc0074027803a 0x86010800e8053) (w 0x3a015c02b001d 0x1c025400f8026 0x4e3a68918800f 0x1d7a00cc0190095)) (q (w 0x1d5c02980010792 0x600087511516 0x26fc21488550055 0xae00585770f36) (w 0x7401580230f0d 0x64000835b000a 0xea002c0070062 0x103429581e106ba)))) (q (q (w 0x5c00f80090022 0x1f4c3e283cd13c2 0xd6c005856d0fc6 0xd6c00984d904ae) (w 0xc40008005002a 0x10400c835b000e 0x3c01480208003 0x640038049000b)) (q (w 0x1c01380310002 0x6945aa40098032 0x1c018800f000a 0x6c00480010032) (w 0xc012800d05d6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h55 h79 h92 h94 h95 h107 h109 h120 h121 h123 h125 h126 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2521772 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1048,Z2077,Z3639⟩,⟨Z320,Z1245,(R u63 Z2385 63),Z3934⟩,⟨(R Z614 u92 92),Z1619,Z2693,(R Z4023 u107 107)⟩,⟨(R Z824 u79 79),Z1894,Z3071,(R Z4098 u121 121)⟩⟩,⟨⟨(R u1 Z100 1),(R u18 Z1094 18),(R Z2192 u171 171),Z3800⟩,⟨Z384,(R u82 Z1334 82),(R Z2460 u176 176),Z3954⟩,⟨Z671,(R u34 (R Z1729 u2 2) 34),(R Z2748 u125 125),Z4041⟩,⟨(R u82 Z903 82),(R u98 Z1950 98),(R u63 Z3139 63),(R Z4118 u107 107)⟩⟩,⟨⟨Z174,Z1161,Z2261,Z3901⟩,⟨(R u65 Z440 65),Z1399,Z2511,(R Z3974 u79 79)⟩,⟨(R Z720 u94 94),Z1769,(R u127 Z2852 127),Z4058⟩,⟨Z948,Z2010,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4137 u120 120)⟩⟩,⟨⟨Z261,Z1210,Z2331,Z3918⟩,⟨Z522,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2620 u55 55) u179 179),(R Z3997 u109 109)⟩,⟨Z790,(R u98 Z1826 98),(R Z2991 u62 62),(R Z4075 u120 120)⟩,⟨(R u18 Z985 18),Z2032,Z3489,(R Z4159 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1058,(R u34 Z2122 34),Z3649⟩,⟨Z333,Z1254,(R u63 Z2394 63),Z3938⟩,⟨Z618,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2708,Z4028⟩,⟨(R Z828 u79 79),(R u34 Z1906 34),(R Z3094 u188 188),(R Z4104 u109 109)⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1114 82),Z2223,Z3849⟩,⟨Z396,Z1350,Z2466,(R Z3958 u121 121)⟩,⟨(R Z693 u142 142),(R u98 Z1735 98),Z2753,Z4045⟩,⟨(R u82 Z910 82),(R (R Z1979 u55 55) u167 167),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R Z4122 u107 107)⟩⟩,⟨⟨Z194,(R Z1179 u95 95),Z2267,Z3905⟩,⟨Z460,Z1404,(R u34 (R u18 Z2551 18) 34),(R (R Z3978 u79 79) u121 121)⟩,⟨Z777,Z1791,(R (R Z2882 u55 55) u184 184),(R Z4062 u121 121)⟩,⟨Z960,Z2017,(R u63 Z3272 63),Z4144⟩⟩,⟨⟨Z287,Z1216,Z2342,Z3922⟩,⟨Z546,Z1501,(R Z2641 u123 123),Z4006⟩,⟨Z796,(R u98 Z1837 98),(R u126 Z3010 126),(R Z4081 u107 107)⟩,⟨(R u82 Z1000 82),Z2044,Z3496,(R Z4165 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1069,(R u98 Z2157 98),Z3726⟩,⟨(R Z347 u79 79),Z1273,(R u63 Z2401 63),Z3944⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),(R (R Z2724 u55 55) u181 181),Z4032⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4109⟩⟩,⟨⟨(R u65 Z128 65),Z1129,Z2229,Z3890⟩,⟨Z402,(R (R Z1367 u31 31) u155 155),Z2479,(R Z3964 u79 79)⟩,⟨Z701,(R u98 Z1742 98),(R u126 Z2788 126),Z4050⟩,⟨Z917,Z1988,(R (R u126 (R Z3229 u94 94) 126) u128 128),(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z225 65),Z1184,(R Z2273 u107 107),Z3909⟩,⟨Z498,Z1412,(R u98 (R u82 Z2577 82) 98),Z3984⟩,⟨Z781,Z1799,Z2930,Z4067⟩,⟨Z964,Z2021,Z3317,(R Z4148 u121 121)⟩⟩,⟨⟨Z300,(R Z1231 u120 120),Z2368,Z3926⟩,⟨(R Z587 u140 140),Z1508,(R Z2646 u123 123),(R Z4011 u121 121)⟩,⟨Z816,(R u98 Z1841 98),(R u63 Z3024 63),Z4086⟩,⟨(R Z1021 u92 92),(R Z2058 u120 120),Z3582,(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1076,(R u98 Z2163 98),Z3774⟩,⟨(R Z377 u136 136),(R u18 Z1299 18),Z2435,Z3949⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 (R u65 Z1689 65) 98),Z2733,Z4037⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1942 98),(R u63 Z3135 63),(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨Z158,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2235,(R Z3897 u79 79)⟩,⟨Z406,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2486 u128 128),(R Z3969 u79 79)⟩,⟨Z712,Z1754,(R u127 Z2846 127),(R Z4054 u107 107)⟩,⟨Z935,Z2006,(R u63 Z3239 63),(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z233 65),Z1192,(R Z2300 u173 173),Z3913⟩,⟨Z512,Z1456,Z2594,Z3992⟩,⟨Z785,(R u34 Z1810 34),(R Z2938 u185 185),Z4071⟩,⟨(R u18 Z973 18),Z2028,Z3327,(R Z4154 u120 120)⟩⟩,⟨⟨Z314,Z1235,(R u126 Z2374 126),(R Z3930 u109 109)⟩,⟨Z604,(R Z1525 u62 62),Z2654,Z4017⟩,⟨Z820,Z1866,(R u63 Z3031 63),Z4094⟩,⟨Z1037,Z2067,Z3632,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1051,Z2080,Z3641⟩,⟨Z329,Z1247,(R u63 Z2388 63),Z3935⟩,⟨(R Z615 u92 92),(R (R Z1629 u31 31) u160 160),(R Z2696 u120 120),(R Z4024 u109 109)⟩,⟨(R Z825 u79 79),(R Z1900 u109 109),Z3091,Z4099⟩⟩,⟨⟨(R u1 Z104 1),(R u82 Z1103 82),(R Z2193 u171 171),Z3813⟩,⟨Z387,(R (R Z1337 u92 92) u94 94),Z2462,Z3955⟩,⟨Z689,(R u98 Z1730 98),(R Z2750 u125 125),Z4042⟩,⟨(R u82 Z906 82),Z1955,(R u63 Z3140 63),(R Z4119 u107 107)⟩⟩,⟨⟨Z184,Z1162,Z2262,Z3902⟩,⟨(R u65 Z443 65),Z1400,Z2513,(R Z3975 u79 79)⟩,⟨(R Z721 u94 94),Z1770,(R Z2855 u120 120),Z4059⟩,⟨Z950,Z2011,(R u63 Z3269 63),(R Z4138 u121 121)⟩⟩,⟨⟨Z262,Z1211,Z2333,(R Z3919 u79 79)⟩,⟨Z525,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2627,(R Z3998 u109 109)⟩,⟨Z792,(R u98 Z1827 98),(R u126 Z3003 126),(R Z4076 u121 121)⟩,⟨(R u18 Z986 18),Z2039,Z3491,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1063,(R u34 Z2125 34),Z3651⟩,⟨Z336,Z1262,(R u63 Z2396 63),(R Z3940 u79 79)⟩,⟨Z619,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2710,Z4029⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1916 34),(R Z3096 u188 188),Z4105⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1115 82),Z2224,Z3854⟩,⟨Z399,(R (R Z1363 u31 31) u155 155),Z2468,Z3959⟩,⟨(R Z694 u142 142),(R u98 Z1736 98),Z2756,(R Z4046 u120 120)⟩,⟨(R u82 Z912 82),(R (R Z1982 u55 55) u167 167),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R Z4124 u109 109)⟩⟩,⟨⟨(R u1 Z200 1),(R Z1180 u95 95),Z2268,Z3906⟩,⟨Z472,Z1406,(R u34 (R u18 Z2557 18) 34),(R Z3979 u79 79)⟩,⟨Z778,(R Z1794 u107 107),(R (R Z2883 u55 55) u184 184),Z4063⟩,⟨Z961,Z2018,(R u63 Z3273 63),(R Z4145 u120 120)⟩⟩,⟨⟨Z288,Z1222,Z2344,Z3923⟩,⟨(R (R Z560 u79 79) u107 107),Z1502,(R Z2642 u123 123),Z4008⟩,⟨Z797,(R u98 Z1838 98),(R Z3015 u121 121),(R Z4082 u107 107)⟩,⟨(R u82 Z1008 82),Z2046,Z3498,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1070,(R u98 Z2158 98),Z3745⟩,⟨(R Z352 u79 79),(R Z1285 u121 121),(R u63 Z2402 63),Z3945⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),(R (R Z2726 u55 55) u181 181),Z4034⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1936 98),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4110 u120 120)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2230,Z3891⟩,⟨Z403,Z1381,(R Z2482 u128 128),(R Z3965 u79 79)⟩,⟨Z702,(R u98 (R Z1745 u66 66) 98),(R u126 Z2799 126),Z4051⟩,⟨Z922,Z1989,(R u63 Z3232 63),(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z226 65),Z1187,Z2282,Z3910⟩,⟨(R Z507 u66 66),Z1413,(R u98 (R u82 Z2583 82) 98),Z3985⟩,⟨Z782,(R u34 Z1800 34),(R Z2933 u185 185),(R Z4068 u107 107)⟩,⟨Z966,Z2025,Z3318,Z4149⟩⟩,⟨⟨Z308,(R Z1232 u120 120),(R u126 Z2369 126),Z3927⟩,⟨Z595,Z1512,Z2647,(R Z4012 u121 121)⟩,⟨Z817,Z1850,(R u63 Z3025 63),Z4090⟩,⟨Z1023,(R Z2060 u120 120),Z3602,Z1023⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1081 18),Z2172,Z3793⟩,⟨(R Z378 u136 136),(R u18 Z1306 18),Z2446,(R Z3950 u107 107)⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 (R u65 Z1692 65) 98),Z2736,Z4038⟩,⟨(R u18 Z890 18),(R u98 Z1943 98),(R u63 Z3136 63),(R Z4115 u107 107)⟩⟩,⟨⟨Z159,Z1156,Z2240,Z3898⟩,⟨(R Z429 u137 137),(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2487 u128 128),(R (R Z3970 u79 79) u107 107)⟩,⟨Z715,Z1763,(R u127 Z2847 127),(R Z4055 u109 109)⟩,⟨Z936,Z2007,(R u63 Z3242 63),Z4134⟩⟩,⟨⟨(R u65 Z237 65),Z1197,(R Z2302 u173 173),(R Z3914 u120 120)⟩,⟨Z513,(R (R Z1470 u31 31) u157 157),(R (R Z2615 u55 55) u179 179),Z3994⟩,⟨Z786,(R u34 Z1811 34),Z2965,Z4072⟩,⟨(R u18 Z974 18),Z2029,Z3328,(R Z4155 u121 121)⟩⟩,⟨⟨Z315,Z1236,(R u126 Z2375 126),Z3931⟩,⟨Z606,(R Z1526 u62 62),Z2671,Z4019⟩,⟨Z821,Z1867,(R u63 Z3035 63),(R Z4095 u120 120)⟩,⟨Z1038,Z2068,Z3633,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1053,Z2083,Z3644⟩,⟨Z330,Z1248,(R u63 Z2390 63),(R Z3936 u120 120)⟩,⟨(R Z616 u92 92),(R (R Z1630 u31 31) u160 160),(R Z2699 u120 120),Z4025⟩,⟨(R Z826 u79 79),(R Z1903 u109 109),(R Z3092 u188 188),Z4100⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z1108 82),(R Z2195 u171 171),Z3816⟩,⟨Z392,Z1341,Z2463,Z3956⟩,⟨Z690,(R u98 Z1731 98),(R Z2751 u125 125),Z4043⟩,⟨(R u82 Z907 82),Z1958,(R u126 Z3220 126),(R (R Z4120 u107 107) u120 120)⟩⟩,⟨⟨Z185,(R Z1176 u95 95),Z2265,Z3903⟩,⟨(R u65 Z446 65),Z1401,(R Z2538 u121 121),(R Z3976 u79 79)⟩,⟨(R Z722 u94 94),Z1778,Z2871,Z4060⟩,⟨Z951,Z2014,(R u63 Z3270 63),Z4139⟩⟩,⟨⟨Z275,Z1213,Z2336,Z3920⟩,⟨Z531,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2630,Z4000⟩,⟨Z793,(R u98 Z1828 98),(R u126 Z3004 126),Z4077⟩,⟨(R u82 Z997 82),Z2041,Z3493,(R (R Z4162 u120 120) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1064,(R u34 Z2128 34),Z3670⟩,⟨Z342,Z1264,(R u63 Z2398 63),Z3942⟩,⟨Z621,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2719,(R Z4030 u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1922 34),Z3111,Z4107⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1121 82),Z2227,Z3866⟩,⟨Z400,(R (R Z1364 u31 31) u155 155),Z2474,(R Z3962 u79 79)⟩,⟨Z698,(R u98 Z1739 98),(R Z2778 u62 62),(R Z4047 u121 121)⟩,⟨(R u82 Z914 82),(R (R Z1983 u55 55) u167 167),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),(R Z4125 u109 109)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1181 u95 95),Z2269,(R Z3907 u107 107)⟩,⟨Z486,Z1407,(R u34 (R u18 Z2560 18) 34),Z3982⟩,⟨Z779,Z1795,(R (R Z2884 u55 55) u184 184),Z4065⟩,⟨Z962,Z2019,(R u63 Z3274 63),(R Z4146 u120 120)⟩⟩,⟨⟨(R Z295 u66 66),Z1225,(R Z2354 u62 62),Z3924⟩,⟨(R (R Z564 u79 79) u107 107),Z1503,(R Z2644 u123 123),(R Z4009 u120 120)⟩,⟨Z814,(R u98 Z1839 98),(R u63 Z3019 63),(R Z4083 u109 109)⟩,⟨(R u82 Z1009 82),Z2052,Z3517,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1072,(R u98 Z2160 98),Z3756⟩,⟨Z353,(R Z1286 u121 121),(R u127 Z2416 127),Z3946⟩,⟨Z650,(R u34 (R u1 Z1668 1) 34),Z2730,Z4035⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4111 u121 121)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2232,Z3895⟩,⟨Z404,(R (R Z1388 u92 92) u95 95),(R Z2484 u128 128),(R Z3966 u79 79)⟩,⟨Z704,Z1746,(R Z2802 u120 120),Z4052⟩,⟨Z924,Z1999,(R u63 Z3233 63),(R (R Z4129 u109 109) u120 120)⟩⟩,⟨⟨(R u65 Z231 65),Z1190,(R Z2297 u173 173),Z3911⟩,⟨(R Z509 u66 66),Z1418,(R u98 (R u82 Z2586 82) 98),Z3986⟩,⟨Z783,(R u34 Z1801 34),(R Z2934 u185 185),(R Z4069 u109 109)⟩,⟨Z969,Z2026,Z3321,Z4150⟩⟩,⟨⟨Z309,(R Z1233 u120 120),Z2370,Z3928⟩,⟨Z598,Z1514,Z2652,Z4013⟩,⟨Z818,Z1852,(R u63 Z3029 63),Z4092⟩,⟨Z1025,(R Z2063 u120 120),Z3603,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1087 18),Z2173,Z3794⟩,⟨Z380,(R u82 Z1322 82),(R Z2458 u176 176),(R Z3951 u109 109)⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 (R u65 Z1695 65) 98),Z2745,(R Z4039 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),(R u63 Z3137 63),(R Z4116 u107 107)⟩⟩,⟨⟨(R Z165 u2 2),Z1158,Z2242,Z3899⟩,⟨(R u65 Z434 65),Z1395,Z2488,(R (R Z3971 u79 79) u109 109)⟩,⟨(R Z718 u94 94),Z1764,(R u127 Z2849 127),Z4056⟩,⟨Z938,Z2008,(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191),Z4135⟩⟩,⟨⟨(R u65 Z238 65),Z1200,Z2329,(R Z3915 u121 121)⟩,⟨Z518,(R (R Z1473 u31 31) u157 157),(R (R Z2616 u55 55) u179 179),(R Z3995 u107 107)⟩,⟨Z787,(R u34 Z1813 34),Z2968,Z4073⟩,⟨(R u18 Z981 18),Z2030,Z3352,Z4156⟩⟩,⟨⟨Z317,Z1239,(R Z2377 u109 109),Z3932⟩,⟨(R Z612 u92 92),Z1606,Z2681,Z4021⟩,⟨Z822,Z1877,(R u63 Z3036 63),(R Z4096 u120 120)⟩,⟨Z1039,Z2070,Z3635,Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1057,(R u34 Z2119 34),Z3645⟩,⟨Z332,Z1251,(R u63 Z2392 63),(R Z3937 u121 121)⟩,⟨(R Z617 u92 92),(R (R Z1631 u31 31) u160 160),Z2700,Z4027⟩,⟨(R Z827 u79 79),Z1905,(R Z3093 u188 188),(R Z4103 u107 107)⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1109 82),(R Z2196 u171 171),Z3823⟩,⟨Z395,Z1343,Z2465,(R Z3957 u120 120)⟩,⟨(R Z692 u142 142),(R u98 Z1732 98),(R Z2752 u125 125),Z4044⟩,⟨(R u82 Z909 82),Z1959,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R (R Z4121 u107 107) u121 121)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1177 u95 95),Z2266,Z3904⟩,⟨(R u65 Z449 65),Z1402,(R Z2539 u121 121),(R (R Z3977 u79 79) u120 120)⟩,⟨(R Z723 u94 94),Z1779,(R (R Z2881 u55 55) u184 184),(R Z4061 u120 120)⟩,⟨Z952,Z2015,(R u63 Z3271 63),Z4143⟩⟩,⟨⟨Z282,Z1214,Z2338,Z3921⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),Z2636,Z4004⟩,⟨Z795,(R u98 Z1836 98),Z3007,Z4080⟩,⟨(R u82 Z999 82),Z2042,Z3495,(R Z4163 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1065,(R u98 Z2154 98),Z3694⟩,⟨Z345,Z1267,(R u63 Z2399 63),Z3943⟩,⟨Z622,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2722 u55 55) u181 181),(R Z4031 u121 121)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1923 34),(R (R Z3118 u123 123) u128 128),Z4108⟩⟩,⟨⟨(R u65 Z127 65),(R Z1126 u94 94),Z2228,Z3868⟩,⟨Z401,(R (R Z1366 u31 31) u155 155),Z2476,(R Z3963 u79 79)⟩,⟨Z699,(R u98 Z1740 98),(R u126 Z2787 126),Z4048⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1984 u55 55) u167 167),(R u126 (R (R Z3228 u94 94) u125 125) 126),(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z221 65),Z1182,(R Z2271 u107 107),(R Z3908 u109 109)⟩,⟨Z497,Z1411,(R u34 (R u18 Z2561 18) 34),Z3983⟩,⟨Z780,(R Z1796 u107 107),Z2922,Z4066⟩,⟨Z963,Z2020,(R Z3290 u62 62),(R Z4147 u121 121)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1230 u120 120),(R u126 Z2367 126),Z3925⟩,⟨Z565,Z1506,(R Z2645 u123 123),(R Z4010 u120 120)⟩,⟨Z815,(R u98 Z1840 98),(R u63 Z3023 63),(R Z4084 u109 109)⟩,⟨(R u82 Z1012 82),Z2055,Z3521,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1074,(R u98 Z2161 98),Z3765⟩,⟨Z366,Z1288,(R (R (R Z2430 u79 79) u107 107) u109 109),Z3948⟩,⟨Z652,(R u34 (R u1 Z1669 1) 34),Z2732,Z4036⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1938 98),(R (R Z3123 u92 92) u128 128),Z4112⟩⟩,⟨⟨Z139,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2233,Z3896⟩,⟨Z405,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2485 u128 128),(R Z3968 u79 79)⟩,⟨Z706,Z1751,(R u127 Z2843 127),Z4053⟩,⟨Z934,Z2005,(R u63 Z3237 63),(R (R Z4130 u109 109) u121 121)⟩⟩,⟨⟨(R u65 Z232 65),Z1191,(R Z2299 u173 173),Z3912⟩,⟨(R Z510 u66 66),Z1447,(R u98 (R u82 Z2587 82) 98),Z3988⟩,⟨Z784,(R u34 Z1803 34),(R Z2935 u185 185),Z4070⟩,⟨(R u18 Z972 18),Z2027,Z3325,Z4153⟩⟩,⟨⟨Z310,(R Z1234 u120 120),(R u126 Z2371 126),(R Z3929 u107 107)⟩,⟨Z600,(R Z1522 u62 62),Z2653,Z4014⟩,⟨Z819,Z1854,(R u63 Z3030 63),Z4093⟩,⟨Z1027,Z2065,Z3613,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1093 18),(R Z2191 u171 171),Z3799⟩,⟨Z381,(R u82 Z1323 82),(R Z2459 u176 176),Z3952⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1721 34),(R Z2747 u125 125),(R Z4040 u109 109)⟩,⟨(R u82 Z901 82),(R u98 Z1949 98),(R u63 Z3138 63),(R Z4117 u107 107)⟩⟩,⟨⟨Z172,Z1159,Z2247,Z3900⟩,⟨(R u65 Z437 65),Z1397,Z2499,(R Z3972 u79 79)⟩,⟨Z719,Z1768,(R u127 Z2850 127),Z4057⟩,⟨Z941,Z2009,(R u127 Z3260 127),Z4136⟩⟩,⟨⟨(R u65 Z239 65),Z1202,Z2330,Z3916⟩,⟨Z519,Z1490,(R (R Z2619 u55 55) u179 179),(R Z3996 u107 107)⟩,⟨Z789,(R u34 Z1814 34),(R Z2990 u62 62),Z4074⟩,⟨(R u18 Z984 18),Z2031,Z3488,(R Z4158 u120 120)⟩⟩,⟨⟨Z318,Z1242,Z2382,Z3933⟩,⟨Z613,Z1617,Z2682,Z4022⟩,⟨Z823,Z1881,(R u63 Z3037 63),(R Z4097 u121 121)⟩,⟨Z1046,Z2076,Z3637,Z1046⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
