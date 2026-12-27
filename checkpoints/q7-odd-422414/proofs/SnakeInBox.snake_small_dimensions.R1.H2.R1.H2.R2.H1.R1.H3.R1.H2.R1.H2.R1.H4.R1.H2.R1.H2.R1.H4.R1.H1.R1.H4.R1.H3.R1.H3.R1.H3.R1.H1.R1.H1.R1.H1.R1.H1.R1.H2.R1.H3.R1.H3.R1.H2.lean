import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2500204 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1335363) (lf 90119) (lf 90119)) (lf 88859811120682653817520134) (lf 127008023060679) (lf 57181517430822)) (node (node (lf 1140973579) (lf 131955220676686) (lf 1140973579) (lf 1140973579)) (lf 11879686285) (lf 14832738445) (lf 62129722499121)) (node (lf 99516339658901) (lf 837768498751226002) (lf 14228807826) (lf 3195139)) (node (lf 8117414157133615939724) (lf 103916399648923) (lf 6174687306) (lf 3309929))) (node (node (node (lf 2617434119) (lf 16912769148) (lf 2617434119) (lf 2617434119)) (lf 7046897705) (lf 5973286921) (lf 108807456308923179341512744)) (node (node (lf 96216999387271) (lf 15436914790) (lf 96216999387271) (lf 96216999387271)) (lf 97318524510351) (lf 936862535504150670) (lf 7852548147)) (node (lf 100615582834835) (lf 12416622741) (lf 16443482325) (lf 3227941)) (node (lf 2214797329) (lf 4094074909) (lf 53332555702301) (lf 102264245534736))) (node (node (node (lf 110510650499207) (lf 117659958689846) (lf 110510650499207) (lf 110510650499207)) (lf 32438747488267) (lf 7181279307) (lf 129758144512202)) (node (lf 114910844559501) (lf 7583703085) (lf 62128917192721) (lf 138554908639412)) (node (lf 7969822186296669536392) (lf 100617327796375) (lf 53332287348821) (lf 3326259)) (node (lf 88521156264080) (lf 4094042145) (lf 53332488683600) (lf 102264782405656))) (node (node (node (lf 11476770955) (lf 131953878499386) (lf 11476770955) (lf 11476770955)) (lf 8633859947400709554314) (lf 6241755211) (lf 110016824881924623227781164)) (node (lf 5570453523) (lf 1080961228892078224) (lf 132506252353737) (lf 68727329366077)) (node (lf 102814874558603) (lf 466969) (lf 123709622509781) (lf 3244369)) (node (lf 1482921) (lf 1876181) (lf 128658163130530) (lf 10469531676)))) (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 127007486173319) (lf 15638257831)) (node (node (lf 5301739535) (lf 15369683030) (lf 5301739535) (lf 5301739535)) (lf 15906218125) (lf 44535523139599) (lf 62129655382064)) (node (lf 1237015) (lf 7852171315) (lf 6241853525) (lf 3326211)) (node (lf 2214813711) (lf 103366643826858) (lf 1810525) (lf 3309933))) (node (node (node (lf 11208302727) (lf 113261375242286) (lf 11208302727) (lf 11208302727)) (lf 15637749927) (lf 15638012103) (lf 1080992019110461640)) (node (node (lf 113811198697607) (lf 16108003440) (lf 113811198697607) (lf 113811198697607)) (lf 96768768688294) (lf 1712209) (lf 7785431090)) (node (lf 118209782161559) (lf 16443154581) (lf 1761367) (lf 3162407)) (node (lf 6509830161) (lf 8389107741) (lf 139103322218709) (lf 123154966773776))) (node (node (node (lf 110511187435657) (lf 126456051843126) (lf 110511187435657) (lf 110511187435657)) (lf 90067113590792198824411146) (lf 7181262859) (lf 129207784521898)) (node (lf 7674566190327676371080) (lf 91882494582086001678942224) (lf 123709085573325) (lf 1761463)) (node (lf 1946378259) (lf 828762948696850582) (lf 6510288983) (lf 3195205)) (node (lf 352291) (lf 4026925088) (lf 123709890961617) (lf 123155503644696))) (node (node (node (lf 13624270987) (lf 15033172035) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 7315529805) (lf 139104127639757)) (node (lf 12013723795) (lf 32439150206995) (lf 8855446076609906966728) (lf 68727262117948)) (node (lf 3394471143134332141588) (lf 101717040857240) (lf 119311441666201) (lf 3342681)) (node (lf 1876149) (lf 56630151028807) (lf 893029) (lf 10469810204)))) (node (node (node (node (lf 1335443) (lf 1335397) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 1035945575462789254) (lf 15503777959)) (node (node (lf 43433863536651) (lf 138552827412566) (lf 43433863536651) (lf 43433863536651)) (lf 26941189349391) (lf 43985767284750) (lf 132507057660081)) (node (lf 5838675991) (lf 4094074901) (lf 7852433429) (lf 3211535)) (node (lf 2147696654) (lf 102816283967642) (lf 6510321693) (lf 3187075))) (node (node (node (lf 13355835527) (lf 15369355310) (lf 13355835527) (lf 13355835527)) (lf 12416524425) (lf 14027399305) (lf 1925227)) (node (node (lf 44533509398543) (lf 131956831289446) (lf 44533509398543) (lf 44533509398543)) (lf 1450033) (lf 62127843434569) (lf 1024117)) (node (lf 3246879176145877778440) (lf 31339772796951) (lf 48384350765078) (lf 3162411)) (node (lf 6509830173) (lf 103916399599773) (lf 139103322218653) (lf 128652524994576))) (node (node (node (lf 1138699) (lf 12482797626) (lf 1138699) (lf 1138699)) (lf 129204361732267) (lf 129206375243915) (lf 62129722712109)) (node (lf 7674638256168252833928) (lf 132503030849705) (lf 132505178595529) (lf 7852466233)) (node (lf 3959660571) (lf 3825655833) (lf 6510288981) (lf 3342661)) (node (lf 1400995) (lf 680003) (lf 123709823844512) (lf 128653061865496))) (node (node (node (lf 7453250302387237781643) (lf 16107044931) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315267629) (lf 14027432139) (lf 139104127393965)) (node (lf 7748434236364146507923) (lf 3959873587) (lf 696403) (lf 139104597410012)) (node (lf 103914386186389) (lf 33539064487963) (lf 1008925627905638552) (lf 3162467)) (node (lf 56628003282983) (lf 56630151012359) (lf 1941733) (lf 131951865233436)))) (node (node (node (node (lf 4764803079) (lf 15704809578) (lf 4764803079) (lf 4764803079)) (lf 3825541159) (lf 7047028807) (lf 7047274569)) (node (node (lf 5301985295) (lf 128657893703776) (lf 5301985295) (lf 5301985295)) (lf 26391433527310) (lf 114912858267791) (lf 132506990543024)) (node (lf 3691175943) (lf 12685058227) (lf 14295916693) (lf 3277079)) (node (lf 2214830105) (lf 4094124061) (lf 8389369885) (lf 9663963152))) (node (node (node (lf 7305658333200028598407) (lf 138550143057966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1400875) (lf 8560262142083443769480) (lf 59380809351210)) (node (node (lf 97316511015053) (lf 138554572243056) (lf 97316511015053) (lf 97316511015053)) (lf 3288719377) (lf 62128917192781) (lf 8389566549)) (node (lf 119309428072601) (lf 30790016876566) (lf 14430134471) (lf 3211569)) (node (lf 88521223381137) (lf 139100905906333) (lf 1135028616360984732) (lf 10200834072))) (node (node (node (lf 2885902347) (lf 12483076154) (lf 2885902347) (lf 2885902347)) (lf 129205167055019) (lf 128656552321162) (lf 68727060930637)) (node (lf 3422740499) (lf 797232803100295312) (lf 132505178595473) (lf 7785349176)) (node (lf 221195) (lf 3825639449) (lf 53332287234073) (lf 3162443)) (node (lf 1384611) (lf 1745097) (lf 1859683) (lf 10940022812))) (node (node (node (lf 112710479126669) (lf 13825253454) (lf 112710479126669) (lf 112710479126669)) (lf 12684992683) (lf 14832771277) (lf 9298240007367613317292)) (node (lf 117108257235091) (lf 102816619602099) (lf 5839151123) (lf 1139544861982818492)) (node (lf 121506572181645) (lf 32989308665882) (lf 6241804363) (lf 3342691)) (node (lf 56628003266567) (lf 98531217821732469624815622) (lf 57731273482279) (lf 12214255651))))) (node (node (node (node (node (lf 548875) (lf 13825064995) (lf 548875) (lf 548875)) (lf 100617059377319) (lf 118210990497927) (lf 56631426072614)) (node (node (lf 1140973575) (lf 138552290541646) (lf 1140973575) (lf 1140973575)) (lf 15906250925) (lf 15906480269) (lf 62129454063665)) (node (lf 117108525703317) (lf 1482805) (lf 1744981) (lf 3227907)) (node (lf 8117414155484147122316) (lf 103916399583387) (lf 6174687258) (lf 3342697))) (node (node (node (lf 4764917767) (lf 100067235512366) (lf 4764917767) (lf 4764917767)) (lf 11879653543) (lf 3837319128084159971336) (lf 132506789404873)) (node (node (lf 113809185431687) (lf 15704342629) (lf 113809185431687) (lf 113809185431687)) (lf 97318524477583) (lf 114363102478478) (lf 7852417075)) (node (lf 118207768879251) (lf 16443187381) (lf 14832803989) (lf 3260709)) (node (lf 270361) (lf 8389107765) (lf 68725987057693) (lf 9664225296))) (node (node (node (lf 92919001325703) (lf 123157516910646) (lf 92919001325703) (lf 92919001325703)) (lf 58827831894059) (lf 7181295691) (lf 129758144512170)) (node (lf 97317584773257) (lf 3288670225) (lf 101553901350691461298487368) (lf 134705476960436)) (node (lf 7969822190145161576584) (lf 12282388647) (lf 5973401685) (lf 3277117)) (node (lf 123156108116112) (lf 3825606689) (lf 53332488683552) (lf 10201096216))) (node (node (node (lf 13624254603) (lf 138550948364346) (lf 13624254603) (lf 13624254603)) (lf 8633913990596238000266) (lf 7315497035) (lf 139104396091627)) (node (lf 10403094675) (lf 1466419) (lf 123709085524113) (lf 68726792364093)) (node (lf 85772310036618) (lf 101717107974297) (lf 119311441764505) (lf 3260753)) (node (lf 1876137) (lf 125358554317000) (lf 1876069) (lf 113260167282716)))) (node (node (node (node (lf 1335431) (lf 15033172003) (lf 1335431) (lf 1335431)) (lf 100617059360903) (lf 1035945575865450695) (lf 128108608413863)) (node (node (lf 43433863553039) (lf 126458199326806) (lf 43433863553039) (lf 43433863553039)) (lf 8707709976289488486540) (lf 43435743043599) (lf 62129386946608)) (node (lf 1677910035) (lf 4094107701) (lf 7852466261) (lf 3350935)) (node (lf 2214780943) (lf 103366643826842) (lf 6510321749) (lf 3342701))) (node (node (node (lf 13355786375) (lf 117659421818926) (lf 13355786375) (lf 13355786375)) (lf 12416589993) (lf 13490512009) (lf 1080992019110461608)) (node (node (lf 783705509597364358) (lf 16912449637) (lf 783705509597364358) (lf 783705509597364358)) (lf 96768768688270) (lf 53331750412365) (lf 7785300018)) (node (lf 963870385950048390) (lf 9002857885867424759956) (lf 48934106587159) (lf 3211559)) (node (lf 794657) (lf 95509714816837451367415836) (lf 123709890928797) (lf 9664503824))) (node (node (node (lf 110512261177481) (lf 128655075131446) (lf 110512261177481) (lf 110512261177481)) (lf 90068884478223274941366282) (lf 99740291179273090748661770) (lf 1941613)) (node (lf 7674638247921714299016) (lf 97318524526737) (lf 132505178595533) (lf 15436791990)) (node (lf 1946378251) (lf 1515577) (lf 53332287348761) (lf 3227973)) (node (lf 417827) (lf 3758489632) (lf 123709890961569) (lf 10201374744))) (node (node (node (lf 11476885643) (lf 1876035) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 5436448781) (lf 139104127639725)) (node (lf 12013756563) (lf 3959857203) (lf 8855378520966094717072) (lf 68726725247036)) (node (lf 3394471143134332141580) (lf 101717040758936) (lf 123709622493337) (lf 3178845)) (node (lf 1026919682631073954) (lf 56630687899719) (lf 958565) (lf 15369207836)))) (node (node (node (node (lf 89070240874630) (lf 15435874339) (lf 89070240874630) (lf 89070240874630)) (lf 8486322021408760414342) (lf 1646665) (lf 1044962122311188646)) (node (node (lf 3154239495) (lf 15033213024) (lf 3154239495) (lf 3154239495)) (lf 26941189316623) (lf 43435675926542) (lf 132506789224625)) (node (lf 3691175955) (lf 7852236853) (lf 14564368595) (lf 3244303)) (node (lf 2147663886) (lf 1548349) (lf 8389369941) (lf 3219847))) (node (node (node (lf 11208417415) (lf 126455514972206) (lf 11208417415) (lf 11208417415)) (lf 15637881001) (lf 15638143177) (lf 59930565173323)) (node (node (lf 2951695233922430500872) (lf 138553901154406) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3288719405) (lf 62128917192783) (lf 958549)) (node (lf 84122774184073) (lf 31339772698647) (lf 48384350666774) (lf 3244331)) (node (lf 2214797329) (lf 139100906021037) (lf 139103053717661) (lf 131951059927056))) (node (node (node (lf 1812062219) (lf 113262180548666) (lf 1812062219) (lf 1812062219)) (lf 102815948431499) (lf 129206509461643) (lf 68726792478797)) (node (lf 1204243) (lf 132503030849681) (lf 114912858284177) (lf 7047159865)) (node (lf 3959644179) (lf 466999) (lf 53332287332377) (lf 3162439)) (node (lf 1466531) (lf 811075) (lf 123709823778976) (lf 131951596797976))) (node (node (node (lf 86321394720907) (lf 16912449603) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 14832738507) (lf 9298240007368016167116)) (node (lf 46732801122323) (lf 3691405331) (lf 5704933395) (lf 139104597409980)) (node (lf 121506572230805) (lf 33539064422427) (lf 977398781112287384) (lf 3228003)) (node (lf 56628540153895) (lf 56630687883271) (lf 2007269) (lf 138548935098396)))) (node (node (node (node (lf 1543626759) (lf 16107044899) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 5973352521) (lf 7047274537)) (node (node (lf 81605370723237347941498886) (lf 131956428636256) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 26391433494542) (lf 113813078204559) (lf 132506722107568)) (node (lf 5838659591) (lf 12148170901) (lf 14832836821) (lf 3293463)) (node (lf 2214830097) (lf 8389107771) (lf 68725987057749) (lf 10939924496))) (node (node (node (lf 40133852274697) (lf 102266795671606) (lf 40133852274697) (lf 40133852274697)) (lf 32438747504683) (lf 1663051) (lf 59380809154602)) (node (lf 114908697059469) (lf 7583703087) (lf 53331750395921) (lf 7852433461)) (node (lf 6789122479188201341064) (lf 30239925518358) (lf 14430036119) (lf 3162419)) (node (lf 123705863938201) (lf 1135011022027194524) (lf 1843297) (lf 10939990040))) (node (node (node (lf 5033385995) (lf 15369453626) (lf 5033385995) (lf 5033385995)) (lf 129204361715851) (lf 128656686538890) (lf 68727060930605)) (node (lf 5570224147) (lf 1080961229026328744) (lf 132506252353741) (lf 6980042808)) (node (lf 483355) (lf 466997) (lf 6510288921) (lf 3195211)) (node (lf 1417379) (lf 1876169) (lf 7181492323) (lf 95667980976156))) (node (node (node (lf 918828891648401546) (lf 15369617486) (lf 918828891648401546) (lf 918828891648401546)) (lf 11611234445) (lf 15906513101) (lf 1974385)) (node (lf 99516339626131) (lf 102816485367955) (lf 679955) (lf 1139544861982818492)) (node (lf 6936696433977169445004) (lf 32989308600346) (lf 6241804315) (lf 3178857)) (node (lf 56628540137479) (lf 118211393167559) (lf 56631493189671) (lf 12215148598))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825761358) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218610196615) (lf 127008023109831) (lf 128108608643239)) (node (node (lf 43431850270727) (lf 123159664394326) (lf 43431850270727) (lf 43431850270727)) (lf 12684992653) (lf 8707854109071898132620) (lf 62129655578704)) (node (lf 954862087250813074) (lf 3825639475) (lf 5973385299) (lf 3260675)) (node (lf 8117414157133615890572) (lf 102816351084699) (lf 6174621722) (lf 3178861))) (node (node (node (lf 4765048839) (lf 102266258800686) (lf 4765048839) (lf 4765048839)) (lf 12416524455) (lf 14027399367) (lf 132506789404841)) (node (node (lf 113811198713999) (lf 15705350250) (lf 113811198713999) (lf 113811198713999)) (lf 96218744414351) (lf 114363102445710) (lf 6644457523)) (node (lf 100615582834823) (lf 12685058197) (lf 16443416725) (lf 3309861)) (node (lf 6509830169) (lf 4094009373) (lf 68725718491165) (lf 113259361976336))) (node (node (node (lf 110511187370119) (lf 12214640694) (lf 110511187370119) (lf 110511187370119)) (lf 58827026554891) (lf 5302214667) (lf 1062978719843958954)) (node (lf 114910844690577) (lf 7583703081) (lf 101553310987325458780586000) (lf 1892567)) (node (lf 7969822190145161560200) (lf 12282388631) (lf 48934106603545) (lf 3350935)) (node (lf 1335331) (lf 4026990640) (lf 53332488618016) (lf 113259898847256))) (node (node (node (lf 10403045515) (lf 13825065027) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 5167996941) (lf 132507057873101)) (node (lf 12013707411) (lf 32439284441139) (lf 132505178546321) (lf 68727262249052)) (node (lf 102264984453258) (lf 101717107875993) (lf 123709622509769) (lf 3342673)) (node (lf 1482925) (lf 1630279) (lf 827491) (lf 117658213859356)))) (node (node (node (node (lf 1204363) (lf 15033720928) (lf 1204363) (lf 1204363)) (lf 127005875364007) (lf 963883583378350214) (lf 15504007335)) (node (node (lf 3154239499) (lf 128657222615126) (lf 3154239499) (lf 3154239499)) (lf 1433647) (lf 43985767317574) (lf 132507057856721)) (node (lf 1677910023) (lf 3825639445) (lf 5973385237) (lf 3326217)) (node (lf 1812127759) (lf 103366643761306) (lf 6510321741) (lf 3285391))) (node (node (node (lf 10134610055) (lf 123156980039726) (lf 10134610055) (lf 10134610055)) (lf 11879653513) (lf 14564335817) (lf 1049465172316979368)) (node (node (lf 927820697673220230) (lf 16913309820) (lf 927820697673220230) (lf 927820697673220230)) (lf 96768768655502) (lf 62127843434573) (lf 6577340466)) (node (lf 1253401) (lf 1499191) (lf 47834326425623) (lf 3309863)) (node (lf 2214830105) (lf 103916399665309) (lf 139103322218701) (lf 15369109520))) (node (node (node (lf 900812294115631238) (lf 131953610063926) (lf 900812294115631238) (lf 900812294115631238)) (lf 90068884532266470469812234) (lf 129206509478091) (lf 68727060930667)) (node (lf 7674638256168252850316) (lf 132503030849709) (lf 114912858316945) (lf 7852597337)) (node (lf 3959660571) (lf 3825655861) (lf 5973401673) (lf 3260741)) (node (lf 811043) (lf 581699) (lf 123709890896033) (lf 15369175064))) (node (node (node (lf 13624369291) (lf 15435874371) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 7315628109) (lf 139104396091597)) (node (lf 14161240211) (lf 3557187603) (lf 1728595) (lf 139104664527069)) (node (lf 121506840682651) (lf 1531963) (lf 123709622395033) (lf 3277149)) (node (lf 1368103) (lf 56630687948871) (lf 1876195) (lf 126454307012636)))) (node (node (node (node (lf 1105927) (lf 15436374118) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 5436416071) (lf 1908841)) (node (node (lf 5301723143) (lf 15369764960) (lf 5301723143) (lf 5301723143)) (lf 25841409253391) (lf 114912858300615) (lf 132506990739664)) (node (lf 5838659603) (lf 4279914871868140961812) (lf 14832804051) (lf 3162391)) (node (lf 1745010702) (lf 4094124085) (lf 6241820701) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 128654538260526) (lf 13355901063) (lf 13355901063)) (lf 15637749897) (lf 14564270217) (lf 58830516477995)) (node (node (lf 2951695242168969052168) (lf 131957099724906) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 3288719401) (lf 53331750412305) (lf 958517)) (node (lf 101715094462613) (lf 30790016974886) (lf 47834259308566) (lf 3309867)) (node (lf 6509830169) (lf 139100906021021) (lf 139103053652125) (lf 138548129792016))) (node (node (node (lf 2885804043) (lf 117660227125306) (lf 2885804043) (lf 2885804043)) (lf 129205167038635) (lf 128656686547147) (lf 68726792478765)) (node (lf 1812111379) (lf 132503030833297) (lf 132506252353743) (lf 7785480280)) (node (lf 221203) (lf 3825655849) (lf 5973385241) (lf 3211591)) (node (lf 1859747) (lf 11953940565911115726914) (lf 123709555343520) (lf 138548666662936))) (node (node (node (lf 112709673787531) (lf 117661569302606) (lf 112709673787531) (lf 112709673787531)) (lf 7315234829) (lf 15906480331) (lf 8855504637150434525356)) (node (lf 86321931657363) (lf 3959840787) (lf 712787) (lf 139104597278908)) (node (lf 121508719730843) (lf 32439015923739) (lf 1008925627905540248) (lf 3260771)) (node (lf 30239724199943) (lf 98530627489893313900199942) (lf 1892455) (lf 11677319203)))) (node (node (node (node (lf 2617368583) (lf 16107462768) (lf 2617368583) (lf 2617368583)) (lf 3288670217) (lf 7047094345) (lf 7584161865)) (node (node (lf 96216999387275) (lf 138553498501216) (lf 96216999387275) (lf 96216999387275)) (lf 25841342136334) (lf 114363102478534) (lf 1085497268139327664)) (node (lf 5838921751) (lf 16443154611) (lf 16443449557) (lf 3178789)) (node (lf 270365) (lf 68723570860077) (lf 53332555767837) (lf 95667175669776))) (node (node (node (lf 9740205152083657170950) (lf 12214362166) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 58827026571307) (lf 5302231115) (lf 58830449360938)) (node (lf 97317584773263) (lf 62125695688721) (lf 62128917192777) (lf 139104664330421)) (node (lf 7969714099905612644488) (lf 12416639155) (lf 972895731106496662) (lf 3277107)) (node (lf 123705863938193) (lf 4094107697) (lf 53332555800657) (lf 95667712540696))) (node (node (node (lf 5033517067) (lf 126456320278586) (lf 5033517067) (lf 5033517067)) (lf 129205167022219) (lf 1679437) (lf 110016382146554406048989228)) (node (lf 3422773267) (lf 1080961229026328720) (lf 123709085556881) (lf 2072701)) (node (lf 3959644171) (lf 3825541145) (lf 5973286937) (lf 3342667)) (node (lf 1482915) (lf 1745101) (lf 106993846205060452603936802) (lf 100066027552796))) (node (node (node (lf 918828892453707914) (lf 126457662455886) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906218155) (lf 14027432077) (lf 62129722695761)) (node (lf 117108525670547) (lf 102816619585683) (lf 118211795902611) (lf 3162371)) (node (lf 8117288054694580748428) (lf 32438948806682) (lf 6241738779) (lf 3211625)) (node (lf 88858040197222780681601030) (lf 127007486189767) (lf 57181517660230) (lf 12482723875))))) (node (node (node (node (node (lf 1138823) (lf 14362001443) (lf 1138823) (lf 1138823)) (lf 127005338443943) (lf 118211393151111) (lf 15638257863)) (node (node (lf 3154255887) (lf 14362124374) (lf 3154255887) (lf 3154255887)) (lf 15906349229) (lf 1695823) (lf 62129655578672)) (node (lf 954862087519248530) (lf 4094074931) (lf 6241820755) (lf 3293443)) (node (lf 2214813719) (lf 846779546229620890) (lf 5503533082) (lf 3244397))) (node (node (node (lf 9597689991) (lf 11677491246) (lf 9597689991) (lf 9597689991)) (lf 11342766217) (lf 14564270279) (lf 132506789159081)) (node (node (lf 113811198697611) (lf 16107044965) (lf 113811198697611) (lf 113811198697611)) (lf 792729753094504590) (lf 113813011087502) (lf 7785431122)) (node (lf 118207768879239) (lf 16443220149) (lf 9003002018649834406036) (lf 3326245)) (node (lf 270353) (lf 8389107757) (lf 105181121531399715324264476) (lf 117657408552976))) (node (node (node (lf 92919001391241) (lf 15369420854) (lf 92919001391241) (lf 92919001391241)) (lf 58827831861259) (lf 58829174300683) (lf 129758144315562)) (node (lf 6493974569610265067656) (lf 7583703057) (lf 101553901283135817486237712) (lf 1892535)) (node (lf 1269787) (lf 12282290327) (lf 53332287348809) (lf 3178821)) (node (lf 319523) (lf 4026990624) (lf 53332220182560) (lf 117657945423896))) (node (node (node (lf 11476787339) (lf 14362001475) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 6241787981) (lf 132507057873069)) (node (lf 10403111059) (lf 3691421747) (lf 132506252353681) (lf 68727262249020)) (node (lf 1286173) (lf 101717040857256) (lf 123709622509721) (lf 3211609)) (node (lf 1876141) (lf 47834058006599) (lf 860261) (lf 123155772080156)))) (node (node (node (node (lf 1335435) (lf 1876003) (lf 1335435) (lf 1335435)) (lf 127005338427527) (lf 1035941177416278150) (lf 127008828350631)) (node (node (lf 5301723147) (lf 131955757547606) (lf 5301723147) (lf 5301723147)) (lf 26941189349415) (lf 43985767317518) (lf 132507057856689)) (node (lf 3691192343) (lf 7852204085) (lf 7852499029) (lf 3162383)) (node (lf 2147696662) (lf 846779546229620890) (lf 8389402717) (lf 3252619))) (node (node (node (lf 11208351879) (lf 11677769774) (lf 11208351879) (lf 11208351879)) (lf 15637815465) (lf 15638077641) (lf 1080992018976014504)) (node (node (lf 1187857) (lf 128658296356966) (lf 1187857) (lf 1187857)) (lf 96218677297294) (lf 53331750412361) (lf 2007157)) (node (lf 3246879176145877778452) (lf 31339772796967) (lf 48384350765126) (lf 3326247)) (node (lf 2214830097) (lf 139100906021045) (lf 123709890863261) (lf 126453501706256))) (node (node (node (lf 900812294652502150) (lf 138550679928886) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082665643) (lf 113813212455051) (lf 62129722712141)) (node (lf 7674638256168252850312) (lf 97318524493969) (lf 123709085573321) (lf 7852597305)) (node (lf 237595) (lf 3825655849) (lf 5973401625) (lf 3293509)) (node (lf 1368227) (lf 614467) (lf 123709823844560) (lf 126454038577176))) (node (node (node (lf 13624500363) (lf 15704342595) (lf 13624500363) (lf 13624500363)) (lf 3288702989) (lf 7315496973) (lf 139104396091565)) (node (lf 14161436819) (lf 32439284424723) (lf 5839167571) (lf 139104127525053)) (node (lf 86322065875085) (lf 33539064487979) (lf 1008925627905638600) (lf 3318163)) (node (lf 30239724216359) (lf 47834057990151) (lf 1908965) (lf 128653330300956)))) (node (node (node (node (lf 1006706695) (lf 15704342563) (lf 1006706695) (lf 1006706695)) (lf 3288670247) (lf 5973286983) (lf 7584161895)) (node (node (lf 43433863536647) (lf 126458870415456) (lf 43433863536647) (lf 43433863536647)) (lf 26391433527334) (lf 114912858300559) (lf 132506990739632)) (node (lf 47832446984211) (lf 12416622771) (lf 16443416787) (lf 3211543)) (node (lf 1318945) (lf 4094124077) (lf 8389369933) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 131953073193006) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123400) (lf 15638012041) (lf 59380809351242)) (node (node (lf 79724190736521) (lf 138554169589866) (lf 79724190736521) (lf 79724190736521)) (lf 62125695688745) (lf 62127843434513) (lf 8389566549)) (node (lf 119307280490633) (lf 30790016974870) (lf 14564384967) (lf 3326251)) (node (lf 6509830161) (lf 139100905971869) (lf 1008927826794610844) (lf 85772107743256))) (node (node (node (lf 5033287691) (lf 123157785346106) (lf 5033287691) (lf 5033287691)) (lf 102816082649227) (lf 113263389532298) (lf 59930564993069)) (node (lf 1812127763) (lf 132503030800529) (lf 123709085573265) (lf 7785480248)) (node (lf 3959644171) (lf 3825655833) (lf 6510288969) (lf 3342663)) (node (lf 10773348927599370633250) (lf 1679561) (lf 1013430876934635680) (lf 10469269532))) (node (node (node (lf 95118293082253) (lf 123159127523406) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 13758980237) (lf 9298226494919463764140)) (node (lf 99516071190675) (lf 92484965266054652776169490) (lf 5839151123) (lf 139104060407996)) (node (lf 121508719763613) (lf 32989308665898) (lf 1008925627771322520) (lf 3309923)) (node (lf 56628540203047) (lf 98531217785703672605851654) (lf 57731273482311) (lf 11678277678)))) (node (node (node (node (lf 4764852231) (lf 16912449571) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 7047159881) (lf 7584161833)) (node (node (lf 113809185431691) (lf 15435874405) (lf 113809185431691) (lf 113809185431691)) (lf 97318524510375) (lf 936862535504150670) (lf 7852548179)) (node (lf 84023517546404981246148614) (lf 12685090997) (lf 14564368533) (lf 3195173)) (node (lf 6509830173) (lf 68723570860061) (lf 68725987057741) (lf 100065222246416))) (node (node (node (lf 84122371432583) (lf 113261912113206) (lf 84122371432583) (lf 84122371432583)) (lf 58827831877675) (lf 58829174317131) (lf 130307900137643)) (node (lf 114908697043081) (lf 3288702993) (lf 53331750363153) (lf 138554908639444)) (node (lf 7969822190145161576596) (lf 12416639143) (lf 1777753) (lf 3309875)) (node (lf 123705863905425) (lf 4094107681) (lf 53332555800609) (lf 100065759117336))) (node (node (node (lf 10403029131) (lf 128655343566906) (lf 10403029131) (lf 10403029131)) (lf 6862972516324592599178) (lf 5436448843) (lf 110016824868412175078228012)) (node (lf 5570256915) (lf 1080961229026295952) (lf 132505178579089) (lf 68727329366109)) (node (lf 102814874558611) (lf 466985) (lf 103971162662587912732344344) (lf 3211601)) (node (lf 1417385) (lf 1876173) (lf 126459139874978) (lf 102265050841116))) (node (node (node (lf 1171471) (lf 128656685744206) (lf 1171471) (lf 1171471)) (lf 12685025453) (lf 15906611405) (lf 62129722695729)) (node (lf 117110136283283) (lf 819754100241744018) (lf 14363033811) (lf 3187075)) (node (lf 8117414157133615939732) (lf 103916399648939) (lf 5570650139) (lf 3260777)) (node (lf 88859811084653856798556166) (lf 113812943986823) (lf 57181517660198) (lf 12483584058))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e7245dc5e90cbd 0x123245ec2c70576 0xf4c2fe48bf8966 0x7342ff48c1879a) (w 0x10b41f148c3838e 0x129c21284a2918b 0x232645e868a918f 0x225a465c0870531)) (q (w 0x156c3e748cd8c2e 0x226c2ad87d2919f 0x234e0ad818e91a3 0x29446ac4cd0945) (w 0x233e467889691af 0xf2a46cc1470715 0x56c42b48db858e 0x237e2b483e291bb))) (q (q (w 0x1b52470c1ab0b8d 0x56c42e48e38c2e 0x22c426087ae91cb 0x133426983e291cf) (w 0x23ae3c7878691d3 0x1d2a476c65f0e42 0x197e1ea865f11d6 0xa5a475c259055d)) (q (w 0xaec1e548ef83ee 0x23ce2c887f091e3 0x64247ac3990fe1 0x23e60d588f782b6) (w 0xa62464c6171191 0x69c3d448fb8486 0x1b4c34548fd8356 0x24061e585c711ff)))) (q (q (q (w 0xcd239dc7910e75 0xe6c1e2490386a6 0xadc30f8686920b 0x23661c988d8856f) (w 0x241e0d2810f0325 0x242613c827d0de5 0x1d2a485c6630d29 0x198c320490d8f1e)) (q (w 0x244626a85d4921f 0x4a489c3b50715 0xd9409d49159012 0x246627085d4922f) (w 0x4a48dc8210025 0x1ffc009480d901a 0xf5438587508fff 0x133c1f1491d8e4e))) (q (q (w 0x17442ea85ad0b52 0x2486202849c923f 0xf8c2d684c90ba5 0x248e48f856d0ad6) (w 0x24962d685a907c5 0xf8a46fc56311bd 0x17cc37849278992 0x11ec37849298be2)) (q (w 0x4aa495c3e30d86 0x1fec009492d81ce 0x24be1a988408ff7 0x24c642185491081) (w 0x213a499c3531085 0x24d6423883f1246 0x2026444880903d5 0x1bca49bc74707a9))))) (q (q (q (q (w 0x7aa49cc5f10be6 0x1c9a410c8ad1042 0x1d44385c1d70e16 0xaa2186c3d5061a) (w 0x964323472784b2 0x23b647681d69277 0x129249ec2f106f1 0x1a4055493f87f6)) (q (w 0xf8a055c4a5093a 0x25062e9849d08e6 0x1fca4a1c20d055d 0xf224a2c39b0732) (w 0xe643f649478752 0xea441c494990ba 0x185c300494b8fb6 0x1fde3fb8012929b))) (q (q (w 0x2262402c8050025 0x53c3f3494f8bb6 0x254e12b82aa92a3 0x73c1084955814e) (w 0x1a5c217862c8423 0x10cc34d49578d32 0x15244154959885a 0x1f9c2cc889c92b7)) (q (w 0x1344311843892bb 0x258620484a492bf 0xda61b581e106d1 0x14f21b5c2b90795) (w 0x11c422c496389da 0x31a4b2c4a5094e 0x12924b3c06100ce 0x7941b34969880e)))) (q (q (q (w 0x1ac4374496b83be 0x25be11582d892db 0x19da4b8c2330871 0xc7c1c549738be2) (w 0x1e4437e4975862e 0x75c002871d12ef 0x25ee11e824512f3 0x1b624bec6150dad)) (q (w 0x125c34d497f8d66 0x260e121829c9303 0x1bf637f86fd0009 0x1aaa37fc4250821) (w 0x1bfc25149858d62 0x9dc13146ff894e 0x26261788336930f 0x208a4c5c393078d))) (q (q (w 0x13441f1498d86a6 0x2646178837c931f 0x177a4c9c1f70c05 0x19224cac1d50bda) (w 0x19224cbc06b00da 0xf2a4ccc06700d2 0xaf4345499b86a6 0x198c321499d8982)) (q (w 0x268612c82aa933f 0x268e35783930de9 0x1ab24d2c6630de1 0x1b1c2ef49a785e2) (w 0x26ae36686a69353 0x14f24d6c51d0d85 0x1bd24d7c8df0246 0xc9c37849b18d5e)))))) (q (q (q (q (q (w 0x9fc15549b38dee 0x88c15549b584f2 0x26e626884a4936f 0xe4c4ddc64b0ded) (w 0x26fe3118694937b 0x1a524e0c1ed0c25 0xac434d49c38c96 0x271e29086f6938b)) (q (w 0x220a3acc7910eb1 0x13542e749c98d62 0x10ac21482369397 0x20dc15c87b2939b) (w 0x274614682bb139f 0x1baa4e7c8bd139d 0x193434449d38c9a 0x275e28d83e293ab))) (q (q (w 0xb824ecc3fb0939 0x8bc31649db83ca 0xf8a4eec6950d32 0x1b422c49df8a3a) (w 0x15842b283e293c3 0x279621383e293c7 0xb724f3c54f0db1 0x140216ec2df03be)) (q (w 0x133c49342df8a2a 0x27a626a849c924f 0x1d1a3ddc7bb0025 0x1d1e1ea800512ee) (w 0xb9617282ef12f1 0x14020ecc1d90025 0x13841f142ef81da 0x27ae21783e292ef)))) (q (q (q (w 0x27b62ea84790ba1 0x27be1eb83dd0ae6 0x174248ec91d03ad 0x1bc24f8c5d3085a) (w 0x273420849f38a3a 0x78c02583e2939b 0x27d626085c68097 0x20e24fbc0870f3d)) (q (w 0x9d448e49f98dea 0xd6c1af851108de 0x5a40b586e90dd6 0x4440c74275878e) (w 0x1446307899488df 0x1602307c6b10db1 0x1b142ef46eb8b1e 0x10f422287468bbf))) (q (q (w 0xea40a7827493f7 0xea41e34275833a 0x17440de84ea93fb 0x27fe1ee83d90b9e) (w 0x1ab233bc47f0ced 0x18da1bac63d06ea 0x56c2c24a018c9a 0xf5448687609407)) (q (w 0x15ac1f1490d898a 0x185434d4a058ada 0xf2c36d82b1140f 0x136c4bb4a0986c2) (w 0x282e0a7858492ef 0xa0c33b4a0d8886 0xe22507c69b0d2a 0x63a508c31d064e))))) (q (q (q (q (w 0x163c2c24a13829a 0x26de4db82ae942b 0x285e252802f0155 0x286603680650945) (w 0x112c38487450eb9 0xd8436d4a1b800a 0xe2c4124a1d8f7a 0x28862598684943f)) (q (w 0x170a511c4af0b8d 0xed43ed4a258b46 0x163c2c88839144f 0x27e62c789f91453) (w 0x28ae3de8109027d 0x27e2516c58f0b85 0x1d441ea49f98b12 0x28be09f87bc8ea3))) (q (q (w 0x20dc518c6170bf9 0x28d609487bc9467 0x170a51bc11d0a65 0xc424e4a39836a) (w 0x28f626a8a3b8946 0x28fe24e8a3b0821 0x173a520c11d031d 0x1ef2521c47f08f6)) (q (w 0x22f41b08a45837e 0xf52523c6870db6 0xbc252474b8e96 0x292e0ad837c9493) (w 0xf8c493844d147d 0x1d3e3a783d4949b 0xf1a527c3610f79 0x197a0d6c361035a)))) (q (q (q (w 0x289c412465f84e2 0xcda513c15b029e 0x238c41b4a51823a 0x28ce519883294a7) (w 0x115a529ca531065 0x2956321864100de 0x28d64c683611469 0x163c52bc6f11071)) (q (w 0x163c2e24a598b12 0x174c28d85d494b7 0xdfc13c825e94bb 0x29860a7858294bf) (w 0x2240c84a638fb6 0x299e1a883ca94cb 0x1244534c0890f39 0x2322535c4a909ce))) (q (q (w 0xc02536c4a909ae 0x17cc35f430183a6 0x1b0e2f986c28d7f 0xbfa2f0c1d50bc1) (w 0x74412f42ff83a6 0x98e0e8826284bf 0x84a130c1d104c1 0x17cc3604213839e)) (q (w 0x19d62f886748d83 0x18a2315c5ef0c55 0x17bc31746298bde 0x19e62f886788c5f) (w 0x18b2339c5f10ce5 0x17cc4d6462d8bde 0x261e0e88986935b 0x177a4d4c1d51351))))))) (q (q (q (q (q (q (w 0x74c52f45df83aa 0x92e0e4824a94bf 0xfe2310c5e70c41 0xf3c22543f9879a) (w 0x9360e4824c8897 0x7f217bc1cb05ed 0x17a433041fd838e 0x19762f4865c8cc3)) (q (w 0x802124c1c90491 0x71c0ff4201838e 0xfde1e683f683ff 0x17721fac3cd07e9) (w 0xff44af45dd839a 0x27fe2d589fe92bf 0x25ea50dc3cf1435 0xf3c4fd497b8392))) (q (q (w 0x24ae494892a93f7 0x12383c7070009 0x1c0400247098e12 0x1c0e38180048e03) (w 0x75a002c7050009 0x1c7c0eb47058e3a 0x1c7e39081d68e3b 0x75a390c72303ad)) (q (w 0x1d241ea41d78e4a 0xf563a683d48e47 0x1d4a392c7910ee1 0x1e4438747498f22) (w 0x1c563c887148e1f 0x1cc2394c7910e51 0x1e4c3ad47318f22 0x1c063c987008e9b)))) (q (q (q (w 0x1c8a38ec7930e39 0x1e3c3b947238f26 0x1c0e3c787028ea7 0x1d2a38fc78f0e3d) (w 0x1e343ba474b8f1e 0x1d8e3c687628eb7 0x123b8c78d0efd 0x1e3439040058f1a)) (q (w 0xf563c683d48e43 0x1c1a38dc76f0e35 0x1dbc3a747078ede 0x1c363a2870c8e9f) (w 0x1cda397c7450e5d 0x1d143a047378e8a 0x1c263a287088e83 0x4a0e7c1cf0025))) (q (q (w 0x75400941dd83ba 0x7160e2801283ab 0x4a0e8c1d10025 0x76c00941d383a6) (w 0x1d16400801283b7 0x4a3b7c8110025 0x20740094773902a 0x1dfe3ec80128eeb)) (q (w 0x4a3c6c8190025 0x2c0f540138f36 0x3e00781ea8017 0x1772008c01103d5) (w 0x17820f5c5e507a6 0x150c3a745dd8bda 0x159c50e45e18a9a 0xf9424e478f8a7e))))) (q (q (q (q (w 0x14d40c684928f23 0x18b434d47938b0e 0x1e6e4b9828303be 0xef436b47d993ba) (w 0x204634386e71003 0x2056007800b03a5 0x1a6240cc399078d 0x106c48e481d88fe)) (q (w 0x29be1b083ca943b 0x29c630c861b1239 0x160a539c06b04c1 0x290246cc6e911b2) (w 0x19b44ee4a75829e 0x1274034845894ef 0xa0c4b94a79894a 0x19d253dc6950d36))) (q (q (w 0x1a2253ec6f5050e 0x29fe25484d7117a 0x64c08d81150e11 0x2a0e1d3870a9503) (w 0x2a1645e894b0791 0x2a1e1f783e70e8d 0x12a42738a69091d 0x2a262cc8a0c94d3)) (q (w 0x1374545c1bd0ba5 0x19c1304a8d8b5e 0x2a4610f870a951f 0x1a64549c2b10795) (w 0x4400587f6952b 0xd5c36c4a97801e 0x2a6603f819086af 0x21604283f10921)))) (q (q (q (w 0x161454dc4fb13f5 0x15343a34a9d8b06 0x1ac44a586e8953f 0x16ac2c488391543) (w 0x2a8e41883e30b52 0x20ac530c4f514c1 0x1ef40a7846e954b 0xe7e1cf86e8954f)) (q (w 0x1b92554c64d0dc9 0x18ce2c086a70c66 0x1a400384110949 0x4442984aab88b2) (w 0x1ef4557c54f155b 0x6fc5534ab18376 0x14ba553c19709d6 0x46c24589fb0a9a))) (q (q (w 0x161c0c78191022a 0x2ad63ed814f1567 0x166455bc3a90dd1 0xed437a4ab98d62) (w 0x2af613e86789577 0xd2c51a8361145d 0xf244de8a7e945f 0x2ae441c84d7117a)) (q (w 0x13d455887db154e 0x26f641b81971546 0x27fc32586f71295 0xf1c53686850726) (w 0x1b24419898d0c2e 0x65c4de882b0d8a 0xf8c2e785d10952 0x26f641b8aa31062)))))) (q (q (q (q (q (w 0x73a51ac64b0d09 0xd843074a6d805e 0x123c029858694ff 0x1ef429f8aac954f) (w 0x158441584f50ad6 0x26f441883e3157f 0x2b064c586f4937b 0xfbc561c3e713f5)) (q (w 0x2b1e55185d0958b 0x2b1a560cac11071 0x2afe41883e3157e 0x2ad2563c66314a9) (w 0x153c3de8ab58376 0x2b260cb87f5105e 0x65c3fa882f1569 0x2ad455687bc956b))) (q (q (w 0x272c41484f51592 0x2ad60a78190955b 0x6ec3ed8ac98112 0x1d3c3c44acb832e) (w 0x29a2566c2730cba 0x1b14419808513f6 0x1e7427d87f5105e 0x20ac2e784a909ce)) (q (w 0x272c4148503155a 0x29a641883e31546 0x20cc30c83e90845 0x29a401d855d0d8a) (w 0x1e742548acb0f7a 0x2ab441585cf09ce 0x20a441883e30a06 0x20a201dcaa31396)))) (q (q (q (w 0x139c3ce89cb1596 0x1df431044238b9e 0x17dc5354a698e3a 0x29ae35886d70d4e) (w 0x198c35385db1069 0x20e437a86f70d5e 0x65c1e3839314d6 0x2b2e362883294d7)) (q (w 0x108c3de836114d6 0x2ab441585cf0076 0xf8c28189cb1052 0x2b0201dcaa31062) (w 0x14743de836114fe 0x65c01d853f0ad6 0x20c41f189bd157e 0x1ac4471403b9546))) (q (q (w 0x26f602681408847 0xe7a535cab90fb5 0x196448e439f8b32 0x13d44154a7f8cb6) (w 0x2ab608881929547 0x2afe384875707ed 0x1a5a53eca7d0de1 0xe6c1e44ac18cce)) (q (w 0x53c2cc8582959f 0x1abc3588a5695a3 0x22f453787bc94af 0x1bda537c1970376) (w 0x26cc4954ad3864e 0x29bc3ed8ab91072 0x137423d84db106e 0x298a495c03b07ba))))) (q (q (q (q (w 0x160a531c7db0b32 0x16560a78ab30b2a 0x1f6a193c3270d85 0x2ace27a8ab10b2a) (w 0x1f6c537c1bd14dd 0x16bc5354ab99572 0x2ae441b84db0b9e 0x173a535c03b13da)) (q (w 0x29ac41c85ad1256 0xe2a495c03b13da 0x2ae60a38a6b85c6 0x199434a86150da9) (w 0xcc43554ad58d62 0x1b1c30788230a62 0x1602198c6b114a6 0x20d42c48ad78886))) (q (q (w 0xcc426d8ad50ba6 0x208a198c03b09ea 0x159c36487bd06ae 0x1ac429f83311056) (w 0xc9c37b43319052 0x174c23d83278de2 0xf7419888390b5a 0x1902198c92b0076)) (q (w 0x9ac3304ad588e6 0x2b6e31e8ad98c6e 0x170a54bc831152d 0x28a437b4add8362) (w 0x35c3844a298b12 0x18ec2c3805915bf 0x2a9c3844ae18886 0x2b843a84aa793f6)))) (q (q (q (w 0x16041f383ef0b1a 0x140c221852f0a62 0x19b433183e3106a 0x209c41788310c96) (w 0x28ac2984ae38fea 0x149436c834b06c2 0x162452c832714ae 0x20b441484f515c6)) (q (w 0xfe600f83f89457 0x2b96259848f117e 0x20941c9826706f5 0x1ad44fc86f503ae) (w 0x16243fa882f0d5e 0x2b9c2bc86a695cf 0x2b94221857d03d6 0x1c8c3a787550eee))) (q (q (w 0x1a2430b861f0c3a 0x1634413882f0d0a 0x1b62573c4b30b16 0xc9c52b8525145e) (w 0x2b9c3258a5794b2 0x295a574c5890a52 0x12cc2e04a578b12 0x1b54110862095d7)) (q (w 0x176c34f8aed8db2 0x1d2c3be878715b6 0x110c56b84f10e46 0x208c08b8aa695df) (w 0xfbc41987510d8e 0x14bc29883ed07ce 0x12cc574882b09ea 0x16343fa8827105e)))))))) (q (q (q (q (q (q (q (w 0x176c31b4aa78b16 0x198c41a8ae98886 0x295c4198af18c96 0x20dc515882b0d8a) (w 0x28ae414882d154e 0x1b1c30a898d0db5 0x20d433189dd0d2a 0x12a425784ab15de)) (q (w 0x209c41788310b82 0x295e57588371072 0x20e4414882d1456 0xe4c51783c69457) (w 0x296419386f70a4a 0x176c1fc4aa78b12 0x110c31b848f091a 0x2b9c41b8663106a))) (q (q (w 0x1c8c3aa8aa70c96 0x20bc2c685bf0b7a 0x15242ab895b104e 0x16d41f14af38aa2) (w 0xca43794af58b66 0xf241e58393145e 0xac416b82d5152e 0x12a425a86990f3a)) (q (w 0x6ac2e24a2f8b8a 0x28ba57cc4b315ef 0x2be441b8af10356 0x2bcc41486c51066) (w 0x171257dc95b1052 0x110c2c2848f0312 0x22fc2fb868495fb 0x28aa57fc63715ca)))) (q (q (q (w 0x28ae41c882d15f6 0x170257dc70b0f15 0x20b441b84b30a7e 0x2c0e4d388249603) (w 0x1ddc4fc882303d6 0x1d4428e86c715c2 0x15bc1f788330e9e 0x14bc29886170c3a)) (q (w 0x2b9c342852909ea 0x14fc3fa8827105e 0x20b42c5858d0966 0xc9a573c829106e) (w 0x2b9c3258a590a3a 0x20a45808589105a 0x14fc52b4a599072 0x1f6c1db86f294af))) (q (q (w 0x2a5c36a81b10d5e 0x1a5416b82d50c2a 0x12a425a879d0d32 0x2a5e41c85c30b82) (w 0x20b24f9c51b13e5 0x295e515882914ae 0x2b8a565caf11595 0x2b8e565882b09ea)) (q (w 0x2b8c573c9f3064d 0x296452b85890a7e 0x20e4414882d1456 0xdd61ba85869457) (w 0x123c246875507f1 0x295e2ab85bd0e46 0x2bba52cc15b0b0d 0x2b8e2e084af0956))))) (q (q (q (q (w 0x1b5a577c1b5078d 0x2c0630f868b0436 0x1aa436b861703d5 0x2c040eb83070616) (w 0x196c32c874f0eee 0x155c2a886e50dd2 0x2aa425986b115d6 0x295a575c58f0d62)) (q (w 0x1a9c36c84f50af2 0x75c0f586b506b6 0x1874160874f0eee 0x1a1434486170c3e) (w 0x2c062c5858d0966 0x2bac2dd84871455 0x2c1641788270fea 0x1ef40dc88bd1201))) (q (q (w 0x171c2c8855b0fb6 0x20e245ec1970b8a 0x209c3fa8aeb15e6 0x2be425988bd105e) (w 0x192c5804af38a7e 0x22f458283d9064e 0x20e457c85890966 0x20bc41387f515d6)) (q (w 0x2c0610b81d695d7 0x238c2ff868b0d6a 0x2b9432886170bb6 0x2b7a572c4b315fe) (w 0x13d4298858700a6 0x22fc247801f15ca 0x1d545798aeb0886 0x162c391874f0ea2)))) (q (q (q (w 0x2c142098af90b1a 0x209c41784b3117a 0x198c51748bd8fea 0x1ba4139865c917f) (w 0x20e43588a2f8dca 0x12ac3a58787117e 0x209c41781ab0b8a 0x155c4ad853f106e)) (q (w 0x2a7245fc8350aa2 0x53c0c781910036 0x12d43ce81b90fb6 0x1fd441781970b8a) (w 0x2b7e3c3865c953b 0x1b1441985db15b5 0x2bae36289dc95cb 0x1b2434a898d12f9))) (q (q (w 0x2b9435886e50c96 0x1d2c3c38443106e 0x22fc57e84a90956 0x15442ad87bd153a) (w 0x209c417895b0aae 0x198c54b48bf917a 0x18544e1497d9072 0x1ac436a86e51387)) (q (w 0x25f62e084a912fa 0xc2c110865503ad 0x1d3c36a86e50dd2 0x2b8c27886b10c1e) (w 0x12ac4be883515ae 0x20bc45f85c1095e 0x22f441b87f5104e 0x20d42218a56917f)))))) (q (q (q (q (q (w 0x209c417866315e2 0x163c41c858b0b1a 0x22447c497d8a92 0x28a40dc88250f3a) (w 0x1f6c2c78839154e 0x16fc4ad853f0b22 0x22fc4be855b0f7a 0x20e24bec8bd106e)) (q (w 0xf641934a579596 0x1e740dc8a2b152f 0x121c0d585c7096a 0x282254ec8390b76) (w 0x6d4553c5c70952 0x295e52b8a9d0f7a 0x192c3318ae11069 0x1ef254ec7f5104e))) (q (q (w 0x12d43ce81b91412 0x28ac0cb85c70952 0xf9c3a88a9d152e 0x13d4298852f07de) (w 0x209c4178a571056 0x16342c485bb090e 0x20e42c887db0b16 0x22f441b88bf0b1e)) (q (w 0x109434a48bd92fa 0x10bc34b48bf8852 0xfe4246497d8d32 0x118424643f9891e) (w 0xd7c0eb4a2b88ce 0x2a5e331832694af 0x63a54ec4770191 0x11b432f4acb8212)))) (q (q (q (w 0x197e30b86850d16 0x2b8623684610c6d 0x28be3a78789145d 0x982571c6b11551) (w 0x33a572c3910766 0xc6417f4af18562 0x2be61c8838d15e7 0x2bf621684331215)) (q (w 0x2bfe12e81610719 0x2c1609381230fed 0xcc2583c0f501e1 0x22f441684871562) (w 0x174a584c82b09ea 0x27c45844b0b92ee 0x20b441584f51562 0x1ac41cf87db117a))) (q (q (w 0xdc4374439f9072 0xe7c2c486ab0b06 0x20e4358882b09ea 0x2c262218a58873f) (w 0x24121cfc39f1049 0x1a72586c2c506be 0x2ac45314b0f8c96 0x20ac27a88bd105a)) (q (w 0x2ac61f6852e94c7 0x9d2588c6d10dd1 0x298c19842758b32 0x20e445e882d090e) (w 0x27c42c488d89627 0x13d435582e314c6 0x20ac45e882d1626 0xe7e41c86b1073e))))) (q (q (q (q (w 0x6b246cca4f0c1d 0x2a120d6c7db1296 0x6be3ce87db035e 0x6b60d781ad1489) (w 0x19e20d7c2c103ad 0x29bc0d64a4584aa 0x19245228640835b 0x2c2c2b085d0948b)) (q (w 0x14fc2b388d8949f 0x138426d803a91b3 0x6b42e84a638b9e 0xe7c46c8a63106e) (w 0x6b641c88bd105a 0x2a1619885651231 0x1b941588615161d 0x1ef41b083cb0dae))) (q (q (w 0xf5c1ec85b90376 0x65c2e585cd1256 0x20b41cf8487150a 0x162441c86b1117a) (w 0x1b144ca8a54961f 0x20d44a5864b0b5e 0x20dc57186e90dca 0x1ac40d68589161e)) (q (w 0x20b41cf8839090e 0x7ac35341ad917a 0xcc64f88330873f 0x283441a8a3514a9) (w 0x20cc4ca84a90c2e 0x2a1436285d5106e 0x1f6c530882b0aca 0x162449285ad0b62)))) (q (q (q (w 0x6b424388310662 0x6ba198c8bd105a 0x1b641e5874f0d6a 0xd8430f861d12fe) (w 0x1fd4413882f148e 0x2b243ce41af832e 0x15cc0dd81bf0fb6 0x20b401d83dd032e)) (q (w 0x19b4193494b917a 0x291e1ee81ad146b 0xd843c7867f0795 0x1ef429f8197035e) (w 0x252c52388370ace 0x20b401d845d1256 0x20aa0d7c331117a 0x20b43fa882f1566))) (q (q (w 0x1e3e1988197117a 0x138c36288c91065 0x298c2e788370952 0x20b40d7878f0aca) (w 0x188c4ca41af917a 0x1e3e331890b14aa 0x16c43ed85891419 0x6b445e882d035e)) (q (w 0x20bc27a85949193 0x27ea2cac1970fea 0x63c27884fb021a 0x1ef40a785830b0a) (w 0x65c3fa882f037e 0x12dc163868a9257 0x185c495879d1297 0x165441586c51066))))))) (q (q (q (q (q (q (w 0x232441a878f106e 0x16c42e684130fb6 0x6bc2c489250b5a 0x6b424388310662) (w 0xf1a0d6c8bd105a 0x2af20d7c6d91346 0xcc6320864908fe 0x165638f87330495)) (q (w 0x13e627c81150a69 0x231245ec6650c81 0x1a52464c51b08f2 0xe6c1e3492b8cca) (w 0x19ac1d986f69347 0xe3407582fe948f 0x1cc41244a638712 0x18543004a858e0a))) (q (q (w 0x19ac1dc86f68c03 0x2af602381429567 0xea587c27705b1 0x1c22589c3d907ba) (w 0x20941ba824709f6 0x16342c58a290ea2 0x18f43fa8827105e 0x2a6a58ac6370c96)) (q (w 0x2acc3ed4a9b89e2 0x2ac258bc5890b22 0x25dc4954b1989ea 0x2c6e14386f49257) (w 0x31a58ec10f031d 0x19bc3794b1f80ee 0x14c40c385829643 0x2c9627a85c31647)))) (q (q (q (w 0x160a593c27d04bd 0x1c7439c4b2982b6 0x27c3fb42c98592 0x1d6422547398146) (w 0x3a41c54759926e 0xd401581409657 0x8c1fb4b2d8822 0xc9a597c5310a5e)) (q (w 0x2cce1f18b318cd2 0x192459ac0670945 0x113445e4b3788a6 0x2ce607c80f0917b) (w 0x256e4ad8b251055 0x1c8c012875507e9 0x12f425c86b30bfe 0x20dc5198a530c2e))) (q (q (w 0x20cc0d68827105e 0x1d5425c8722964b 0x1a1c13386389677 0x1d3c10c81d70ca2) (w 0x1acc35a86db0bfe 0x294c30b84bd0972 0x1fd4413882f106e 0x1d5259ec8330bb6)) (q (w 0x2cec1fa4b3f8e46 0x6ac2e14b3b8b8a 0x2d0e1ec85b69683 0x1c2a5a2cb411059) (w 0xf2c5a3c2c1058a 0x20bc2e284b90ea2 0x1b5c35a87f5104e 0x155c36481ab131a))))) (q (q (q (q (w 0x20cc41b86170aa2 0x11a457b498d8d8a 0x209c41786e5145e 0x20e431886b10cf6) (w 0xfec24a8aea945f 0x14f42768580892b 0x10ec2298b05092a 0x14fc51786630c82)) (q (w 0x156c3de85510aae 0x177c4168b45131a 0x12560d688291062 0x17fc01281ab1675) (w 0x20bc41b8a330c2e 0x176c29481ad104e 0x20cc5a085510aae 0x7cc2ff498d8d8a))) (q (q (w 0xcbc36b41f38c36 0x2a4c34d432f8bfe 0x1b4c0d585c50952 0x2634354832f0c2a) (w 0x1b1441985db1682 0x1e72197c6c91046 0x129c26c807f0166 0x117c2328267093a)) (q (w 0xf431b86390876 0x1c8c38e870d0cae 0x941fa87550eae 0x1b342fe85ff07ca) (w 0x26340f9832f0d6a 0x2d042ab85510ab6 0x20cc24a88350bb6 0x14a436486c51046)))) (q (q (q (w 0x20a43fa8827105e 0x642059c82d035a 0x4740c9432f828e 0x20b4059895a88cb) (w 0x12561f285fc8167 0x128a32bc47313ad 0x1ce43fb895b88a6 0x235622688d48fef)) (q (w 0x12724c6c4750d29 0x132c4c74a2f889a 0x276626889d8931f 0x198c57e89f307c5) (w 0xf5c1ee856e93e7 0x2bde08e88d29527 0x1e6a582c3fb14f1 0x263453d479b88ea))) (q (q (w 0x1e6e3cd89dc931b 0x287a59dc73d05ed 0x287e0a38a2702b6 0x129a5a0c41d0bf9) (w 0x91c31e4b458812 0x2cc2c788389693 0xbf450f4b4b905a 0x23dc48388251046)) (q (w 0x1b1441549078322 0x1fdc39c8968943f 0x3d40dc817e8fef 0x241c0c887bd144e) (w 0x14dc293490780fe 0x13f407e8a530d5e 0x129422683fb07c6 0x20c43fb89070946)))))) (q (q (q (q (q (w 0x16443ed8b4b0b12 0x12a40d688290166 0x20dc4fa879d0b8e 0x2cf441640fd905a) (w 0xdf43528b248a4f 0x1c2421d80550b0e 0x234c03f801b0946 0x57c0a388250322)) (q (w 0x20d43fb80fd01a6 0x12f43ce87510a4e 0x20dc2e389f50952 0x16343fa8827105e) (w 0x2cc2c887db0b16 0x6b4414882b105a 0x190c229825e81fb 0x198c58b8a290c82))) (q (q (w 0x13ec01287088a4f 0x91c2ff85fd0f16 0x209430a866106ea 0x18f4514869504d6) (w 0x29e421d866d0c6e 0x1b743fa8827093a 0x20d42ed867b0b1a 0x15f454c84a286eb)) (q (w 0x1a5432586370876 0xdd41f285fd0c2a 0x20d42ed85c70952 0x20cc4ca80fd0a4e) (w 0x2cc5a5882d143e 0x197a07ec1ad1052 0x149c41b85bd0aae 0x18c43628833132a)))) (q (q (q (w 0x162c36e8827105e 0x6b441480b3105a 0x20cc2ed8a328fef 0x9430b85fe904b) (w 0x105c49b874907ea 0x209c4178837104a 0x20b4059858b0b1a 0x287e41985db035a)) (q (w 0x15f40c980831629 0x208a513c1091596 0x13b428b89f91606 0x155c513853d0d92) (w 0x132c268879d07c6 0x14fc418837509b2 0x2b6a1bac8350bb6 0x1e2436686a70af2))) (q (q (w 0xf942fe841f0e9e 0x176c50f867b06ea 0x1fdc41a86c51066 0x209c417882b01fa) (w 0x2d2c36e81ad1052 0x20b4059858b0b1a 0x24dc3a48b2e81fb 0x6b4413882f06eb)) (q (w 0x12f42e3478989ea 0x162c2c687890fef 0x17d407e882d0166 0xcbc4834789906e) (w 0x171a39cc07f0e72 0xf9429749078952 0x176435786a693f3 0x16243c48527134a))))) (q (q (q (q (w 0x3f427a882d0166 0x1e265a581ad1052 0x161c06b81590e11 0x1d4439c84a10876) (w 0x12f43ce802307ca 0x27d4298852f0952 0x265429388370b8e 0x1fd4413882f0f12)) (q (w 0x2d2c2c481ad1052 0x16443ed858b0b1a 0x3f427a882d0166 0x171c25e83748943) (w 0x6b4413882f106e 0x149e1ee8a3486eb 0x162429389f914f1 0x16342c585f506ea))) (q (q (w 0x3f427a84a10166 0x6b4414882d1696 0x1c221bac82d120e 0x3643a88b150892) (w 0x14bc356802307d6 0xdd441985db0a62 0x209c41784a1106a 0x162c2c68b4b0fea)) (q (w 0x3f427a882d0166 0x2ce41680fd0a92 0x19d207ec35b0e15 0x1a0c1e5437587ba) (w 0x1292250c5c70db6 0x13d4298473987fe 0x101455185868f13 0x1fd625184a50876)))) (q (q (q (w 0x2ce41681ab0165 0x20aa417c4f50a5d 0x1fc0d18833955a 0x278c21387bd094a) (w 0x1754546803b140a 0x6b44148b13124e 0x241e05981bd1062 0x20aa4fcc1110f11)) (q (w 0x14fc05989f911b2 0x173c2e981bb0f7a 0x20a40598b13124e 0x236641c8831035a) (w 0x278c50288330f79 0x175421384a500fe 0x249c46c85af0076 0x6b441480b31626))) (q (q (w 0x28143de81a11062 0x20a458989270baa 0x241c3ce8831035a 0x1e7605988d90b5e) (w 0xfec41584f50b01 0x249c25184a50876 0x20c40d688291626 0x14f250fc0b30076)) (q (w 0x2ac004802d0a02 0x2c4c493883307f6 0x20c40d688290166 0x6ec3de8a1f00fe) (w 0xec3ce81970b96 0x2cc46c85890b5e 0x166455040ab920e 0x2ae05587db1072))))))))) (q (q (q (q (q (q (q (q (w 0x27e22e5c9251665 0x15b43de879d8a7e 0x172c05985651056 0x2cc05588311626) (w 0x1fd41f288249067 0x2cc5898927094a 0x1fc41881ad1052 0x29bc3ed814f0322)) (q (w 0x249c49285d3032e 0x20c40d688291626 0x1fd641b80b30156 0xf5c412c42714f1) (w 0x249c41988350fea 0x6b441480b31626 0xe4c1e447f59062 0xec49285269067))) (q (q (w 0x20d605980ab1062 0xf5c2138afd14f1 0x249c3fa88351073 0x6b441480b31626) (w 0x1d423fac0ab1062 0xc2441ac2f70e82 0x127421d8a0a91b3 0x1f6c492858907f6)) (q (w 0x249c3fa85cf0b62 0x6b441488311626 0x162455280ab0166 0x1fd42e785b10fb6) (w 0x20a44188b13124e 0x2ae05580b3035a 0x1bca059c10f066d 0x11dc03d41ad8506)))) (q (q (q (w 0x20a60a885828feb 0x17f2418c9330dad 0xed43ee469f8d3e 0x241e2c78591109e) (w 0xc3250fc2570719 0x86c137846b0a1a 0x75a0b4c16b02d2 0x5ae139835f0616)) (q (w 0x213a137c2590721 0x8e4155430d8752 0x187430f8a7e88d7 0x54c0ab87088a1b) (w 0xd6c1d183c6944f 0xacc15a87049453 0x5540ac87069467 0x16bc2d583e2946b))) (q (q (w 0x29be234866094a7 0xf1a550c59115b9 0x75a551c39506b2 0x235a552c2b3056a) (w 0xc641c848d7889a 0xe641e44aad871a 0x4400787fa95b7 0xd7c3854add908e)) (q (w 0x2b760058adc9607 0x1bda589c6090551 0x2841564b15876a 0x2c9616982aa962f) (w 0x1922599c2590719 0x1a4c1564b3d932a 0x29c2534b4b8c12 0x26dc10982ae969b))))) (q (q (q (q (w 0xc6618c86f4969f 0xaba5a8c0571435 0xab25a9c2ad130e 0x11d422b4b5585a6) (w 0x15d25abc6490c86 0x2b722b8c57107b2 0x135c2e94575908e 0x129423989e495bb)) (q (w 0x2a3450249e58946 0x68c3ee87bf16b3 0x210c26b85d5033a 0x2d6e42381970356) (w 0xab25aec15f02fd 0x3ec5ae4b5f814a 0x2d76308821281f7 0x2d860c080e30309))) (q (q (w 0x1fea5b1c2290425 0xaa25b2c0a3013e 0x3ac1c44b67840e 0x9fc34c4b69871a) (w 0x101c05184a496d7 0x2dbe268849c96db 0xbfa5b8c64b0c71 0xb344ab4b73863a)) (q (w 0x280444e4b7583be 0x2de607481d296ef 0x25e25bdc6550dcd 0x95c57c4b7d84d2) (w 0x2e061058b5296ff 0x2e0e0e881cf055d 0x4fa5c2c2f10669 0x13643d44b8781ea)))) (q (q (q (w 0x2e2615d82b91136 0x2c9e3248b270c81 0x7c60fc81f112f1 0x1bd4379847f0b6d) (w 0x19164ca86449717 0x2cfe1e68b3f07e9 0x2e361e985e512f1 0x1b5a5c7c2870cf1)) (q (w 0x2b941c54b918d62 0x26e61ff89b895cb 0x134453d84290949 0x2e560f682969727) (w 0x249a503c4a9140d 0x174a5cbc5d50b56 0x1d7c26146578cae 0x19c437b44c38e46))) (q (q (w 0x2e661fe89248ebf 0x8025cdc4290821 0x10425cec7010e56 0x176c3544b9f884e) (w 0x190c23a86489743 0x26404387a49747 0x2e9e1f68490974b 0x14c25d4c0990325)) (q (w 0xea43f34bab823a 0x214c0a687e2975b 0x21840a687f0975f 0x2ece33386429763) (w 0x2ed60cb80d111f9 0x173c2ea816d0b71 0x2ee6259848e976f 0x2e8c3218b8f0719)))))) (q (q (q (q (q (w 0x2eee1cd8376971f 0x2ef612487070e69 0x216c007800b0ffd 0x7440e782a8977f) (w 0x29b25e0c00f0016 0x29b615582a900ca 0xe2a5dfc011177d 0xbfc1c34bc385fe)) (q (w 0x2f1e12b81d0978b 0x2f025e4cb6914d9 0x2f241c64bc18022 0x1b0a5e5c24f1793) (w 0x1bdc5e6c6f30a42 0x1a6c23d8972979f 0x26a45ab4bd18d2e 0x2f5618f838897a7))) (q (q (w 0x2f5e11582250551 0xecc3358bcd148d 0x2f361d98a628cd7 0x4f24e3c9c70d85) (w 0x9445a94045808a 0x19bc5ba4bd9855e 0x93c4da838c97b7 0x2f5618b8bd497bb)) (q (w 0x1fca360c9c70d81 0x1a6a4e3c58f0b22 0x16443ef4bdf92ee 0x198c34b4be190ae) (w 0x2f96221848c97c7 0xe425f3c443091d 0x163c2c14be996f2 0x207c53888b297d7)))) (q (q (q (w 0x2fb62f386b10d6a 0x16e25f7c6b10f69 0x20fa5f8c5d113da 0x176c4244bf387da) (w 0x2fde23f867497eb 0x19225abc25916ad 0x17743094bf984b2 0xf5c1ec85b897f7)) (q (w 0x25764e3895c97fb 0x1bd25ffcbfd13e1 0x17425fbc6f317ee 0x9645e84c018a7e) (w 0x81458b4c038552 0x81405082a6980b 0x138c1f14c07859e 0x24942db4c0989ba))) (q (q (w 0x302e2908af508f2 0x2872606c2511765 0x9b410d830b08ce 0x1a1c37386e50d0a) (w 0x303e1cd86e6943b 0x1a1a608c4b30b89 0x305615d8c138c2e 0xf260bc0490279)) (q (w 0x171c24884210032 0x269200cc4b5016a 0x1bda01ec66315a6 0xaaa05ac6f31816) (w 0x25dc2e7442180fe 0x302e33186f295a7 0xf8a60cc4430b09 0x10cc3174c1b89ca))))) (q (q (q (q (w 0x307e1218638983b 0x5921abc54f06ad 0x2942514c2180da 0xee437d4c2389ae) (w 0x6d45334c2595ea 0x30a62ed8602984f 0x1f1a615c54f0f81 0x1efa616c7bf0d92)) (q (w 0x10bc3174c2f8a9e 0x79c14389569863 0x15242a787c89867 0x22142ad87c6986b) (w 0x30e627a8586986f 0x22da61acc35186d 0x1b2448a4c378886 0x30f603382a89877))) (q (q (w 0x1bea28bc5170a01 0x30fe1ee85a90cea 0xab2620c4310099 0x120c03d4c3d987a) (w 0x5fc0c286f700be 0xf5c50289189887 0x13542738ba4988b 0x8bc11482ac988f)) (q (w 0x2e4e1eb8b929893 0x231e1eb8459118d 0x1a220ccc1991639 0x312e2c489bb9376) (w 0x313642684b3107d 0x1752627c06300f9 0x4040a24c5193c6 0x315604c883e98a7)))) (q (q (q (w 0x315e3a8808d0e11 0x51262cc6bd07c5 0x316e3168433086e 0x177a4d4c5ed1351) (w 0x3b416f45df8bda 0x1fd603187f485bf 0x2d7233bc5f10ced 0xeb407d4b5d806e)) (q (w 0x2056008881481f7 0x20e25edc1e717b5 0x7345c64839885a 0x19ae0f2866a971b) (w 0x27923acc3cf0eb1 0x7245de49e58a36 0x30960f38c24977b 0x143253fc5e914fd))) (q (q (w 0x71c0f8450d8bce 0x29c62f38a7083e3 0x2dd25f6c6b317d9 0x345bf4b7583ce) (w 0x1e3e1eb878e96ff 0x26a62ec27d0ce9 0x2efa62fc7030e26 0x9cc48e4bbf90b6)) (q (w 0x318e2ed85fe98c3 0x319601b860b16c5 0x1ed2633c02503f9 0x98a634c883096a) (w 0x18fc0378c6b84fa 0xaa461e8c6a98db 0x31be1eb897298d7 0x17b41ef85f114a9))))))) (q (q (q (q (q (q (w 0x17bc2f8869698e3 0x220c1f688b298e7 0x834101895698eb 0x31be637862c98ef) (w 0x1bfa63cc8c70821 0x10ec2c34c7b80de 0x22ca63fc4a318fb 0x1bc12f4c818c2e)) (q (w 0x32163218c838c82 0xd22643c72b03f9 0x2e8c33c43018602 0x185c4574c898c86) (w 0x2e0e0088b829917 0x323600384530dfd 0x2242647c7891109 0x110c31e4c918d62))) (q (q (w 0x32561ec840e9927 0x3e407885130281 0x325e004816281f3 0xaa264cc0e702c5) (w 0x120c03e4c9b84a2 0x327e03280ac993b 0x1902650c2030691 0x329634c8ca3892e)) (q (w 0x1a9a653c66f0ded 0x1b045904ca989ea 0x136c34e4b218cde 0x32b62d789e29957) (w 0x246a456c6b11159 0x2c00780110d62 0x440ea48ad915a 0x32be2f6800b001e)))) (q (q (q (w 0x73a658c2f91029 0x1ac445c4cb38022 0x32de1348a84996b 0x58a3a1c7210e85) (w 0x32e65b4838d00da 0x28c2617cc2f1081 0x185c36b4cbb8bb6 0x2d160548b44997b)) (q (w 0x1c2265fc2591791 0x1afa0a4c14b0292 0xbe41c34cc18a3a 0x2841574cc3875a) (w 0x331e5a38750998b 0x173a664c54f0f11 0xdd43614ccb8ae6 0xc8c1bacbf7179e))) (q (q (w 0x82c1574ccd97ee 0x330e0b08cc2999f 0xd22668c2fd0711 0xa0c5e74cd3805a) (w 0xa0c3214cd586ea 0x1c746434cd79912 0x31be6378bd099b3 0x1b5266dc2f906e9)) (q (w 0x337653f850d0a9a 0x337e5ea8bd7195d 0x1eea670c3af0715 0x2c3e6800f0022) (w 0x2c3c647bb8f9a 0x338e4528011001e 0x742672c24f16d1 0x2012673c0110016))))) (q (q (q (q (w 0x21ec008800f0016 0x21f40fb883e99d3 0x33b6221887699d7 0x33be08e810f0f8d) (w 0x33c63bf85911019 0x3c008800b1019 0x5fc02f807a99e7 0x53c3ef405f830a)) (q (w 0x1f04088885499eb 0x1efc088884099ef 0x2f9c41f4cf999de 0x3c0094cfb9096) (w 0x33ce44a8cf299fb 0x3c008800b0ee5 0x7dc5c24cff9142 0x340e26c869a9a03))) (q (q (w 0xfb4682c0990925 0x342608e83389a0f 0xa6c14b805516f9 0x34361f684929a17) (w 0xf22687c239052d 0x68c1e34d118576 0x120c33c4d1386a2 0x48c09381d08907)) (q (w 0x345e04c88769a2b 0x1f2220fc41f0c41 0x2343834d198346 0x347604381929a37) (w 0x123c1f68443115d 0x8b416d4d1f8922 0x1f3a690c0cd0192 0x14742b94d238346)))) (q (q (q (w 0x81610282ac9a4b 0x56c693c0870321 0x34ae12188ca9a53 0x2bba696c59b0e9d) (w 0x1ac43734aef86c2 0x2a0e1d18a829a5f 0x1a2c34384b918c1 0x12e432f85c49a63)) (q (w 0x34ce2a885570ea2 0x93269ac2871791 0x166c3a84d3780aa 0x34dc14d4d398b3e) (w 0x155c5114d37852e 0x34b62cf8d2c9a77 0x80269ec2bb1055 0x34fe14b8299003a))) (q (q (w 0x7fa6a0c2fb0715 0x1acc36a4d438042 0x2c0a698cd310aa2 0xf244788397072a) (w 0x57c48a4b038576 0x1b5c37086869a8b 0x1c143948d3e8dc3 0x34fc28788e29a8f)) (q (w 0x1c142a887290b86 0x90c58183970ea2 0x23c41af835b0792 0x35261af8a7e9a7f) (w 0x17fa6a5c07f0949 0x319e30b8a3118ce 0x7fe382872903fd 0x29fa4a9c09d12a5)))))) (q (q (q (q (q (w 0x2e526a6c5510aae 0x82c1564b958472 0xf1c58885c29a9f 0x35460ab86fc9623) (w 0x1a6238fc71f15bd 0xb344044adf89ce 0x6ac1e34d5385a2 0x199422686469aab)) (q (w 0x356626b85d49aaf 0x35626adc15b06f1 0x16ac6044b5996b2 0x28146aec5d50ba2) (w 0x1e9c3f28d5f951a 0x6ac0d3819d110a 0x68c3e38889032e 0x358e1788d5a9ac3))) (q (q (w 0xdec235c07f08d5 0x1fc1564d658322 0x35a60f682a89acf 0x1bf26b5c1ed054d) (w 0x13245024d6d8232 0x35c63128be29adf 0x1a6a6b9ca6510e9 0x331a21bc4370862)) (q (w 0xbc5b14cc78972 0x35de0dd85d09aeb 0x20a26bcc9270b9d 0x35cc3d34d7b8b22) (w 0x35f615883c89ae7 0x1bf26bfc7290e09 0xdf4089811900aa 0x1c140ad88d311ee)))) (q (q (q (w 0x221c43383cb069e 0xac442082f1100e 0x36066be8395072e 0x360e42a8d631081) (w 0xdf411c842111ed 0x215442082f102b6 0xde2210c8551b02 0x30242eb4d81829a)) (q (w 0x10866b084209b0b 0xdf26c3c6af1349 0x147c0c24d8982ba 0x363628e86f49b17) (w 0x17442e9856b1811 0x18061f286009b1f 0x1a644ac847f07c5 0xd540f783349b23))) (q (q (w 0x365624788749b27 0x1c146a8c1531aa1 0x35b60898d6c9b2f 0x1ba26ccc58f12d9) (w 0x90c1bb4d9b8b1e 0x1c1c1208d8886ef 0xdf2120c6ad01b6 0x9040f582431aa2)) (q (w 0x7d40eb87050e4a 0xbc419b8b851b26 0x201c44388671a02 0xe5c210882b1082) (w 0x24bc42a8d83072a 0x7ac35a86a88483 0x346a210c77703ae 0x198c34c4d1b8126))))) (q (q (q (q (w 0x223c3d384e71b07 0x362615882bb0572 0x3642545c4e71515 0x135434d4d918a36) (w 0x367e67c83369b3b 0x36626d0c9250ba1 0x22444428d998736 0x110c5014da390aa)) (q (w 0x306e26f8c1a9b4b 0x369e16b82d51011 0x1e9a6d4c15b1ac9 0x16245014dab810e) (w 0x21541688809007a 0xc8c18f86f29b5b 0x1f1c61a8aa69b5f 0x20c08f4aa7910a))) (q (q (w 0x1ab40c7819101b6 0x36c631c836f06e6 0x35426d9c5db0d59 0x1c140c981910046) (w 0x17fc155861b00fe 0x7b411c823f1852 0x255c3258c6b0c72 0x36d62ed81e10606)) (q (w 0x312403f84971b29 0x360c5f189570952 0x198c320843b1b5a 0x18e26cacbdb1112) (w 0x1aa42e2836f14de 0x1bcc37b86af0b12 0x36c26d6c3930dba 0x1e2c38d8dad0c96)))) (q (q (q (w 0xe5c1af870b03ae 0xf241e587a70606 0x221c15882d31aa6 0x223c120832d100e) (w 0x98c154471b90aa 0x36c61018dad987a 0x176c38d8db51012 0x2a9c0968d95111a)) (q (w 0x1b1c4d4888b17b6 0x201c444888710ce 0x223c120888510aa 0x1a644be80b48e37) (w 0x1c6e38d8da2954f 0xb041ca870b1a65 0x2452699c6db058a 0x35fc6334d958242))) (q (q (w 0x176c16282c1072a 0x221c44583cb078e 0x2154120832d100e 0x36d61af88ec9aff) (w 0xe541e58c130972 0x36de1e48901072e 0x18c442a8807110e 0x185c6998d549b73)) (q (w 0x34cc1de8da89a67 0x18c4403888710ce 0x222c6dc888b0562 0x2214363882b10aa) (w 0x34c2699c6dd0482 0x34c61e48901097a 0x1c7439585db18cd 0xcb440388870582)))))))) (q (q (q (q (q (q (q (w 0x34c41ad835f0482 0x35fc30b835f06b6 0x201c44388671116 0x34cc44686c7110a) (w 0x20ac38d8da30482 0x2654641899e8e37 0x368c331828d03ca 0x9e45904c678e36)) (q (w 0x267c320806f04be 0x1c6c1468c67132a 0x26fa12fcda30cc6 0x1b1c12f4c6789ca) (w 0xaec6db425f8482 0x221c40386dd0c62 0x97c447888b10aa 0x320e4428da30e36))) (q (q (w 0x154435385070b85 0x1de43a881eb0d66 0x240458184b9097a 0x223c15d8c830bea) (w 0x221c433863104be 0x1c6c4428855100e 0x2bee57d866084bf 0xf2c1cb839506be)) (q (w 0xfa43a54b038792 0x1e1c2fe88750a06 0x185426c84df07c6 0x1a644be87a70cc2) (w 0xac415c82b30d2e 0x18f432584631606 0x219c33d85db183e 0x1b744038889110e)))) (q (q (q (w 0x2c0e42a888b0486 0x240425c84bd1a7d 0x219c581888f0576 0x9041968807110e) (w 0x2c0e4468855110a 0x2c0e58186c70481 0x2c0a641c43b093d 0x97e38d8da304be)) (q (w 0x1c2c231878b0cc1 0x1a2a38dcc1f0c7a 0x176c31e4b038c2e 0x22140d5825e9a63) (w 0x2b3c1588da884bf 0x20ac42a88910736 0x1a643258d2e9a67 0xae444787a709ce))) (q (q (w 0x97c56782b10576 0x34cc44888550736 0x34ce04c88f69a5f 0x357c331866909d5) (w 0x1bdc49185d313e2 0x1f943e385b10376 0xf2c1c9839906c2 0x223a69fc8890792)) (q (w 0x1bd433186af197a 0xef43f285b10dee 0xac46b283930732 0x97c363888b1a7e) (w 0x90442a815b1a5e 0x248c6af8d729acb 0xd843f287c70376 0x2b6e44483cb15b6))))) (q (q (q (q (w 0x10ec22186ff10e9 0xaac10582391a62 0x1fc56d82b1055a 0x56c12f888b11ee) (w 0x1b1c1208d2f10aa 0x34c61208d65111a 0x34bc12f8d891a7d 0x34fe42a8d311056)) (q (w 0x23dc56d8d1b1549 0x219c1be82eb05ea 0x56c1218807110e 0x359631383e295b7) (w 0x223442a8adb04bd 0x34bc698882b1a7e 0x185c4008c1284bf 0x26c62d889b09003))) (q (q (w 0x97a56dc1bf1b1d 0xd8c629425f9ac2 0x34c61a987dc9a5f 0x119269fc4f51309) (w 0xae44cd4d738112 0x362655c83369aff 0xeea6c7c8330715 0x368e1c5839104f2)) (q (w 0x170a6d4c7071549 0x2a41564db792ba 0x36ee15680aa9b73 0xac403f81ed0526) (w 0x127e1f2849e9b7b 0xd3c6dfc2c30795 0xeae3a183aa9b83 0x29c4db4743860e)))) (q (q (q (w 0x371602381409b87 0x33126e3c34d0e09 0xbe41dd4cc584b2 0x372e02c829c9b93) (w 0x2b426e6c0890325 0x2a41574dcf89ea 0x374e2a485c29ba3 0xbfa6eac14f031d)) (q (w 0xb2c1554dd781ca 0x1e41f14dd9849e 0xd4c1b087be9bb7 0x377e51687d49bbb) (w 0xab26f0c1111751 0x339a6f1c2cf0406 0x11343224ce7801e 0x14ac2c146458cd2))) (q (q (w 0x4400781628cd3 0xecc1d78cf29bcb 0x37a60fb829a9bcf 0x141422f809318ad) (w 0x160c2c28ab509f6 0x16442e285c30836 0x37ae3f28c57829e 0x315a6f6c75507ed)) (q (w 0x1fbc451886f102e 0x37c61f2882e9bdf 0x19a62e18669031d 0x170c0c7857b0a61) (w 0x37d625985c69be7 0xae46fbc3530f3d 0x1ed26fcc3c9078e 0xea445c4dfb8b1e)))))) (q (q (q (q (q (w 0x1940b14dfd8fe2 0x38060a787f09bff 0xe42701c6fd0f09 0x2a92702c81519ce) (w 0x16743a84e078e9e 0xe84385459d8b42 0x381e1ad8e068b43 0x329a334c15b0cd1)) (q (w 0x360c3f74ca78772 0x179c36a4e098fe2 0xe5c0eb4e0b8bd6 0x38363a7835b06be) (w 0x3f62ce80fd078d 0x1d1a1b9c3730531 0x11a45664e0f82aa 0x1612566c6e50dd2))) (q (q (w 0x38462c685c508be 0x37aa709c2530719 0x37ae4338887100e 0x6026a2c1611a89) (w 0x1c64b4e1580ee 0x3c6588ce0992f 0x38665418d389c2f 0x33f6005801119f9)) (q (w 0x59270dc31d1029 0x213a70ec0070012 0x56c41d4e1f945a 0x38561dc8e149c43) (w 0x30862428b611841 0x4ea711c10302f9 0xae46954e258202 0x1d2c3b084c69a57)))) (q (q (q (w 0x229c4388da88ec3 0xd9455e4da98576 0x1c5e38b811e957b 0x389e0e481c70539) (w 0x340a714c2bb1335 0x2032715c2d70c4e 0x2272716c16102be 0x14343454e2f8d62)) (q (w 0x38ce18786e69c63 0xa6271ac0730191 0x199c145423b8476 0x602333c07704aa) (w 0x13d43754c219842 0x146c291813c8dd7 0x38e61f686029c6f 0x220271dc0550e0d))) (q (q (w 0x5f271ec87f0c9a 0xeb44044e3f9192 0x390e1a9883e9c83 0x1dfa722c3530ae9) (w 0x391e007800b0022 0x1dd2511c5471445 0x3926007800b0022 0x206c45388711239)) (q (w 0xac403f80cc9c97 0x393e2c587509c9b 0x394634b828717a1 0x31a729c58f116d) (w 0x13bc3a34e558506 0x111c21f84af03f2 0x2e9c27c8c290a5e 0x10fe1f685491a0e))))) (q (q (q (q (w 0x6343848e110ea1 0x13e604680930316 0x292a683c9951331 0x16445064e578486) (w 0x2c8e27a8b229cb3 0x56472dc4490b0d 0x397e13b8ce69cbb 0x39643ef4e61845e)) (q (w 0x7dc6314e6390be 0x21fc58c88ae9ccb 0x217465e88609ccf 0x218412188b49cd3) (w 0x39b647b88629cd7 0x37ca737c09910a5 0x39226f9c54b0222 0xfb44584e499152))) (q (q (w 0x187c0e38b9c9ce3 0x2e7615e868b0536 0x33f2739cd3310c1 0x156c3ea4cfd8f5a) (w 0x36de2dd8db69ceb 0x220a73bcde10fa9 0x31a273cc7e30b46 0x31a62e385c30b1e)) (q (w 0x39ee45c85a30fe1 0x39f63ea854b1121 0x39de4488e771105 0x1ba273fce3d1105) (w 0x412740c8911922 0x3a0e0bd81810a46 0x3232742c6631909 0x56c4314e879332)))) (q (q (q (w 0x15de1ee85769d13 0x39e42e384b31cf5 0x39ee30788b89cf3 0x22da73cce790b85) (w 0x1d42745c8630486 0x3a3625c84bd0aa6 0x32c445688e31141 0x238a747c2f91c92)) (q (w 0x2fbe47387b317de 0x32ca748c25d0c91 0x39ba659c00f0016 0x3a4e0c9818f02b6) (w 0x1b6a0d6c1ad17ed 0x38c43444e958c2e 0x2e760108b9c9c63 0x8424cec6171339))) (q (q (w 0x32d45d04e97806e 0x13044ea4e99916a 0x55c0a98b9c9d37 0x13040c981910536) (w 0x26740d48087057a 0x2e760f88296933b 0x206c4538c570fe1 0x15246f54e9d90e2)) (q (w 0x391e3f58e469d3f 0x13a750ccb90c91 0x13e06380cd0862 0x32724f0c47313c1) (w 0xa242414c9d8512 0x120e1ef892a8513 0x255a333c2d50ccd 0x794590492b98e6))))))) (q (q (q (q (q (q (w 0x2a160e48a8492af 0x1c7a590c1c9196d 0x6e45ac471f8bd2 0x32de0dc8d5e96b3) (w 0x2bea68ec1a71a39 0x72c1724afb8bd2 0x31161ed8c4485cb 0x3642333c3b10ccd)) (q (w 0x67c6ea4d5f98e6 0x315e0cf8c569b23 0xe2a6eac4b5091d 0x27244714ea383a6) (w 0x22c2752c88110fa 0x13045f74e999d32 0xf34417886697df 0x223c65a89e69d4f))) (q (q (w 0x74c1c849e78fa6 0x3aae13e8ce69d53 0x16dc1eb847913b9 0x7a437b86f30a42) (w 0x3ab60f683488b6f 0x2262757c27704c1 0x4246474eb18c9a 0x3ad62a787949d67)) (q (w 0x15ca75bc33d0711 0x1f7a2b9c5d514ba 0x183c6404eb98b32 0x362c2e84ebb8db6) (w 0x25744b64d8b8b56 0x66c55a4ebd913a 0x3b0650285d49d7f 0x2c2e2e8856b1615)))) (q (q (q (w 0x20962ea88250ae5 0x2092761c4b7174d 0xa1c644482593de 0x3b1e17e81d29d8b) (w 0x215a75dcebb1cf5 0x2cea42ac8550a92 0x153c3e74b3b800a 0x1ac43ea4ec99116)) (q (w 0x22cc63a8c289d97 0x31bc4954ecd916e 0x10de21b804c98df 0x2242767cecd1121) (w 0x31ba768c89d0a92 0x9459f4c339866 0x1745424b3f8bfe 0x35a66b485fe80bb))) (q (q (w 0x25b2769c2a10945 0x29fc50e4eb99d72 0x3b5649286f6943b 0x3b5e404854919e5) (w 0x3b6644785491135 0x27d276dc6b514e1 0xf945184edd8352 0x2fbe5f785c69dbf)) (q (w 0x218c430842310b9 0x234430b8b909dc3 0x233e75d88cf1cea 0x23c273ac1d11911) (w 0x286473c4ee386c2 0xd846ef4e7982c2 0x6ac2dd8c35119e 0x29463c84a4919f))))) (q (q (q (q (w 0x127e254849e9bbf 0x246a467c6c9119d 0x28b2772c7730846 0x128a773c8b90356) (w 0x39e41c6809f00de 0x37d425483931d4a 0x39e62e38d1117de 0xe4c1a48b9519a1)) (q (w 0xaec75d8d110696 0x3b9409082fd0156 0x6ac05588cf1cf2 0x334655283c8972b) (w 0x170c69c8d2d1506 0xd6c36a86190356 0x22c465a8e7b06be 0x206c43888a71172))) (q (q (w 0xe1a5cac0ab172a 0xac474783c90726 0x255450c8dc31bb2 0x37d4254809d1d4a) (w 0xe1e12b85c717de 0x10ac67f80f70281 0xf94208894d084e 0x7b41018dd9094a)) (q (w 0x12a47528349014a 0x171c5f78df50696 0x1b2409082fd1d76 0x233c5ca83871dca) (w 0x3b621c3cee70356 0x352436b48cf8d92 0x324451486171022 0x3b4440388671116)))) (q (q (q (w 0x15442a485bb0d92 0x1b246b04b958aae 0xe1c4678549172a 0x1a0437343878b76) (w 0x22cc1cd8acf0d62 0x2d1c1cb83c8972b 0x143c3a7875103ae 0x185c46088c311c6)) (q (w 0x12e425e8e0b172a 0x171c2e1835f06b6 0xe1c77081ab1d76 0x9c40d583c8972b) (w 0x166c36a86e714e2 0x3aec4b6835b0b3e 0x32d445888711036 0x3b845ca88b90736))) (q (q (w 0x1b2412f4b95870e 0x2e546a4c54917df 0x27c6464387870e 0xe341d98e16972b) (w 0x37161b28dc4991b 0x323664682531c2d 0x385e60a864b0df1 0xf2435785890726)) (q (w 0x39e615d88e30b86 0x1fb2747cee30f9d 0x204c436889f18ae 0x15242ad8c2c9d4b) (w 0x9741298cda9dc3 0xe1c66dc38d0716 0x3b9e1c98d109dcb 0x3a8a772c0ab1dca)))))) (q (q (q (q (q (w 0x36466c8877f076a 0x2fa609081d117d1 0x143c25e84f90531 0x238c2e185c7022a) (w 0x1dbc0e287451b22 0xe2c11c82fd1876 0x2ac15d8833071a 0x1dcc17e8d8e838b)) (q (w 0x71605582bb038a 0xe341c582fd03a1 0xe1c77281c49b1f 0x1abc2c48e16838b) (w 0x364605588e30b86 0x2ac0b08ea51dce 0x3a9270bc1c5070e 0x3642751c77302be))) (q (q (w 0x2ac15d8ea31066 0x7161c381c51c2e 0x363a6c8c1291b29 0x2ac15d8ee51066) (w 0x385e3648dea9b2b 0x37aa751c0ab02c2 0x3a8c61d86c902be 0x2ac0e285491b2a)) (q (w 0xed466d41c58356 0x26421f4cdb9d3a 0xe1c66d80aa887f 0xed474e4cdb838a) (w 0xe1c0558cdb1b1e 0x58474e4cdb838a 0x57c74e4d958156 0x2ac66d8d950eea)))) (q (q (q (w 0x21720e2c1ab038a 0x12f47274cdb91a6 0x171c2e187091b2b 0x3482727c55b0216) (w 0x3a760dc80731c2a 0xcb47708e790155 0x256a751c0ab1d1e 0x17a4630495b813e)) (q (w 0x2304461835f06b6 0x24044788c150972 0x318630b82bb1a22 0x39e673c85510aae) (w 0x12a443e809f1d39 0x171c6fa87af0b12 0x21b4055899d0b86 0x12457a8e14933b))) (q (q (w 0x1fb274ec0c91a42 0x21746a48aa1133a 0x2ac1968ea31cf2 0xf8a4cec387038a) (w 0x134c2668af51c46 0x1336039809f1d3a 0x171a269c1ab1339 0x47c2a486691b2a)) (q (w 0x393c38480050e32 0x384447b8093011a 0x238a38cc15b11a6 0x12f463085510d66) (w 0x4ea4cec2bb1606 0x2aa550c0f50372 0xcb438c4c61933a 0x217444f886d1026))))) (q (q (q (q (w 0x714630877301a6 0x42269c0ab09a6 0x2bd470a817f076e 0x1c6607a80470092) (w 0x23c2269c1ab09a5 0x162c25e874f14ae 0x171c7088397072a 0x204c0a38d110b86)) (q (w 0x267442e889f10da 0x35240e280ab09a6 0x2e72269c1ab038a 0xc1c06c83971b52) (w 0x22d47358e5706f6 0x56c45388711036 0x6e4266499d90c2 0x23842e288d111e6))) (q (q (w 0x1ecc4ce895b0952 0x23e469488810126 0x2ac2dd8e7311a6 0xe1c02888611152) (w 0x133626988b1038a 0x6440498b3d1339 0x51c02880ab031e 0x1334458806b00da)) (q (w 0x170a266c1c509a6 0x1a7a468c8f31a92 0x18642e386d5082a 0x161c2c584f91a92) (w 0x26743188a1b1406 0x56c049808d1c22 0x206c73988d311f2 0x34c43088a710e2)))) (q (q (q (w 0x71405584cd0eea 0x7160d584d31162 0x21d43f285911821 0x134e5a3859c899b) (w 0x200c43287e3097a 0x37d42e385c31c16 0x221c2698c1089f3 0x21d43f2880710ce)) (q (w 0x13e42a485570d92 0xac44aa83c706b6 0xe341c983b50792 0x1c3c49b44d384ae) (w 0x27d404d84bd0b16 0x13e66fa85c70b86 0x1c2c1e482731825 0xd6c2878751168e))) (q (q (w 0x230c74a88e306be 0x1a7e70586171182 0x23dc27c801b19b5 0x12f434f886d10ba) (w 0x171c2e18e0b0972 0x1c3e0288d4909f3 0x7141c384d3051a 0x12e425e869e89a7)) (q (w 0x133234fc5c70b86 0x1a7c2a486c90dfe 0x12cc50c887c899b 0x1fb42c885c50952) (w 0x1940368161099a 0x134c0e2828d0e1e 0x441a58ca0899b 0x33841c983b3078e)))))))))) (q (q (q (q (w 0x222417e8d8f1b22 0x1b24269c9150f8e 0x1c3e34f85490ab6 0x170c16084bd01f9) (w 0x222a07ec3c90b8e 0x85407e85490d92 0xed41d98ce70fda 0x363c1c88ce10726)) (q (w 0x227c450877305fa 0x3f6387881310da 0x2522387cd490d3d 0xdf41bd82e3160e) (w 0x3544384819100aa 0x1d44088811b0f9e 0x4242768507126e 0x12941f285330a5e))) (q (q (w 0x12f4473887d014a 0x170c6fa84a90972 0x21b4409825f0b8e 0x2286069885d113e) (w 0x47c35183610db1 0x24dc02a871506fa 0x5742c588f90b0e 0x21b427c8cdb0002)) (q (w 0x12e42e1885d113e 0x128c21d85c7097a 0x12a4473887d014a 0x34c14685c71bea) (w 0x352419688a10a52 0xe1c07e870f0ee6 0xe4207ec4cd038a 0x1bfa27cc25905fa)))) (q (q (q (w 0x152461d48a198fa 0x47a4cec7730d3e 0x63c49b801b0e2a 0x221c3f28e11156a) (w 0x15442ab86c9023f 0x230434f85490ab6 0x160a34fc32d0c2e 0x1b24445871589ea)) (q (w 0x57c34f87ed0b22 0x13344ce80d3028e 0x13d445044cd81fa 0x37d4473887d014a) (w 0x3f46a481470b8e 0x714266870f1116 0xed46c740fd8d92 0x3f60d580fc899b))) (w 0x80c1e482b11879 0x95c1c68c8d0726 0xd3f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,5354796319609718360676985978626062),(29,1013422079767593006),(30,1139543212648267957),(34,65289410570967669760229511),(37,954875282531164297),(39,435805674616520401644369838214),(46,247610677356250354299502420008),(47,544755279439118145865691332752),(66,463914747386011655),(85,1425454),(89,30790016974873),(90,9335115476167445512380),(124,527418073891008798754985894024),(125,8117409665079062012051),(126,8855473083909187444833),(143,2386392088558369285859231703453911385681100818),(164,15089733908563463725062),(180,9135411188751258165245873797788206449078548275226),(181,14905460158896376586274),(204,30238516133913),(214,9335151511563211866289),(215,1139531657909829664),(226,8855473083911871971425),(231,91819019944070),(232,94018043199622),(233,98416089710726),(234,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(245,194620672491619),(248,2089335797133173826439968242941962),(249,56631425949737),(254,10846928735012546469894),(255,2069053383298060412922936460328966),(256,10847144912192706764806),(258,792729753027199111),(264,1035923583082487942),(265,1035927981128999046),(285,265738769448411150),(288,117660227911766),(292,10994520702001000833034),(293,10994736874783114616842),(294,10994736881380184383498),(303,14362820694),(304,1053937981860438154),(305,1053944578930204810),(311,1058448728716075162),(314,4612136417976973017117),(324,138554573168781),(347,62129655111721),(356,2271877479334687806636249575604240),(366,131953275027600),(367,14832787611),(370,2028404386284037923462673126735878),(375,14228807835),(379,11289668611578937106450),(383,100067639189650),(384,56221839838157080735432850),(390,1135007165749575709),(396,1139544860908757171),(403,139104060408020),(407,10402136078),(408,9298240006267967611082),(427,63777513332761),(436,12416630936),(437,30789479956497),(441,2250768515762013560846),(442,9335133493863080427692),(443,481918149437308975),(451,9298240003516302147681),(463,1594338046877941842),(469,2515266397298923014271456770277404),(490,14794739153262386675778),(506,12027664488512367419398),(507,12027736546106405347334),(508,98531217821736868208263240),(527,13282160193960348950568),(528,1000287592040393228281851478050),(529,68727060881496),(539,8892123369431062618246),(543,2170472873465546074271616847962146),(549,12175328513094859710474),(562,47832447057934),(565,96768767647759),(567,47830903504921),(577,8892389116998885998797),(586,109408387129442),(591,932356183070220359),(592,508960090112852000),(609,2271877492634163252127011237855298),(614,76471457997153916479946886),(617,344401315966140706357962924903711562268696),(636,8670811988390866796691),(646,309519165997612314212440637474),(648,15235342503),(651,16443400338),(659,139104395952333),(696,123159866687640),(697,8301998717852187885720),(698,819754099772031030),(699,1008925627301560472),(714,2150183021712667094620374800023562),(718,123314123386407213708361757),(720,123616354679154344234074141),(731,626470506366933354369856741532),(741,9335110972568891982024),(750,1917155),(751,1859799),(752,14942313108601580388418),(768,128106460143654),(775,8389328952),(784,13282160193960348811304),(788,131957033582792),(789,131957033582760),(790,128108541313192),(791,131957033337000),(793,563013732277125202),(802,9335110973667195592874),(811,68917073730262514229903520),(814,13429734148749316948012),(815,20605326109425830526890306145717125186),(816,13429788193594314162220),(819,8892389092256384262289),(820,436899747228770336),(821,139103993028781),(825,1135039063399416012),(826,1080994218401956012),(827,1135037413930541228),(828,1135039063399170220),(847,626466575550026991478699548704),(863,16913440980),(864,134706013634740),(865,16443408564),(880,4612194982363979513904),(885,68725987008586),(894,14351864145614343323654),(895,8486466158039661658246),(896,14499438098204019736582),(897,14647012050793696149510),(898,14315123789751604543522),(899,14942159955973048975366),(900,15089733908562725388294),(901,15089887040847405711394),(902,3350793),(906,6174728218),(907,118477903405421912725274630),(908,5132014178744612506526785484234889),(909,1382798666589732142444542366306068702817484834),(910,14499591230488700059682),(911,277331515939561726010775109666),(912,14794739135668052885538),(913,14499591248083033849922),(914,3187043),(915,1058448728581857446),(916,3186983),(919,3350823),(920,3186987),(923,3350827),(924,936862535436583047),(925,3186995),(928,3350835),(929,2515266397298923009767857142906908),(930,80273610948675),(931,2028448957264014187361744988487686),(932,3187015),(933,14647165200672710262850),(934,3219787),(935,14942313105852063088706),(936,15052993570294320398402),(937,3252579),(940,262473514573395310948597170186),(941,3285347),(943,1139531665762648237),(944,2271877489007275099306782794203152),(945,3285329),(951,80273610948709),(952,3285353),(953,1035908187906162790),(954,1080944184179867760),(959,702641815480746012),(964,5906292758),(966,1053922586415644778),(967,9335137998013806002377),(968,114363102478407),(969,391858252860178502),(973,623994626214575619725585899720),(974,14563336217),(989,810742502202212376),(1004,623994626214575619725585907912),(1018,111611974123661),(1019,508960090112991264),(1021,819735405792378934),(1023,837749804301860922),(1024,522479686430548029),(1026,927821796849270862),(1028,963869287847886934),(1030,1008886590141939808),(1032,563013732679909480),(1034,1026919683100868776),(1036,32439351377949),(1038,1085489020191482032),(1040,1135006073687965820),(1042,70730462446173659377959064),(1044,50583038287901),(1047,5906292806),(1048,1008906379874599008),(1049,12683968544),(1050,16617053857906804222975521130776256530),(1052,1139543211440201929),(1066,1008923976758140986),(1110,1135006073687965813),(1117,13429788191944845393964),(1118,1085496717980852429),(1119,132506990485703),(1120,6980165699),(1121,6980165667),(1122,1026940026280878284),(1123,1053956125748215946),(1124,125359158403281),(1125,26391433527313),(1126,1035951067181686880),(1127,1080987068153069657),(1128,72542412189917671668326432),(1129,3959685142),(1130,1058459725644046478),(1131,1058459725644292241),(1132,19441987887311658655405553198144315410),(1133,62126165327889),(1134,123157785346075),(1135,1026940026482163865),(1136,6510280784),(1137,63779258556504),(1138,126456320278555),(1140,1026937277300465809),(1141,1058448728514674830),(1142,2515288693821595256373964144181282),(1143,463901001410535466),(1144,62126165450784),(1145,1080949679992873053),(1146,1080949679992578107),(1147,3959685134),(1148,6510043150),(1149,481917598943272974),(1150,15033565217),(1151,508955691529478192),(1152,508960089575915552),(1153,3691397158),(1154,68723436617776),(1155,6973711533054597242934),(1156,139104596893867),(1157,1139543212648366288),(1158,2028478670243140771177216585777168),(1159,1139543212648317130),(1160,1085491219751624864),(1161,1139513522008596634),(1162,963850593868234838),(1163,55314591967526261657600136),(1164,1085491219751575712),(1165,1134987379708313724),(1166,2028448957264014187371642338213922),(1167,9335079445721628926112),(1168,1040449725382910154),(1169,9335079445721024561305),(1170,1139536065151606984),(1171,1026944424327389391),(1172,16980418780),(1173,1085497268004847784),(1174,963870386218524806),(1175,117659958689849),(1176,1008923976489705526),(1177,123157516910649),(1178,68008792688825782694953014),(1179,14315123807345938333762),(1180,16980418748),(1181,1062978718233223343),(1182,32989308706842),(1183,968388282987126926),(1184,564568667813843078033297686688),(1185,1040432130981970062),(1186,138548934582331),(1187,68722698223645),(1188,1035930179346415677),(1189,62129386938385),(1190,62129319755814),(1191,1053965465020031072),(1192,123155772080155),(1193,842269899086766219),(1194,932347939015483531),(1195,139104395690157),(1196,132505715417264),(1197,1058460275534078091),(1198,138553498763357),(1199,8892371093803075444872),(1200,1040445877024571527),(1201,972895730300797011),(1202,1053956125546889354),(1203,6494024117452704669832),(1204,968388282986643591),(1205,12416630957),(1206,8389361724),(1207,833263249520951440),(1208,65289669010057027776749704),(1209,1135037413930401964),(1210,102816753819802),(1211,1085492869623087313),(1212,2028404384168011861222355525255174),(1213,2170465435547780508135207559380998),(1214,132506990485680),(1215,5906276408),(1216,8892375592454631850127),(1217,481917598876090382),(1218,8389279794),(1219,1053944579265749130),(1220,32439351566358),(1221,12684034080),(1222,9298244509318241714379),(1223,1085492868750647503),(1224,32439284351002),(1225,463924642386993199),(1226,1884387),(1227,129207784136843),(1228,129207784038539),(1229,3691380768),(1231,1139543212648317098),(1232,1058448728581857422),(1233,68723436617760),(1234,1139544862318485724),(1235,53881573171255),(1236,1859767),(1237,57730937856082),(1238,16443449524),(1239,68916704763853643288092819),(1240,1139534413400612981),(1241,139104060407989),(1242,103915594293390),(1243,96218677321870),(1244,1085481323139809415),(1245,9335043396576731594800),(1246,4381495706021261461097490666356870),(1247,1085497268072218825),(1248,1044962122311188519),(1249,132505110683753),(1250,132506722107441),(1251,138548934877277),(1252,138552290484302),(1253,1085491220020134095),(1254,569517102945257209550647640198),(1255,131953073455153),(1256,131951059410991),(1257,563012083009683516),(1258,563012083009585200),(1259,1026942225639637192),(1260,1085485721589465289),(1261,1080963428250878096),(1262,8892393619499203035336),(1263,1103507267595632840),(1264,128657693171867),(1265,1026944424662982860),(1266,8412710712440176369806),(1267,9298239994718128570424),(1268,1085491219147604166),(1269,1049464071731683532),(1270,123709555318944),(1271,1013427577661161624),(1272,123709823721632),(1273,9335137998015148269772),(1275,819734300642893839),(1276,5906292761),(1277,247613398214211335395356065798),(1278,68723235094557),(1279,8855450584058294812829),(1280,563012083009732682),(1281,6174621755),(1282,1026944424662892697),(1283,132502963167313),(1284,1085481865311420441),(1285,6174621725),(1286,58830046748701),(1287,76171219020335037466517712),(1288,134702725243050),(1289,32437740740630),(1290,68725986902042),(1291,7674777888649368625296),(1292,114363102093451),(1294,11419275138694105665279225301307527153371190722594),(1295,846779546028163211),(1296,508966138500882511),(1297,436896997912944672),(1298,563003285641101341),(1299,15089733922307694616582),(1300,8389042208),(1301,51132592922694),(1302,68725987016736),(1303,1058460275534569670),(1304,62129319985222),(1305,14315123789751940145186),(1306,1823994135250690054),(1307,48384350666807),(1308,53332488683545),(1309,114363102478471),(1310,1085491219147604103),(1311,8486466158589753508040),(1312,47832447057946),(1313,130307229155533),(1314,76171182131347189529133243),(1315,1139539913106481325),(1316,936862535235461255),(1317,3959832618),(1318,581901340111485295569820836040),(1319,8892357587952868188320),(1320,47832514355250),(1321,1026944424931295389),(1322,1062978719843991756),(1324,5503533115),(1325,68725986951200),(1326,123709354016928),(1327,851278747542053002),(1328,6174728221),(1329,846779546498138282),(1330,43432856993809),(1331,30239791251481),(1332,2271889873848535090615370251567138),(1333,103366643630131),(1334,792729753094414482),(1335,13429788193594314203180),(1336,259998541189180248672323338274),(1337,1053937981860438171),(1338,47832447057949),(1339,76473450457222095885148360),(1340,1053956675907190982),(1341,9298244509318241714380),(1342,9335151511563212128460),(1343,2535581007851665260734022372622370),(1344,123615875086320927827410954),(1345,15089999657227509891106),(1346,247605539200129040543652315146),(1347,16617114724944771795730637837180223498),(1348,68726658031645),(1349,1085491220019650705),(1350,123708816728209),(1351,1053937981860438159),(1352,123616539322239865447612450),(1353,123159866687693),(1354,1085497266527469600),(1355,1139543212648267988),(1356,9596829722),(1357,30226208005707572233650182),(1358,62871706699349633019265160),(1359,16617155297193130492035750076149219334),(1360,55616380669045303061651592),(1361,32439150051353),(1362,14905419600110645796898),(1363,9335137998564903846064),(1364,563013732679901276),(1365,579425459516329135913662243016),(1366,102816485294234),(1367,5839142937),(1368,463919145969926223),(1369,1139539913106366621),(1370,2147721230),(1371,68727262117917),(1372,103366642786331),(1373,1139544860908806301),(1374,65288746528717261354746001),(1375,2068998919981883390543564107759622),(1376,1085496718383251629),(1377,2028456387322359833842423351623686),(1378,247614305093061503154592694290),(1379,9335137998015013961932),(1380,43432857018385),(1381,10133700634),(1382,20771540470983943131799324541116284994),(1383,68723436552224),(1384,8389279773),(1385,8892357587952868196564),(1386,1062978719844114637),(1387,58830046773327),(1388,901257829432717505183217172523),(1389,1026944424863801489),(1390,1013430876330262673),(1391,1085497267669303441),(1392,58830449516621),(1393,68727060914268),(1394,76473192009122789901680778),(1395,139104060408025),(1396,59380809392207),(1397,8892393618398818992328),(1398,13282178212207149121608),(1399,6510051353),(1400,7674566190327676338225),(1401,103916064104594),(1402,1139536064882999453),(1403,47832715681824),(1404,842273197286178962),(1405,307042983687456028022492430370),(1406,1139543212648243401),(1407,1058449279075721355),(1408,122105197364106410166902818),(1409,62129319837744),(1410,8634044614779057307849),(1412,58829375660091),(1413,8892357587952867737753),(1414,68727060521001),(1415,797232803033186448),(1416,563003285909766176),(1417,1049465718582927530),(1418,1139540462862295197),(1419,792729752825897095),(1420,56630755123279),(1421,1139544862049927341),(1422,30238717460505),(1423,53199119357155448965939336),(1424,247606446115881703097323814922),(1425,50583441170465),(1426,1085463728873414798),(1427,8670987639222433071242),(1428,6174687291),(1429,846779544618852499),(1430,569517707961641409315949715604),(1431,98531217830747915955060808),(1432,1139539913106686157),(1433,1058449279075868826),(1434,936862535503929483),(1435,1058470171206344843),(1436,64383048328715367900954771),(1437,1338782651207984607975840436797446),(1439,17282053281010712182678097677928431687),(1440,463924643125338182),(1441,1008927826257715356),(1442,1040445326933483655),(1443,15089945614031377539106),(1444,481939041164943371),(1445,8892380109248801398926),(1446,932356186829086859),(1447,8486322025257252274310),(1448,262466865186225991416331493382),(1449,8633913992245169733770),(1450,1085463728604979342),(1451,8670987641421523443850),(1452,8412728721337704718481),(1453,932345188155047969),(1454,109413622153383),(1455,932341891634348177),(1456,8117414157133615882380),(1457,1049465169229701254),(1458,7637771781922016583734),(1459,1040428282691272873),(1460,103366643761299),(1461,1085497266528559277),(1462,968388282986668167),(1463,1085481323207401670),(1464,130299309342762),(1465,134702389682322),(1466,1085497268004839597),(1467,76170591286032248228020298),(1468,98416425255046),(1469,563013732276863021),(1470,16616688737389691836617105506075492358),(1471,842273197621723275),(1472,70729023460506175280332935),(1473,564555066033151200969620537478),(1474,32439351566374),(1475,65288783381671362860073107),(1476,8265082711149895884847),(1477,9335151502765642449052),(1478,29922832695026112912244742),(1479,76171182131347188388020378),(1480,8389460024),(1481,9298244509316563935374),(1482,8671005660219421368459),(1483,68917073748281311054004381),(1484,76473081513331774044364999),(1485,1049465171377447046),(1487,1035947225669755014),(1488,63778855903282),(1489,129207784546474),(1490,113259361722383),(1491,463918595744325646),(1492,43433863675926),(1493,48384350765111),(1494,1008892086827352125),(1495,927843788289327131),(1496,1080966175620202523),(1497,1085496717980573866),(1498,8265078190510791786529),(1499,76170628643448889009602715),(1500,508960089509019662),(1501,68723436568618),(1502,163425616307353245215308726278),(1503,837768498281513018),(1504,8412526042313250930856),(1505,6936818044912748675218),(1506,56826413423925238221193362),(1507,842269349062525062),(1508,846779546095444138),(1509,846779546095444141),(1510,9334894774494990540970),(1511,139104060145844),(1512,9298244509318241452204),(1513,8670996648620509708426),(1514,102816753819818),(1515,101716571013289),(1516,6862977020473640075402),(1517,1139543212312354989),(1518,842269349196808334),(1519,8892375604000980631728),(1520,1008908581582118970),(1521,1139543212648366256),(1522,58829241442374),(1523,58829241442318),(1524,56524034268953357002555526),(1525,68725986967578),(1526,76170812664974430263853100),(1527,12483747926),(1528,9298172441827256565916),(1529,7600878270131204579382),(1530,1035927977034801206),(1531,9335151511563211866284),(1532,1058470170803527855),(1533,1053969871657287846),(1534,138553297805468),(1535,1135030814645682332),(1536,123709823385689),(1537,623994626140594960057253593254),(1538,792729753027223687),(1539,788223404620783751),(1540,1026944424327389329),(1541,1139544862318485692),(1542,1085496717980590253),(1543,68727262249019),(1544,508960090381475872),(1545,62129655570480),(1546,62129655570479),(1547,65289410570967669760229521),(1548,58830046748698),(1549,1085492868750647441),(1550,131957033476264),(1551,486447590205251631),(1552,4787193422950786419182440184782988),(1553,1013423729169260689),(1554,9335151509361906786461),(1555,53330005327897),(1556,58830784872486),(1557,837753099548024890),(1558,83568655515672),(1559,963870386016690230),(1560,131957033410728),(1561,76171219020333935337275560),(1562,123159664853081),(1563,1135035757279961163),(1564,5839077402),(1565,824239005419749462),(1567,626471413208890032881357258924),(1568,941344690761965702),(1569,626464157735231702525732356240),(1570,1085491218744606873),(1571,1085491219280551951),(1572,128104850071694),(1573,9334899240155627520048),(1574,8855364996965891448886),(1575,918845935957803149),(1576,8412728725739174199456),(1577,65288783476248604570755208),(1578,927841582420713487),(1579,3689785700192803373085),(1580,9335156008563756302517),(1581,70428415323580756971954324),(1582,1080994218401956011),(1583,1582191371073917348503010435743750),(1585,58830852251686),(1586,128106460790951),(1587,1085497268072161425),(1588,9298086833844199817248),(1589,8744810635517526139046),(1590,130305752514731),(1591,76171219020333934464827560),(1592,15772459214),(1593,16175112368),(1594,9298194954321929101383),(1595,72846488521905530851418279),(1596,579425459516324627911827079302),(1597,69521130766643865874161798),(1599,936862531476668442),(1600,1135033558256984169),(1601,936862535235256395),(1602,8707921672960638042284),(1603,14462490573459618586630),(1604,9298240006267967209642),(1605,1053968764226060393),(1606,76472970648196653763477643),(1607,1008923970718334998),(1608,138552827355222),(1609,58830449401898),(1610,1035945026109628550),(1611,10470252679),(1612,85772310077578),(1613,1058442681200779430),(1614,130302598029450),(1615,927826745054322822),(1617,8707921672962181816463),(1618,72846488553454369823391887),(1619,1139543211641249949),(1620,7785431127),(1621,8892393620598513311920),(1622,8412728729038313152669),(1623,124806650757288),(1624,8412557571359201657000),(1625,1026919682631073959),(1626,138554572185712),(1627,1026944420635943057),(1628,914334090999971996),(1629,62129588461638),(1630,63779258556472),(1631,1058449279075877039),(1632,16913440985),(1633,6899906541816393212043),(1634,8670811983992216232071),(1635,18777373921608059924081185396179214370),(1636,5838675990),(1637,68010194884602205730046104),(1638,9335133493863080468652),(1639,824254950485901447),(1640,122105197400136856654594080),(1641,6789226075724599910535),(1642,9335133493863080427697),(1643,9298240006267967250602),(1644,2028374673607142817089751238328326),(1646,20771540473460729425083411451777187874),(1647,8375664084311025746090),(1648,1139513522210095258),(1649,1053941280395296874),(1650,846779546028318867),(1651,1026919682631098536),(1652,927840490828922958),(1653,8486430115490425069607),(1654,1008919573410086987),(1655,117657945169943),(1656,8264843986837359870045),(1657,1008905284121591904),(1658,102265050841115),(1659,963872585039691799),(1660,117659959230487),(1661,8634004068080235757582),(1662,810742502202146832),(1663,1035926881885814886),(1664,463903200970727471),(1665,1085495067438088337),(1666,43435675926575),(1667,129208052473995),(1668,47832514355238),(1669,136123914136696357036982884273683326713862),(1670,463918595677175822),(1671,94011465785382),(1672,62126433886240),(1673,4026982425),(1674,968367938397724810),(1675,1008919572671488015),(1676,123155503644705),(1677,14942159963120948363279),(1678,3154296849),(1679,8634112102244490534926),(1680,594274089419844137426158207116),(1681,126454038577185),(1682,1103501220080320664),(1683,25840670949393),(1685,58827831894033),(1686,122408351372412926619615298),(1687,65288746582760457151651976),(1688,100066027577372),(1689,43434669105184),(1690,8744598960837414461610),(1691,90068884532268669761585190),(1692,123315045737123898500644930),(1693,53331616145440),(1694,963865985352908849),(1695,8389320754),(1696,846779546430816403),(1697,10847144907794660253719),(1698,7896048723000072126550),(1699,16949685320931284596141119062757670946),(1700,102266863099993),(1701,114363102445583),(1702,2535581007852144952641132486262818),(1703,824255500577259655),(1704,14351864159359312551942),(1705,8892294512816187367510),(1706,6510051384),(1707,1085496716705767594),(1708,1013428677307007121),(1709,4027015218),(1710,8412728726285708402833),(1711,1085489020795486384),(1712,14362001441),(1713,4027015223),(1714,8892380107599735521449),(1715,96768768655375),(1716,6494042137346020532322),(1717,792729753094307879),(1718,14351864157160289263626),(1719,8412728726838752960665),(1720,9335137998015349260457),(1721,391856601981779985),(1722,1049465169229701263),(1723,1013430876934217881),(1724,8412728728488490205391),(1725,53331817357341),(1726,11878760480),(1727,30239724142609),(1728,32989308665885),(1729,1139543212648169648),(1730,68917073743777711762178193),(1731,1139543212648267893),(1732,6936817975635126476822),(1733,8301994203254759858316),(1734,1139531666568159420),(1735,6936818045460759527558),(1737,30239925592105),(1739,2028404386283927211470834052063238),(1740,8389402683),(1741,68727262158908),(1742,1085495068646301872),(1743,7896026202246511779890),(1744,9335079445721628868768),(1745,9298001285247925452954),(1746,58830046748731),(1747,8892294512816187121750),(1749,963849490866233359),(1750,8633913992795529773222),(1751,139104060121269),(1752,70729023460506727251017897),(1753,58830784970802),(1754,2515288693821595256376713460154402),(1755,1134992874514612256),(1756,932341891634348167),(1757,96768164479022),(1758,3288653839),(1759,30789077303313),(1760,30239321489425),(1761,932341341543014539),(1762,65288746528713412862705809),(1763,117269494108169190139822114),(1764,76169300347255247863120028),(1765,211690075019395083),(1766,43432856961041),(1767,8389320733),(1768,932341341542989959),(1769,53332488675360),(1770,436892599530430478),(1771,100067639189653),(1772,842269349196734606),(1773,8412670170694258139277),(1774,12215058489),(1775,4746653364357768281388774283362438),(1776,391856601444909081),(1777,824254950418817166),(1778,8412526040113757782171),(1779,9335061411529963667552),(1780,463901001410535438),(1781,7895909078421643583520),(1782,14462706763836066160646),(1783,8633778846318566170656),(1784,13355384919),(1785,53332152680473),(1786,508960090113040416),(1787,100065222270992),(1788,819734301045547040),(1789,1134986277444886544),(1790,1135039057962598461),(1791,85772310036623),(1792,131951865233435),(1793,13466420430076284846086),(1794,8412557569709464420506),(1795,2028448957264014187374391452885026),(1796,76472232728879262314872860),(1797,827480),(1798,2028448957264014187376591147311138),(1799,2028448957264014187361745592467462),(1800,53331481591834),(1801,846779545893945483),(1802,76472675437228434505547921),(1803,6752210945851651383328),(1804,2535548817784198423396314847182882),(1805,1103507265045233832),(1806,12483518599),(1807,9297978721614015414304),(1808,102266795638811),(1810,55617266144289887205113992),(1811,3154403342),(1812,62126098341920),(1813,1085481323140030609),(1814,8264983604474263158880),(1815,138553498443872),(1816,309519165075162510639734587426),(1817,563009331076210741),(1818,62870046285209169762017416),(1819,8154420235271450837128),(1820,463924643528040486),(1821,122406174399872410482499590),(1822,8855491110951476633678),(1823,564566249851307184059699069068),(1824,64684505060910222651138134),(1825,113261912113209),(1826,819754099772031033),(1827,810742502202245148),(1828,1080962878159519856),(1829,594245071879327059109264850984),(1830,7674566190327541407759),(1832,9298244509318241558704),(1833,1135035756072149085),(1834,71635238106271946609098888),(1835,58827831918639),(1836,58830382293021),(1837,58829375225867),(1838,7181320203),(1839,1026919682966642856),(1840,1049464069583937707),(1841,8633913981795178242106),(1842,481942341645951023),(1843,8634112167667177291863),(1844,8855473085557246476344),(1846,1135009369000509454),(1847,927843781712404495),(1848,8855473044873370263623),(1850,623994324019996159026714984582),(1851,76170222770010280138498080),(1853,1135039055009611832),(1854,9298122867041077305433),(1855,9298240005716868702286),(1856,1135024760016257084),(1857,465519862336850895076083253388),(1858,76473450479738993033724076),(1859,8671005666816961405067),(1860,138550948364315),(1861,9298212957725321977899),(1862,1010193227901060130431339872281),(1863,8486186883179006517280),(1864,1058470170803527819),(1865,927843780974084118),(1866,62129319903288),(1867,1035937327380496551),(1868,9298240005718479339570),(1869,4612194984015662809105),(1871,7895909078421844910112),(1872,8670987631525918752924),(1874,1035913683048079407),(1875,14362017859),(1876,6899847980176219652230),(1877,1067478468093370536),(1878,828762948696719399),(1879,1053939631262097546),(1880,8634085101539662078048),(1881,1008923974409388120),(1882,684626314170916880),(1883,846779546699489450),(1884,837755300986978362),(1885,1135039062928457784),(1886,1135030261869445180),(1887,1946296334),(1888,8412728721890614706329),(1889,4169428079254035374094),(1890,76171182140359338062487722),(1891,842273747645841542),(1892,1035945572240769113),(1893,138548666605592),(1894,76170960747889306391732262),(1895,76170960747893709941473318),(1896,1135030265761988697),(1897,7674777890848593273003),(1898,9335115476168519254204),(1899,8265105214309727010905),(1900,1080987070233444441),(1901,289709707295951491680969261090),(1902,62128917250065),(1903,109408991109218),(1905,62125561348121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500204,get4 s2500204 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500204 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4c51184bf0135 0x45438487030ea2 0xe5c538470f8036 0xd845778aa30db6) (w 0xf2470683ca8e27 0x3922450c0b1097e 0x38540668101059e 0x1ecc03981b902fa)) (q (w 0x12a438987d31142 0x170c2e385890b16 0x1fc45388711036 0x23e470888d11a92) (w 0x22a434f886102b6 0x239e02480c891a3 0xd22468c8d11161 0xd8410187d317d2))) (q (q (w 0xecc6aa8e490696 0x363c17e8393075e 0x3f43ba81c5070e 0xd2c0238aa0933b) (w 0xe4c1db8d551c92 0x3d40dc8e1502fe 0x1c4c45087d30f66 0x234c47c858b0212)) (q (w 0x229c438881b11e6 0x170c2e384670b12 0x267443087751a92 0x22c40e2838711a2) (w 0x15c61c438781fa 0xa34447870f0e27 0x63c45388711036 0x162c36481911c22)))) (q (q (q (w 0x233c0a385c30b8e 0x3f40e283870b76 0x75c00d8e3a81fb 0x3f60d580fc838b) (w 0x1c2a1c3ce33078d 0x14940c148cf872e 0xe2c18e86c300c2 0x16241da86f5071a)) (q (w 0x29e2030c5c318d2 0x20bc29387e307ca 0x382c25487d7087e 0x16242c889c71d4e) (w 0x37bc2a485c30b8e 0x372221fcdeb1d4a 0x267c1c8838d1766 0x10fc05548d184ba))) (q (q (w 0x271c3f5869e887f 0x1a7c76848f38b22 0x222444387e504ea 0x15242ab880710ce) (w 0x10fc2dd88f30b86 0x1ab213ac99511a2 0x1c2421fc1cb039a 0x46c08a83eb0ea2)) (q (w 0x1a7e27a8789105e 0x170c2c6858b1c16 0x45420a874691a3 0x204c3c4882f0236) (w 0x162c70585c711a2 0x2dc2468c5c30b1a 0xe3437b88f38472 0x223444885db076a))))) (q (q (q (q (w 0x3a9c2c488d11116 0x20d2468c5c3145a 0x1b9435484fb08d2 0x3b4464883a30c66) (w 0x20d644388671d02 0xe340f088f3179d 0x296a479cc8d076a 0x23cc768858f106a)) (q (w 0x222c444888d0bb6 0x23442a485510aae 0x1441b685bb065a 0x39dc0dc80cc91a3) (w 0x171c51680610952 0x3b442c78e8080c3 0xf2415880610a92 0xaaa030c0ab0b76))) (q (q (w 0x18c007806105a2 0x2ecc66185f10726 0x267c4cc86491d0e 0x234412e864315fe) (w 0x1864ca80fd04ea 0x18213ac06f1669 0x176c41a40618d92 0x15442ab888b111a)) (q (w 0x25742e185c50a92 0x374c48a48d18b76 0x2342479c5bb19e2 0xcb447982fd15ca) (w 0x105446c48f386da 0x34c46cc6a70d5a 0x26762ed84f50a5e 0x394c44888b31236)))) (q (q (q (w 0x3a9c705858b0b1a 0x27d62e185c7145a 0x163c2ed88350b89 0x155c768888b111a) (w 0x20d64fa85490aa2 0x36ca4fac5bb065a 0x13344fa4a1b89ea 0x184364836d11e6)) (q (w 0xf2470383c691e7 0x13d42978393082a 0x1634448881f1b1e 0x28b47538e0b0b16) (w 0x17124fac5c30b8e 0x221c648858f159a 0x15442ab8ed110ce 0x16ec4fa8a238a92))) (q (q (w 0xac470449f58156 0x171c2c884a90792 0x363c1c98e9f0b86 0x23cc31889f5099a) (w 0x1b2405580fd0cf6 0x96475448f380c2 0x16ec41a44f989f2 0x29e41a589cc906b)) (q (w 0x1f8c1e382d10406 0x2c641c98e470952 0x1fb46c78ce10b8e 0x164429382fd0fca) (w 0x16ec2e1858919e2 0xcb41b6883517b6 0x23cc03080fd09f2 0x18427c8835099a)))))) (q (q (q (q (q (w 0x2736479832d06da 0x27342a4855b09a5 0x13e41b6832d106a 0xf1a030c06111e6) (w 0x21cc5f683cb04da 0x28b436d86d90b1a 0x1b2403044d38b86 0x23ce090834880c3)) (q (w 0x3a9c028869f1165 0x21f24e6c58d0b16 0x29e434f885d1a66 0x14441783e50a4e) (w 0x16342c585891d4e 0x382c4e685c70952 0x97c2a48a2d0b86 0x273607e80610156))) (q (q (w 0x2bec139857d06f5 0xd7c2ed8c1f0c7a 0x394c40f88b306b6 0x28b44318e8b09a6) (w 0x27324fac5c30b1a 0x2acc74249cd8d92 0x20bc34f8c751d4a 0x15244ca8051166e)) (q (w 0x16342548ea71c16 0x170c2e385890b16 0x97c2a480ab145a 0x3f403089cd0d92) (w 0x1c3e38788f6939b 0x170c2c6858b0d3d 0x1c3c42e4a5780a2 0x382c3c48a571026)))) (q (q (q (w 0x171c2c5858d1d4e 0x152414680510b86 0xd7c6df470f84be 0x184364870e94af) (w 0x1634450470f939a 0x21cc3da8e6d0b16 0x171c4558863103e 0xf8a450ca2d0b86)) (q (w 0x236441749cd94ee 0x16345f788d989ea 0xcb42e185c70b16 0x176c069885110b2) (w 0x215253bc85d10be 0x1ffc2dd8a770d92 0x2ace72e869e94ef 0x23da583c4f51cce))) (q (q (w 0x20bc59ac3e51a96 0x382c2e38b070952 0x97c2e1858d0b16 0x37c453c4b379d4e) (w 0x1c3c59b8a76967b 0x111c2c34b3780c2 0x1d2437e8b2f02ba 0x20bc0118415126e)) (q (w 0x13d445780d30f12 0x3a9c59b88130ee6 0x171c3878a7704be 0x170c2c6858b1c16) (w 0x1846a486c900c2 0x1c2c03f823a82bb 0x12943a8874f154a 0x105463a835b06be))))) (q (q (q (q (w 0x21cc41784d307ca 0x12a44558863103e 0x171c516858b0b1a 0x255a11dc5490b86) (w 0x21ce742899f04f2 0x2654439823b17dd 0x3f40ae80610156 0x8ee2ed88d882bb)) (q (w 0x21743ff899d10bd 0x20bc59a880491b3 0x171c25487731632 0x11d44ee499d8a92) (w 0x29e424e83d707be 0x2c1e7058b0694ef 0x2c1c4098e5d0df9 0x105449b8a771cce))) (q (q (w 0x1e2441783e50046 0x34c70584a909ea 0x382c75388d9133a 0x170c2e3858b0b1a) (w 0x97c2a480fd065a 0x228246cc0610e1e 0xf9463a84a5014a 0x171c51684a9105e)) (q (w 0x366448d499d8a92 0x26740ae47ff8ffe 0xab24cec06104be 0x115c1688203194a) (w 0xf449485270022 0x170a583c6630c82 0x7445838b358b12 0x23644ce8bdb133e)))) (q (q (q (w 0x1c3c030825f0a92 0x1864ca80fd02ba 0x5761ee84cb1399 0xdea030c6c900c1) (w 0x80c15444cb848e 0x287c6c7470f85a2 0xc6618e831891b3 0xc76213842b0281)) (q (w 0x12e313804b0871 0x2ac2e185491c2d 0x246a215c161138e 0x57c6db499d945a) (w 0x23424cec99d143f 0x1b244ce85491a8a 0x10ac1b68061065a 0x35244fa442b80c2))) (q (q (w 0x3f433d842b0156 0x1840b08db68857 0x1b241b6883491a3 0x234619688d1106b) (w 0x16ec76889470fc9 0x29b415886c90a92 0x184006806b02c2 0xcb441a88d10856)) (q (w 0x1bfc5168ece906b 0x19415781ed00da 0x1b24030806b0856 0x3b3a468c8351a92) (w 0x28b445084a91bbe 0xd2c1a481ed0b8e 0x39c075842b09a6 0x18441a88d10ffe))))))) (q (q (q (q (q (q (w 0x10ae41a8d490d92 0x246c48a84f517d5 0x26544cb8147143e 0x19ec2dd86c91446) (w 0x18421580fd0c62 0x22cc389869e8857 0x644516858b1d4e 0x170c2e384671c16)) (q (w 0x184215825f028e 0x10ae2158d490d92 0x3a9c3f2869f0fd9 0x171c233858b0b22) (w 0x382c36484d38b86 0x2aca3ffc05102c2 0x170c27a8e110b16 0x1dbc3a28773122a))) (q (q (w 0x51c3ff878d0d92 0x265c0e8474580c2 0x18407e8745133e 0x1fba3a2c42b132a) (w 0x16443f287ed0476 0x134c00184670b16 0x170c2e38e0b0d92 0xe069836d065a)) (q (w 0x267c1c185b7179d 0x57c00189950cc6 0x18407e85bb0e8a 0x36c2c140038856) (w 0x1f9408f8591031e 0x58408fc6c910ce 0x1840a3832d1876 0x155c2a8855b0a92)))) (q (q (q (w 0x57c08f423b8006 0x1840a3832d0476 0x155c2a8855b0a92 0x110c43e40038006) (w 0x13d4733869f0b0e 0x10441eb8b3c823f 0x396c08f423b94ee 0x3a9c11d84f51cce)) (q (w 0x171c23384a90b16 0x35240a38e0b0b86 0xc12f80fd00c2 0x152459a411f8d92) (w 0x1b240e8825f160e 0x267c439899716ea 0x2654030811f0cc6 0xe00180fd0856))) (q (q (w 0x18603680650dfd 0x1e5208fc49708ad 0xa0dac1b7036a 0x176c64940038356) (w 0x10ae0528b248477 0x3ab224bc4d90949 0xbac0f844d38696 0x16de11582e08ab7)) (q (w 0x1a7e10580a916a5 0x2e823a2c1a30f89 0x15944e6476f9392 0x17bc4c647ff8ac2) (w 0x17bc3ec479b8f36 0x96416c47d994f6 0x17bc2f88694906b 0x2346214840e9143))))) (q (q (q (q (w 0x246e4f1847b15cd 0x278a4cec44d13c5 0x267449089dd0cca 0x240a4e6c9cb0aca) (w 0x153c3e249f583ee 0x21344fa88b0943f 0x1ecc0d987d293eb 0x76e0ed8e749447)) (q (w 0x76a559c4030a79 0xa0403e41db83aa 0x274a03ec0c9019e 0x27d441b49d38752) (w 0x252e4a5884c906f 0x1a5411782771069 0x224241ac6990c86 0x1f94446888f13a6))) (q (q (w 0x27d612b8b4e93a7 0x1e5a583c8a907c5 0x1ed259bc1a7033a 0x6ac43b4b3d8112) (w 0x2dc60d5889896a7 0x1ea25cec1a30f6d 0x6ce0da87c90366 0x20720dac1f70539)) (q (w 0x11fc4ee481d88f2 0x30643d8447f88f2 0x2e760ce8b9c9743 0x28025f4ceb11135) (w 0x6fc2ea4beb8886 0x69c3d24bed89c6 0x6ac0ce87e69877 0x3d4091813c987b)))) (q (q (q (w 0x31a6331897c98c3 0xf125a1c3d71685 0x7b401c4c758576 0x32862b2892498fb) (w 0x1fca661cddd0795 0x7dc3cf4cdb833a 0x83c58b4cf18f5e 0x57c0e88a6c962f)) (q (w 0x159c2ea4d2982c2 0x352e0af81d49a93 0x220c43f8e3d0c71 0x352e0b08d4a9b23) (w 0x20126cacbe91139 0x2f22402c16102be 0x36a61e382b10726 0xa620bac1750711))) (q (q (w 0x69c5324db3974a 0x36fe1588d0e9b6f 0x372645881f71099 0xf2a6efc3130755) (w 0x1d4c3c34da99b52 0x198c05a89dc8ea7 0x139c59b4deb9272 0x35aa6f7c1970baa)) (q (w 0x64c19c82b100fe 0xb41574d6b8796 0x381e17e834103a6 0x2aaa667c02d199d) (w 0x135434c8a3f08ea 0x382e15580aa9c13 0x84a0a8c1510b09 0x2952706c2ab005e)))))) (q (q (q (q (q (w 0xaaa26dc4db0d1a 0x22326bac2a91aea 0x33d268fc4431a3e 0x381270ac18f11a6) (w 0x2247614e059bca 0x388e12c8ea09c2f 0x5f2145c24f0515 0x15643a84e3380e6)) (q (w 0x357c2ea45538aa6 0x38f604c84909c77 0x391e255858d0b89 0x1d1a727c14d0321) (w 0xa5a72dc50701be 0x8645be4e678432 0xa6406b80590042 0xc2c0c981910536))) (q (q (w 0x1c2c541838696fb 0x19bc5b543879a72 0x2ade2d18ab696d7 0xf226a3ce671a8d) (w 0x63a733c3cb16fa 0x356085812f01aa 0x4cc0818c1b0191 0x2bd460d88e69cd7)) (q (w 0x23240a248e78b66 0x23240684e7382fa 0x3040c24e75827a 0x39de0a381948183) (w 0xdf271ac09f1c69 0x1b142074e798486 0x3a1650285d69d03 0x47a74ec3a91a21)))) (q (q (q (w 0xaf44654e9f88e2 0xf1c10b8a82857b 0x82c47548cb8796 0x374405381d29d43) (w 0xbf407383909d47 0x3a9e65883909d4b 0x3aa63318c691da9 0x2aa756c31f0de9)) (q (w 0x380c3304eb185a2 0x115e23984569c07 0x2e0e007800b1705 0x128c06580631939) (w 0x1164769826080c7 0x31ea64ec27704ea 0x2a3e1308a8f000e 0x2aa5cccb9914f1))) (q (q (w 0x2aa63dc2431ad2 0x38341544d698552 0x3b0e21d8c389c1b 0x1292767c2af0155) (w 0x2f634c88bf017a 0x380a769c7850cc1 0xdea701c247047e 0x149a76ac27304d6)) (q (w 0x68c6f04ee18b5a 0x16c40de85d09dcb 0x3ba627a85349dcf 0x3682775c8eb0155) (w 0x16c2ad4da19232 0x17343c7455b81ba 0x13d44464eed924a 0x3bc603f81929ddf))))) (q (q (q (q (w 0x3bce42b88190fcd 0x3bd64218d130f91 0x171a77bc6630169 0x11c452a454b8a96) (w 0x13d45974ef98c82 0x3bf61eb8a549df7 0x1a2277fc22f0c55 0x23fc1e54f01858e)) (q (w 0x3c0e0d1846e91ff 0x1f8a3afc3b30ebd 0x30647774f05833a 0x347c2474eef8b06) (w 0x161c72e8e0e9a3f 0xfbc1f385970b26 0xf9e221879315ae 0x383e2f585e50d4d))) (q (q (w 0x3c1e0e481cd0c79 0x1e4c70783cd07cd 0xf9e2218f0709ea 0x14d23c9c0990329) (w 0x383e2c381950916 0x107a783c4d90d31 0x2a0c30786d70f06 0x1e0e1d4896c883f)) (q (w 0x2022784cdab0321 0xaa45b386051582 0x3502302c2591aa6 0x2c2a560c9151a8a) (w 0x245a585cc4514a6 0xf1a48bc043024a 0x358409d8c458696 0x5c440480431596)))) (q (q (q (w 0x35841c983b1075a 0x2b2a785cd45028e 0x236a786c1471ac2 0x1e9c4478f0f925e) (w 0x28b44428cb71616 0x3c466b088890a7e 0x2ac43a8b5f0f4d 0x35b468d808f0102)) (q (w 0x28a41d3870503ae 0x219c4038887078e 0x8ac11281131ac2 0x63c10a88410696) (w 0x3c4e6b081470322 0x10c7898f110285 0x3c4e12f8f0d1a8a 0x109c57a8d8d0add))) (q (q (w 0x3c2410280aa9b1b 0x3c566b0819100fe 0x31c6c6816f0279 0x1fc01c8f15196e) (w 0x51c6b088890322 0x97c6a280431e16 0x223a6c6c2250456 0x3c346c64f1591e2)) (q (w 0x3426c6cf131122 0x1b6278bc88f1b4e 0x1abc0a1853f125e 0x363409d81730dea) (w 0x3c2c6a280431e1a 0x10e12f8f131122 0x4040b78e551011 0x395619183669b1b)))))))) (q (q (q (q (q (q (q (w 0xa0c33888c501a1 0x2224080816f1012 0x19c4565813a8ce3 0x51c6b0851d1caa) (w 0x147459a86f48a3b 0x22146a2803f1ac2 0x3c44448451d8a7e 0x10c785851d0ce3)) (q (w 0x14764448cb704be 0x1fc0848d8d0279 0x51c6b08191031e 0x2cd669e888e918b) (w 0xfc021851d1189 0xf2a28ec25f1a8a 0x2b2c0a188c58696 0x351401f81471ac2))) (q (q (w 0x36366b088c49a7b 0x4ec0b986f70ce1 0x3c2c69e8d8d1e1a 0x147412f8d45007e) (w 0xa2c60d8b3482e7 0x4040b7880901a2 0x351401f88890206 0x1bcc338428b8562)) (q (w 0xfc786813b1caa 0x14740b9828b1a8a 0x19c612f8f0b0086 0xa2c3388acb0279) (w 0x51c6b0851d02e6 0x351401f80431e16 0x38a4447404384be 0xa2e1d88e4082e7)))) (q (q (q (w 0x10a28ec889196d 0x2ec71f46718372 0x2b2e08481928177 0x2cd603f8d61027a) (w 0x20ac0b9cc1b02e5 0x1cc04e822b01a2 0x222409581d90286 0x3d408188411ac2)) (q (w 0x34f60dc8047166a 0x5cc06884391bb5 0x20ac0a1822b0466 0x34f4050802d0062) (w 0x35844448b350206 0x5ce02381b91082 0x34259ac6250d35 0x306a69ec07909be))) (q (q (w 0x2ee0dc80bb0206 0x2ec34d86150db5 0x14fc3388889125e 0x358425040bb82e6) (w 0xe4c2c4817e9a8b 0x22144978d449b1b 0x5cc29f8d458a3a 0x5f205dc0bb111e)) (q (w 0x399c415417381ea 0x1fc05d82b1059e 0x35844338807110e 0x34441c98bc28177) (w 0x262a5e1c2411ac2 0x12a4470498b925e 0x35144478da7019e 0x78428e88850372))))) (q (q (q (q (w 0x17126a2c0bb008e 0xf1c1c9817f0b12 0xd2c11580cf0952 0x22140dc8d61028a) (w 0x2ec33880470a3a 0xe20a2cd450a7e 0x1e40ec83e3084a 0x8ac11280c700e6)) (q (w 0x40c02381b9026a 0x1e44f5413581ea 0x20aa112c0c7046e 0xcc11282cf1786) (w 0x223c09a81430256 0x7840dc88891836 0x14fc05d8671008e 0x51407a81031a8a))) (q (q (w 0x89601a8438826b 0x1e40a181d907c6 0x324115822f00e6 0x40c07a8135019e) (w 0x2ec6a2853f028a 0x2ee02381b91112 0x162409ac53f0b85 0x245221ccc53028b)) (q (w 0x1dc0bd80f51c26 0x10c12080bb0516 0x1cc56049eb8372 0x10c404810102f6) (w 0x90405d828b0372 0x25d440449eb93d6 0x6e4021817b00ee 0x10e412080bb0516)))) (q (q (q (w 0x5fc0bd80771012 0x2ec14588851ac2 0x6e428e80430482 0x21d221cc9eb007e) (w 0x2f0e474888f1822 0x6040648e6b0b12 0x40c080880900ee 0x22146b088890872)) (q (w 0x10c12080bb0516 0x27ac01f81b90a3a 0x162460d8bc28873 0x202403b81810192) (w 0x358444481030202 0x51409e4bc38372 0xfc21c8bc302fe 0xa2c4428d6113d6))) (q (q (w 0x147402182410176 0x358456540438372 0x4f221cc04300fe 0x5ec2c480b7026a) (w 0x22140dc8d6102fe 0x90405d828b0a3a 0x3c5a05bc4390086 0x21d42e284a90966)) (q (w 0x10e66b0803f0146 0x10e448a80671789 0x202403b81810b12 0x19c405b80f50202) (w 0x221405d828b0086 0x10e12081b90a3a 0x1f1a05bc523020d 0x79416d40bb8086)))))) (q (q (q (q (q (w 0xc4206410783c2 0x10e632686e6881b 0x1476500805d0c71 0x19c61c986af17ed) (w 0x2ea4f5ce8d0b89 0x251c1e587e506a2 0xbfa05dc8411ac2 0x35847144acb81de)) (q (w 0x17125e1c82b1082 0x15b45f64d458982 0x369e56d892517db 0x17426edc2591b51) (w 0x38fe0dd8e138b62 0xb141d583070669 0x59c1e383cb04da 0xdb46b08807110e))) (q (q (w 0x13c43a74e418dba 0x38442e28583097a 0x369c4424e558b22 0xe2c0a38cf91caa) (w 0x1e9c19a833905c6 0xe8416282c703ae 0xf1c1e5839304da 0x35844338807110e)) (q (w 0x24bc72087e51112 0x3742720c2411082 0x10c67c4e55841e 0xb1c3f287a70672) (w 0x390444883cb13fa 0x27f64208d61125e 0x2244720c59913a5 0x39ae3f288891b4e)))) (q (q (q (w 0x1f9444885a313a5 0x262e6b0898a93a7 0x1d3c2ce84b90b89 0x155c1d081d70e16) (w 0xf1c16282c10aa2 0x221c497899b0942 0x21046b08867100e 0x27ae4f58a389d1b)) (q (w 0x156625e85590b8d 0x28e61d583071b3d 0x309c1e382c50582 0x1f9402187c706a2) (w 0x358440388871d1a 0x1b74120836d1082 0x13046258d449b3f 0x35846cf87a7058e))) (q (q (w 0xb1c74d4c4b9316 0x27ac2ac83869a8b 0x309c46582c50582 0x1e9c02187c706a2) (w 0x22444e9864d1a8a 0x219c40388871896 0x27f433d88411ac2 0x7451a43878c62)) (q (w 0x75c67c8193031e 0x1f1c1a883c70746 0x35844338807110e 0xb0416289fd1082) (w 0x10c72087e48ab3 0x299a465c8910cf6 0x358446587c70ab2 0x156644886311082))))) (q (q (q (q (w 0x35842ac8f0f0f4d 0x3584163899a8ab3 0x10c73548cb9082 0x19ec42083510f8e) (w 0x27ae4448da693a7 0x210467c8d890331 0x28e44f587c70482 0xf1c16282c113d6)) (q (w 0x232c3d389d30796 0xe1c44285590dba 0x358440388871316 0x18c4120836d1082) (w 0xac46b08832870f 0x7b412082590552 0x2f0c1c3888d13fa 0x79466282e08ab3))) (q (q (w 0x298c032891503c2 0x23ac33d8b3316d2 0x7b412082590552 0x2f0c1c3888d13fa) (w 0x232e6b0832e870f 0x184a1c3c559070d 0x1266156869b0932 0x20246a98625040e)) (q (w 0x262e6b0899a8ab3 0x274e1d78a110de5 0x267a4c5c98b1081 0x184425349eb84b2) (w 0x10dc09e4611854a 0x146c3088b5f0386 0x2d14560892d1716 0x7844aa8387111e)))) (q (q (q (w 0x278412083af0dea 0x25d419183210dea 0x25ac2ac83af17aa 0xe1c44789eb06d2) (w 0x3fc19541c38482 0x15641d782fb0d7a 0x1a6c34b898f0cde 0x22241078609122a)) (q (w 0x232c1c540ff92aa 0x156448a83af05f6 0xab4127807f0152 0x25540e180ff0552) (w 0x3fe1208387111e 0x13546ce860714f1 0x223c4f580ff1dc2 0x262c1588241070e))) (q (q (w 0x16a43118bde81ff 0x1af456941c3924a 0x70c0d786f50a7e 0x29a21b4c3c70726) (w 0x2c044814437843e 0x18e425586a10e9e 0x1bcc2c4864b0b8a 0x1b5c2a886af0dea)) (q (w 0x221469d84370db6 0x201c443830306d2 0xac4447888910ce 0xf1c13683930bea) (w 0x109420643699ac2 0x81c59a82ad0c26 0xda4404440d8c4a 0x36a411c824f081a))))))) (q (q (q (q (q (q (w 0x21046b080ff10ea 0xe1c44789eb111a 0x24bc4c582b10482 0x18e43258aa681ff) (w 0xf1c6d483930472 0x24bc07f888b0bb6 0x22246b0898b0562 0xe1c44789eb111a)) (q (w 0x24bc36b40ff8482 0x47a2acc61506d3 0x192434889a11332 0x47e12c86431746) (w 0x3584158892f0795 0x156408f869a8c13 0xe1c44782410c12 0x1a5c69a8bd0823f))) (q (q (w 0x232e158899a8c23 0x90430485590c21 0x184608f8387111e 0x2f4248ac1bb1615) (w 0x184412786090ab2 0x223c1208c91023e 0x1ba207fc0ff070e 0xe4c14587e50b32)) (q (w 0x224464886091792 0x223c4ca860503c2 0x3fc2ee8259070e 0x198c4e9411f8482) (w 0x26543028259023e 0x223c12080ff0bba 0xe4c6be40ff870e 0x2f344048a631ae2)))) (q (q (q (w 0x9044ca8d6113a6 0xe1c44785dd0cc6 0x306c16c8c68823f 0x35844978a95016a) (w 0x1bcc37b85211112 0x18161c3888f0cc6 0x17740f08663179d 0x18461588d611066)) (q (w 0x90440483af0c09 0x18143088d708c0b 0x26541c3888f01fe 0x1774120811f04aa) (w 0x18161a983c6823f 0x35fc3d346118726 0x1b6461a8043125b 0xd4c07f882b1ac2))) (q (q (w 0x1f9408f8c911082 0x139c1b587a692d7 0x2adc4b5498b9ac2 0xe1c447898b110a) (w 0xd4c44880ff1056 0x25ae08f8c911082 0x2104496cd611259 0x2ea4c5c0ff1056)) (q (w 0x25ac2ac869b0562 0x22441c3888f1922 0x167205dc98b023e 0xf1c02187e50b42) (w 0xacc4978c351a76 0x219c4038887056a 0x139c442882b1ac2 0x21044cd8387111e))))) (q (q (q (q (w 0x139c44285c70b8a 0x12a46b08387111e 0x2704445404381fe 0x136c11c81b5053a) (w 0x22c221888d0c92 0x47e21d88750f4e 0xae46e08c270031 0x118420b87510e1a)) (q (w 0x22142e285c70a12 0x123c24883e5023e 0x21d402187a70116 0x21046b08867110e) (w 0x3fc4158387111e 0x24b200cc4a90176 0x3fc415884109b2 0x661c3888f0032))) (q (q (w 0x1a6a021cc9106d1 0x641c3888f0c12 0xda66b08a94823f 0x2bd44428c570fc9) (w 0xebc35e86f50386 0x201c443866f1012 0x10c415888910ce 0x90449783690d1e)) (q (w 0x189430a801901fe 0xe1c447811f0c46 0xda433680428483 0x188c12083e3125e) (w 0x641c3888f1112 0x2232120c11f0c2a 0x36fc4cf43699cca 0x18541b480431b06)))) (q (q (q (w 0x222c42081f7023e 0x20ac05d80190482 0x661c3888f01fe 0x522021c4430c75) (w 0x2ee0c881930232 0x3fe1c58a730711 0x213c42189311449 0xeb45e0411f8fba)) (q (w 0x110c2c341498762 0x20fc425824189ea 0xe1e0cb83c886d3 0x136e362853714ed) (w 0x156651f84731555 0x1d1a2d0c4730939 0x280c06d850500ae 0x64400d8e111052))) (q (q (w 0x170c20d814d031e 0x8fc4bc46098b8a 0x6441bd80550036 0x151c3a84623831e) (w 0x12b43a8470d8a82 0xa8425248298962 0x20ae1fd8c6909a2 0x1712420c9e31395)) (q (w 0xb1c1e445a38b46 0x24be1688204925b 0x25e2299c3ed0a65 0x87400b826d0622) (w 0x4c41e580d5025e 0x1ac437240178326 0x4be331893a81ab 0x4c625d84bf126d)))))) (q (q (q (q (q (w 0x206210ec6c9111d 0x6b45e44311833a 0x22d42ed86a90d5e 0xb8c4ca806d0c92) (w 0x22c45b483890eea 0x6b610588d9041a 0x223c27a85db0d4d 0x22d45fb86c90d5e)) (q (w 0x22c40d68259049e 0xecc72441ad841a 0x6b610181ad075e 0x176c07884ed0d4d) (w 0x9bc12b88b50eea 0x1a9a49dc8b10722 0x176c614818f0a5a 0x51c1c18c89116a))) (q (q (w 0x223c65a819d1276 0xc9436487f11352 0x22a46588e49075a 0x6b4105820303da) (w 0x2ad2192c20d1162 0x6744da893b80fe 0xc9619283b10fe2 0x23624b5c19d0fe1)) (q (w 0x1dd2192c3250416 0x223a4bcc15f02c2 0x22e42cc86c90e2a 0x25e43f88147035a) (w 0x20ca0d6c20b064a 0x1ecc46c8325834e 0xaa404e80650562 0x95c00381ad055e)))) (q (q (q (w 0x2f5c13f8e489317 0xd224dac31f0552 0xdd474c49c19d6e 0xb8c39382a906fe) (w 0x27f666a8e9893c3 0x2a421d8d0d1101 0x23ac12c864900fe 0xc944ca88b113fa)) (q (w 0x278415882cf0f66 0x27f2192c2e303be 0xaa413f82830c86 0x223c1928e49049e) (w 0x6b436389950d92 0xbf43ba82f905c6 0x26d44e043259316 0x262e0d683250692))) (q (q (w 0xf1c4f383b512d5 0xe4c18f8e4906ca 0x6b436483490696 0x26d6192898b049e) (w 0x27061b183651c91 0x1f4c2a78ccd1cf5 0x96412789b51382 0xd2c364888f1316)) (q (w 0x6b60d683250692 0x63c0298017078d 0x206c43881a30326 0x68c0c94017914e) (w 0x333c0328774864b 0x63a4c5c1ad055e 0x82c4bc87f1033a 0x4241c881471316))))) (q (q (q (q (w 0xf224c5c1ad1d4a 0x27415887b3034e 0xd0415782a91c0e 0x262e0d683931316) (w 0xd0415780651c0d 0x6b44c58389071a 0x1ecc65b87f08683 0x69c0ce87d31136)) (q (w 0xac41e481a30356 0xe4c4548347055a 0xc943e94347835a 0x1fc01687750242) (w 0x6b412b8109068e 0xd8400b43258682 0x49400bc7d30a9e 0xe2c44780e70eea))) (q (q (w 0x95c08486c9068a 0x6b61a08325035a 0x3562192c19d128d 0x174c26b80a513ca) (w 0x27942e9434189ae 0x135c2b68656868b 0x195e50187de868f 0x195a1a3c3471ab1)) (q (w 0x1fa45be46579416 0x2ad414d81c70fc2 0x35824c5c3c90796 0x16244c589b59646) (w 0x159c29f8b590562 0x2ac03f8adb1ab2 0xd1c26b84a30682 0x262e0ad88608683)))) (q (q (q (w 0xcda4e0c46d0e3d 0x19da4f0c8431266 0x3af233bc2870dde 0x27f61c983b10766) (w 0x226c4668c7b0c79 0x282e44b85db1256 0xaa40f6811d0675 0x284617883770156)) (q (w 0x1b1436388851086 0x1a5c30a88309473 0x8e444c863b17d2 0x29a616680aa94cf) (w 0x183c19b852b1309 0x227435886a894e7 0x7941c482e3179e 0x7c46a38904954f))) (q (q (w 0x1aa407082f105d6 0x23ec35880570d4e 0x1b0414b86f3113a 0x202c434826503ca) (w 0x215c121863d1126 0x9fc1418277154e 0x225a47dc8990562 0x2272482c6c70bb6)) (q (w 0x2214379893314e6 0x215c36282f10d82 0x7942ed8a63112e 0x9fc539c9051086) (w 0x20b447d82770506 0x241455348fb9132 0xa0c13b81e514c6 0x10e2555c89904fe))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc44e86b10736 0x2aac42b8ab78d82 0xa0c47d82cd1136 0x23ee44c81e504fe) (w 0x20b2555c2391775 0xaa43258ac1983e 0x1ac444e89090de6 0xdf2484c6a90d5e)) (q (w 0x364c5c6863b00b6 0x284441683950486 0x994325827d18d6 0x240c0f6836d11f6) (w 0x225c362888505e2 0x2272508c8990bb6 0x1b043798a731556 0x1b1444281171422))) (q (q (w 0x8448485db112e 0xbc448189e103da 0x226447d81e5065a 0x255c30b889a822f) (w 0x1ac40f6889d0bfe 0x18e2360c6a91212 0x24ac37e864b048e 0x185c30d889b0e0a)) (q (w 0x77c61485ff07e6 0x224c405886904ca 0x1ac460743f3912e 0x24ac44e864b1213) (w 0x2b024f0c1df12ae 0x226c55b864b18d6 0xbd41f981ed13c2 0x221444b86c105d6)))) (q (q (q (w 0x210c36486c7120a 0x23ec1b681e5022e 0x28e444c41179132 0xddc2ad837a87e7) (w 0x7b4154882d0486 0x176c44d88cd0bfe 0xfcc44b892b1416 0x224c434826503be)) (q (w 0xa1c1c988fb1132 0x305208bc11704f2 0xecc495889b1b2a 0x225c47d81df050e) (w 0x226c4ab889c84cb 0x192c3548c150d62 0x9941c48aa705c6 0x176c08b8857105a))) (q (q (w 0x2f22132c899112e 0x45c42b826513fa 0xec475e426591f6 0x1b1c5318bcd0726) (w 0x45c42b81e504ca 0x5454f8baa84cb 0xb8c179838b1c5a 0x18cc4c2895d0b26)) (q (w 0x21a427a84410892 0x227435888931016 0x1b1c442884314ce 0x227435888990d8a) (w 0x365431c42a9979e 0x225c49583f38bb6 0x9e413e8bcf0552 0x45c42b82650472))))) (q (q (q (q (w 0x23ec44c81df03ca 0x99615d8296822f 0x64213cc2d116cd 0xd341a783971b2e) (w 0x64c1e583c90232 0xde41ca87048553 0x371a2adc18d1ada 0x156c0c783371aa2)) (q (w 0x96c32442e585ca 0x9c44e0455b88a6 0x23c04a82e48c67 0xf2c1548397069e) (w 0xdbc1e342a98792 0x1b0610b821b066a 0x2caa238c4711539 0x6e460b482d81ce))) (q (q (w 0x13a64ff84e891f7 0x24166c1822f1215 0x174a495c1bb13e1 0x23aa4e0c5b10376) (w 0xaae12c82ab0446 0x2ca4f0c0eb1bfd 0x10d44eb40b386a2 0x3a7a4ebc13b027e)) (q (w 0x57c0bd49fd80d2 0x15ac2b685ca93ff 0x30606280c09417 0x360c26f8f0714a9) (w 0x23246af40c58cc6 0x2846166881489bf 0x21d251cc9d11b65 0x299e43f887d1436)))) (q (q (q (w 0x225a539c1ab1a31 0xfb4774494f929e 0x2a7e23b8c4e953b 0x986065827b04c1) (w 0x1aaa3afc5ad0ebd 0x273c1e44aa789ea 0x37f41e44a239446 0x2ade15d88809557)) (q (w 0x38ca323c4510c8d 0x65c61e88fd02c2 0x2c060d588949583 0x31e0cb80c711f9) (w 0x1fca585c2590c85 0xf8a595c8631c9e 0x138e27184d710f6 0x12425a2c2cb0155))) (q (q (w 0x1ce45264b59896e 0xdc4b24739924e 0x2df60038060949b 0x186035894300c1) (w 0x2922035cdb11781 0x36aa108c2111d2e 0x24924a1c0871d6a 0x228448f85d31072)) (q (w 0x349437a491f89aa 0x2942524a498d92 0x2f0e26a88a09717 0x2fa645a8a1b1161) (w 0x2f32607c31905fd 0x35945ef4bcd83ca 0xf8c4ac8ad2982f 0x31745e6867492b3)))))) (q (q (q (q (q (w 0x312e2a485c6984f 0xd22479c2fd11e5 0x313e092820906ca 0x3aaa62bc0a31371) (w 0x23c40554c5d8be2 0x120e1ee848298d7 0x138a5d9c2551765 0x6fc1a044dd89ba)) (q (w 0x137e63984de8683 0x2772271c8a1141d 0x24e405a49dd9142 0x273626a89cc816b) (w 0x165223fc3d708fd 0x179c21b45958392 0x283e6b08f08886f 0x19ca030c06500c1))) (q (q (w 0x6946f94673984e 0x12e1ec804a984f 0x396a05ec4d90179 0xb442064c7b87a2) (w 0x13a61ec84e8881b 0x380a473c1b911cd 0xf7c23f4c898392 0x186003806088ff)) (q (w 0x13a2025c4e50095 0x172448d44e987ba 0x333e1ff83e29237 0x812686c28712e5) (w 0xac46b342058152 0xe761ce8b7a9a33 0x33f25bdcdbd1299 0x80c0554cfd8112)))) (q (q (q (w 0x1ea42a587948407 0x6ce0d983c90572 0x171c2e2858f1cf9 0xc6440a454b8a52) (w 0x19e633c8a548633 0x3be434c8e610d29 0x266a692cba30cca 0xd843e04d359b7a)) (q (w 0x351e6ec80aa9a8b 0x1bc26a9c15b10a5 0x33d40c846f19636 0x1940b24b1b91ee) (w 0x1a6034845a80cb 0x2b6004800d0159 0x21dc44c8d950085 0x6a425a85c49abf))) (q (q (w 0x65c0c08c3c8353 0x226c46688309acb 0x359e1a9883a9063 0x18226c4c3531099) (w 0x56c1bd46098b22 0x34966928ac69b27 0x2a826cac3531345 0x237c6304d9f8246)) (q (w 0x220477187c49b63 0x36fe2c788829b67 0x3c26e0c0991101 0xea44314dc78246) (w 0x28424a2c9450fbe 0x3a8c1574a1185a2 0x1a1c2598e7e9be7 0x31743244dfd8d16))))) (q (q (q (q (w 0x135413a4c5d8c82 0x27742b285ce9bff 0x381e45089149c07 0x2122719ce711101) (w 0x2eac5f98e41823a 0x34e25f9c5310a5e 0x396e2e185c7095e 0x5a2730c2670b29)) (q (w 0xed45ce41698836 0x10e635884389cd7 0x27fa1a3c3471845 0x139c27449ff81ea) (w 0x27c44ef4e719812 0x39c24efc5b11dce 0x2a3462889e309ae 0x39f613f89569ce3))) (q (q (w 0x16c4746c19d0fd5 0x16c46d38b9c9d2f 0x2cda74bcb371d2e 0x266c4254e9b8b62) (w 0x3a8e1f68cba9d3f 0x3a960a183210279 0x27861c689e10711 0x78c0f388a105c1)) (q (w 0x16c43f589249d57 0x33d60ad8cf49d6b 0x31ae3e98ddb18d5 0x1e7a75bc3990fc5) (w 0x63c08e883f14ca 0x3c262a78a089d7b 0x175a785c24306f5 0x69c3cf4f0d8952)))) (q (q (q (w 0x3c4662480aa9e1f 0x2c1a789ccbf0155 0x192c254847b0d0a 0x3c5e1688d70960f) (w 0x399a78ccb370321 0x21c44e887b3034e 0x2ad278dc81b114e 0x29f278ec099033a)) (q (w 0x1b0e1eb83d90d86 0x223a780c4b71e01 0xaec3444be997d2 0x1b1c01d8be91e3f) (w 0xa0c325875f1796 0x1b0c13e838905c6 0xecc37b866f148e 0x1bc44d685cf0952))) (q (q (w 0x58a01dc6c903ca 0xe3436486c396fa 0x1b1c13e83b316d2 0x7945e7803b0b62) (w 0x7945e74a478766 0xd843ca4b7d8766 0x16243648eee9797 0x2df413e838d028e)) (q (w 0x2fa61d9803b0cd6 0x2fa438a86c910e9 0x2df413e838d028e 0x291c01d85890766) (w 0x1c5455c86aa8077 0x32416e4ab989ea 0x30c42ea42818502 0x120c4f14be9983a))))))) (q (q (q (q (q (q (w 0x2cfe59f85fc983b 0x1eda756c3231d59 0x11a431b4eef86c2 0x8642ff4f2188be) (w 0x174c47e42198442 0x176c42e4f23832e 0x2fd44254f2590be 0x3c9e520884297eb)) (q (w 0x1922794c24311dd 0x241416c4f2b8bbe 0x1cd41264f2d9b06 0x198c56a8ac69e5f) (w 0x1641f8874695ab 0x105427d84f11926 0x176c60c84931e42 0x3cc62218be715ae))) (q (q (w 0x328e3318ca31e59 0x2452799c1a70f65 0x69c79ac7950f5a 0x13d45944f378346) (w 0x3cee63b82ac9e73 0x297279ec1bf1ab1 0x125279fc4d7037a 0x13d452c44958c2a)) (q (w 0x3a860548ea094b3 0x3d0615c80871ccd 0x3d0e44d8ed90b8d 0x2dda7a2c5130279) (w 0x2dde44d8899129e 0x1fb2130ceaf04c1 0xc62757c8b30752 0x13d435643199252)))) (q (q (q (w 0x2c31f8bd49e8f 0x2dbc22c8bb3106a 0x1c1eb83ff09a2 0x8cc2f789950c5a) (w 0x1b1c119862b0d8e 0x192c3438f1a8467 0x1fc14c82390c86 0x2ac4e784a514f2)) (q (w 0x8141eb83ff085e 0x265431586291dfe 0x227c7a042058c2a 0x18a63d7886d1026) (w 0x17ac2f28ca9110d 0xc2406c8b3a8c57 0x176c72e86a70a62 0x1ec427a8a1b0a92))) (q (q (w 0x230c7a087a70f52 0x18ac19686291182 0x15244174ca991fa 0x382465480aa9dff) (w 0x231c316822f1892 0x81430a836d002a 0x32a2704c0070d8e 0xc40558a7709aa)) (q (w 0xdb400a8e090152 0x32a636382050c2a 0x219c40382b91ccd 0x1ed2443c7a7110e) (w 0x230c7a04d3f9a7e 0x18ac3148d3f1182 0x29740cb88871c13 0xd241718cb1182e))))) (q (q (q (q (w 0x1fc016802f0d1e 0x135479684a5106a 0x2ecc45e85ef0c2a 0x1b1c4ca8233040a) (w 0x20d66548ea10156 0xe4c52f8c4f0365 0x26e42548ef70c5a 0x1c4cf8ca31e5a)) (q (w 0x3aca0d9c0ab0bde 0x313c01c8c350a96 0x32943168229046a 0x12a4346842f0d26) (w 0x285c6694235932a 0x38241718235094a 0x8145d986150366 0x2ac36389950466))) (q (q (w 0x20d447e8ca91d42 0x8d66d588868367 0x3a8405588fd0366 0x37aa0d9c8351952) (w 0x152e003899f14be 0x65c06384d514b9 0x31c7048234818f 0xd2411782e30a96)) (q (w 0xac01a862d07c6 0x6cc1ff8031006e 0x22f45d980ab00f6 0x1c1028ca91d42) (w 0x17bc30a86c7132a 0x185c370407b8466 0x31e0d387af0f6a 0x1744621851f124d)))) (q (q (q (w 0x3a6c01d89391e46 0xe4c7998b37018e 0xf2c0cb88fd078a 0x6ce1a586c713a2) (w 0x3744156824f0b6d 0x6cc05580a90416 0xf2c06383c48367 0x2a9c368882e818f)) (q (w 0x222c65d888c840b 0xdfc66a80c7040a 0xd40f0834905c6 0x259415882e107ca) (w 0x3a840d682ad049e 0x1c054820b1ba2 0x3d02063c1b30d8e 0x3584102c867100e))) (q (q (w 0x31c31580ab0f4e 0x1ebc50d87b08467 0x399a2a5c1a7046b 0x286c043886f102e) (w 0x8cc2a58629046a 0x31c31589cf0156 0x343c1c442338d8e 0x259211ac34903da)) (q (w 0x152e003802d006a 0x152c1a4802f1499 0x6cc003823305c6 0x192c78f8f328467) (w 0x12a41e482390c86 0x8241088393052e 0x26541a4823503da 0x39aa108c9cf0156)))))) (q (q (q (q (q (w 0x65c47e85f11246 0xe041e48643171e 0x273c003839314be 0x10ec0a38c388a97) (w 0x8da2dbc649071a 0x18a662e84a70056 0x18fc5e780871a7d 0xa6403f8dab0c52)) (q (w 0x16dc50746298472 0x1ec314838d028e 0xb744e780ab0366 0x152c1a182f905c6) (w 0x1b1c4ca80c70466 0xe241c98a2285bb 0x152e325863f0d12 0xa646d589430f11))) (q (q (w 0x12a42a586430472 0x49401a84a5094e 0xb741088109005a 0x31c05589cf0466) (w 0x31e36389950366 0x23f461a85c7191d 0xd425284a909aa 0x31c084802d024a)) (q (w 0x222c62588968367 0x21a44058f408423 0x18ac25485c70f52 0x8ce06384d511fa) (w 0x1aac1c982e30469 0x13d436883c90696 0x15243d48b8906d6 0x135447e81b30466)))) (q (q (q (w 0x8143d34233818e 0x135447e862b0466 0x349c69f4205818e 0xe4c1c68147141e) (w 0x3cdc59b42338792 0xb8c119823591fa 0x88c482863f0692 0x11d44b782d908b2)) (q (w 0x1a6c34a82b10506 0x2ac0d982051476 0x6ce063807b000e 0x28f426a891f1319) (w 0x28ea102c19711fa 0x171c67942338f36 0xd2c1a482f91dae 0x12a426a82d98796))) (q (q (w 0x26e4363823305bb 0xb441588dd1049e 0x259401a820b055a 0x3a8410280a9000e) (w 0x8ce03d80c70366 0x327216ec2b105b9 0x8cc16e8eab02ba 0x374412789b90d8e)) (q (w 0xd410582ad05a2 0x814054800712ca 0x1ec06381b31d42 0x31e478889a80f7) (w 0x171c7a18ee30f91 0x136426b8a73186a 0x6ce055807b0952 0x31e3e48361018d))))) (q (q (q (q (w 0x206c136850f1db5 0x2bbc1e586d910e2 0x119c1b086db1dc6 0x5aa102c5c70b86) (w 0x305425084bd0e9e 0x1f0c3e9858b1a22 0x170c23382050f72 0x29cc31580c70b8e)) (q (w 0xd8425040c7986a 0x31c45888970f9e 0x22c2063ca73186a 0x16a439c416b9d1e) (w 0x291c35781af17ee 0x279c36c88a90726 0x28c1b08ee3078e 0x2432102c0c700f6))) (q (q (w 0x238c1f584690d66 0x20bc15d8b03182a 0x1f1c3e187d30467 0x16ec31580af040a) (w 0x121c0b5807b018e 0x3054234890c840b 0x15342a182bb1606 0xb763e387c30fa6)) (q (w 0xb742a783611e29 0x18ac057816b040a 0x1ec06385bb090e 0x1f4c16e823282d7) (w 0x358469181a30f86 0x18ac06385bb02d6 0x121c055807b015e 0x29cc1a28910818f)))) (q (q (q (w 0x53c3db416b832e 0x10ec2b98c39037a 0x1ec0518a3d1372 0x162c3b042058f8e) (w 0x171c2e183eb08ce 0x81461a87c9105e 0x1f3c3e187cd02d6 0x2bc24387c70f96)) (q (w 0x5ae33d807b0146 0x5ac5398c351411 0x18fc16b8ea682d7 0x116464b80631766) (w 0x15cc0158475037a 0x26e425288a113ba 0x1ec0518007147a 0x26540d980c702d6))) (q (q (w 0x399c0dc8af080c7 0x14d40c68951030e 0x21a440584f51872 0xf9421d862b1dfe) (w 0x28ec01f84d9094a 0x31e03d80a309b2 0x22440b5c58f01a9 0x192c23a84590cc6)) (q (w 0x28ec063888513ba 0x2ac05180071372 0x31e03d84d900c6 0x28f4703847100f9) (w 0x1c26c80c7037e 0x1ec031803f0146 0xa040f182da80fb 0x135c0df80cf0682)))))))) (q (q (q (q (q (q (w 0x2a4c28f8cce818f 0x88c48b8abd0072 0x33c14082db03c6 0x28c01f80c7024a) (w 0x12f45d688ba8367 0x75c385874f0f16 0x3054460846904e6 0x2aac7578b030c2e)) (q (w 0x71c1f18bcf0a06 0xa5c31888d50c7e 0xffc65c823904c2 0xb6c10a82230072) (w 0x6e431581250156 0xf241858393020e 0x1c15883cb1476 0x1f406381b3032e))) (q (q (w 0x18c03d80a3007e 0x88e13b8cb8840b 0x88c16d81e30409 0xac41e483931476) (w 0x1f40d981b9032e 0x28ea102c06300f6 0x9ec1c64223953e 0x8140658223050a)) (q (w 0x1f40d981b9192e 0x18c03d80a3007e 0x3d0c15d8b028367 0x6ac46642058422) (w 0x226a108c2bb0d16 0x84610882238356 0x31c0d984a9040a 0x28c031803f00fa)))) (q (q (q (w 0x18e36380ab00f6 0x32741a483df1961 0xb641e584a90696 0xac46ec8dd114e6) (w 0x259401a8de3055a 0x18c1058cc5000e 0x332a03ec07b0146 0x135c64e855907ba)) (q (w 0x374400388c700fa 0x82c66286c7055a 0x1f603d80a300c6 0x6fc61184711939) (w 0xd8c1a440c789ae 0x20ba0d9ce5f1962 0x6cc0f488891dae 0xfc01c83e5018e))) (q (q (w 0xab46ec807d024a 0x82c6e88cc51bc6 0x18e03d80a300c6 0x1ee3fa82890c81) (w 0x1f64c58f030fa5 0x31e3ea8e8908dd 0x3020d9c3631c49 0x23a4081813d0a36)) (q (w 0x2c7c03b827f0192 0x40c1ff856e840b 0x82448b8abd0072 0x2c040d982050016) (w 0x28c01f86c9187a 0x816092819711fa 0x3d12104c98f14ed 0x1c34f42338a32))))) (q (q (q (q (w 0x8161028a7284c3 0x29e00380a713e9 0x2fb42ea8b9f1281 0x2426b86c714ba) (w 0x1b247468b9d032e 0x1dfa13bcb37187a 0x9d4038427b833a 0x27c50c844f00ea)) (q (w 0xfc1a080ce80e3 0x3b02140c4d70146 0x27c1a080cd00ea 0x135c13b828104f6) (w 0x2cdc5ce8c3d032e 0x120450240759d1a 0x1e2213bc5d515b6 0x65c6ac82818a7e))) (q (q (w 0x1f7408e8b370fc6 0xa163f18c3d00ea 0x1b9216cc1e113b5 0x1d4435c86d90a12) (w 0x1a1c30e83c51506 0xd7c3698a1c85b7 0x19f406a42dd86b6 0xc1421043458b82)) (q (w 0x1f9c36e89c687d7 0x1434183842087ff 0x1ac436b8cbd0c3e 0x19643a782dd0cb6) (w 0x1f5c3f4896d01aa 0x10863588aa90fc2 0xffc3f385510aae 0x113c1a286d4889f)))) (q (q (q (w 0xd1635887e707fe 0x1de40f584f10d4d 0x196c1ffc50d0e16 0x1fa44b680d50616) (w 0x1ac455487e10fae 0x238c36c86d50442 0xef4345444f8d62 0x11c630e841b0dae)) (q (w 0x3d044a28b0b0fb5 0x2fc40cb81bf0f2e 0x14143db86a70bb2 0x11c421085030aaa) (w 0x14fc4b680d50c96 0x1fa455487ef089e 0x1ac436e87e10fae 0x1b1c3f64421868a))) (q (q (w 0x266c37187dd1002 0x6fc3cb82c70792 0x165c3a8444f832e 0x187430f8a830b26) (w 0x1f5c3f486e31022 0x164c28644718fc2 0x14fc30786d506b6 0x1f5c23886e70ba2)) (q (w 0x108422785890fc2 0x1fb21a2c6b1068a 0x1f943588cbd0d8a 0x3bbc30787b70a9e) (w 0x3b143214345868a 0x174c6b785d08843 0x11c616387b0889f 0x27ec3bb86b7073d)))))) (q (q (q (q (q (w 0xe7e22284430e0e 0x205a240c4a91385 0x14660e481cd1926 0x21da2a5c6c519f1) (w 0x97a2acc8991832 0x20c6a8456f8d8a 0x39c2041c193031e 0x73431c45b7837a)) (q (w 0x35342e345c18392 0x1dc61f461f8d02 0x2a3460489df1b16 0x365a314c5b10ba6) (w 0x335c65f467d9546 0x31f2349c2590842 0x12bc3a8469f87ca 0x154c2e185c70b16))) (q (q (w 0x38ec2e945539c8e 0x35641a084de8d6f 0x161a26fc1bf15b6 0x1ae60aa818f01b6) (w 0x1b467968b6b12ad 0x23b2371c43b1429 0xb4424c446988d2 0x23aa24cc625040e)) (q (w 0x3032312c033005a 0x12cc2d147618c1a 0x1f1e6348ef68eff 0x1f6e127803b1799) (w 0x13de27b81151c1d 0x1be253806f12c9 0x24723f0c239054d 0x9b420d85510626)))) (q (q (q (w 0x1f961e386db0dae 0x34b43a785510b85 0xafc25f84bb03ae 0xa3faca2914ae) (w 0x1292106c20b041a 0x360a400c2ad18ca 0x200434d48358f8e 0xbc5b189809003)) (q (w 0xbe39389a117f2 0x33121fec3fd16dd 0x24645294887841e 0xf1c1b883369177) (w 0x16c449548ed831e 0x2b4c2528eec923b 0x242c57e82a10852 0x24ae1ec8d83133e))) (q (q (w 0x6ba49cc68f1ae9 0x27724a0c3610a9e 0xf1a4a1c3d70cda 0x56c0ca496f8d9e) (w 0xbb427986ac9303 0x1e143c386fd0e96 0x87c33f866115f6 0x106402b801f04e2)) (q (w 0x118c631829d052e 0x238a176c5db0c7a 0x13ce3e685cb1d96 0x14fc22689210f9e) (w 0x15843e689e30aca 0x1e4451847878f8a 0x15843e687c5124e 0xc2c1348a708f23))))) (q (q (q (q (w 0x141c36a86e70c72 0x1ac430780d50d4e 0x5744ee87d50c96 0x11743e687c30f72) (w 0x35a24e1c7cf0bb6 0x105458182b1051e 0x17fc518823903da 0x1acc21d8b3f0c7a)) (q (w 0x1f4c30b88e30f22 0x1f2c3e785db1386 0x11742b2853f0a52 0x1f343e2892713c6) (w 0x1e4636287d10ac2 0x1f4a4e1c47f1399 0x113449089c30f0e 0x278c3e289270f22))) (q (q (w 0x13ca226c5610f9a 0x1f3c2b085650a7e 0x11fc3328e0289e7 0x278c27987d312ee) (w 0x1b52279c5610f9a 0x14fc2e587d50d62 0x278c24186150aca 0xffa241c7cd0ac2)) (q (w 0x1d421ffc6b104e6 0xffc06a85931506 0x1f2c3e187b90616 0xfaa1ffc61d0442) (w 0x164c32d850d0e9e 0x1ee41ff86e90dce 0x88435887cb0f86 0x1ac430786d50c3a)))) (q (q (w 0x1f344f1845d0a7e 0x1f4c27985f50c62 0x172c3ea43eb8906 0x15943e6856107d6) (w 0x174c5a3838687d7 0x2fdc48d87510726 0x1f541f489250ebe 0x1abc35886b31462)) (q (w 0x1ee436d88e3061e 0x159429f87cb0f86 0x11343e689e308ba 0x1f3c2ed87d30c2e) (w 0xe1e1f587d10d8a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,126456119214177),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,1080947480969535510),(12,14362787926),(23,4888642615820090189410923829395631),(29,1139534413333717165),(30,1139543212648267957),(33,59380809195562),(34,65289410570967669760229511),(37,72845750544066088493457553),(39,435805674616520401644369838214),(46,247610677356250354299502420008),(47,544755279439118145865691332752),(48,7896138809287613046923),(49,963884132261617799),(50,102264984453263),(52,128656686538895),(53,579424854020289055635369484460),(55,1053956125547126926),(56,936862535705043083),(58,113811735674913),(61,76171182131347187381174413),(62,1080966175351767127),(65,117570471193471488761184273),(66,463914747386011655),(83,8486434621845811880075),(85,1425454),(86,113259563843727),(89,3691397145),(90,1139540462124204220),(91,995394484165582994),(93,123615100273530236125290510),(94,8892393606853006991505),(96,66498631664601462463430801),(98,9335137998015013716113),(99,9297996766251510849568),(106,8389492828),(124,527418073891008798754985894024),(125,8117409665079062012051),(126,1080990366688133217),(127,8633923006042299809964),(131,131953543487662),(139,128657894252640),(143,76170591740937046170452000),(151,9335137998013403193519),(152,117269494288329120636485649),(154,119303521927200),(162,121510598287392),(164,68915745429563624255717533),(168,50582501416989),(174,76473450457222095818039496),(180,1115162498626862554142646482961081441754259482),(181,8389492833),(185,66496823744058005826723980),(186,8154303151577884762267),(204,30238516133913),(212,53332488609809),(214,1080966727188471920),(215,1139531657909829664),(217,55315034689386229911437448),(218,463901001343385614),(225,76473450461725696653500592),(226,16616688715104353277841031299877453839),(231,91819019944070),(232,94018043199622),(233,98416089710726),(234,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,9298240006262598221958),(238,99515601338502),(245,194620672491619),(248,2089335797133173826439968242941962),(249,56631425949737),(254,10846928735012546469894),(255,2069053383298060412922936460328966),(256,10847144912192706764806),(257,100616656707630),(258,1008920128266493985),(260,72846414743961176695759046),(262,100617059360865),(264,8855473106445551394849),(265,1035927981128999046),(268,56631425966121),(270,131953677172822),(273,131956428636193),(274,70125667467947568205463687),(281,7859263322892843270280),(282,16174415905),(285,58830784946218),(288,58829711204378),(292,10994520702001000833034),(293,10994736874783114616842),(294,10994736881380184383498),(303,14362820694),(304,8634008573885799587975),(305,1053944578930204810),(306,62125561430054),(311,1058448728716075162),(314,114363102224523),(315,68917073689703725948608653),(316,1085494515534741673),(317,702641815480746017),(320,14563336214),(322,702609375860367388),(324,138554573168781),(325,7896057746692873887830),(340,247611886577249404253492232224),(341,1058448728514699406),(347,62129655111721),(350,62125561430033),(356,2271877479334687806636249575604240),(364,131953543487632),(365,20771479613849797588214764032659619874),(366,20771540473458009415776258130446852130),(367,14832787611),(370,136123914096138964260731154650879536218118),(374,168798166894700920821188868643951332343842),(375,14228807835),(379,11289668611578937106450),(383,100067639189650),(384,56221839838157080735432850),(390,1135007165749575709),(392,3959881757),(396,1139531664017686696),(398,7416487435122425118868),(402,8389001245),(403,139104060408020),(407,10402136078),(408,9298240006267967611082),(416,8412728721339046895761),(418,85770296500252),(419,68917073685208373128274065),(427,63777513332761),(436,8634004068080705519642),(437,30789479956497),(441,2250768515762013560846),(442,9335133493863080427692),(443,481918149437308975),(451,72543851189110248970584088),(462,563013732276854829),(463,170158133145859495819728945311153234526214),(469,2515266397298923014271456770277404),(490,14794739153262386675778),(499,68726658097231),(501,8670983143871088885784),(505,623994323983093627943027212330),(506,12027664488512367419398),(507,12027736546106405347334),(508,98531217821736868208263240),(510,1085494517682487497),(518,72846304045474638944657577),(527,2535588436399259546611338247995426),(528,9298240006267967348906),(529,68727060881496),(533,1085481321395208337),(539,277330306866150144393750085666),(540,68727060914236),(543,671779),(549,12175328513094859710474),(550,8302012232496138797080),(551,8412728728487885799577),(555,121509860958346),(562,47832447057934),(564,2515288693821595278891962281033762),(565,96768767647759),(567,47830903504921),(568,1053921485226065969),(575,132506587996365),(576,132498466873425),(586,128106460143714),(587,1085481322938507406),(588,8892371099300633370793),(591,932356183070220359),(592,508960090112852000),(609,2271877492634163252127011237855298),(613,481918149437112331),(614,76471457997153916479946886),(617,824256598410469415),(621,8892384605152250298575),(622,1013426478417846350),(623,8892357587951995265169),(625,9298244509318241820880),(628,8855410050012112601245),(635,47834057621523),(636,71031291808897980798419078),(646,309519165997612314212440637474),(648,15235342503),(651,16443400338),(652,15704121379),(654,170159960996674880257940860597287334019112),(659,139104395952333),(665,463919145969901590),(677,127005808066583),(681,123314123386399516724035609),(684,8634085146068742012954),(685,1058470171138973835),(695,15503671382),(696,123159866687640),(697,8301998717852187885720),(698,819754099772031030),(699,1008925627301560472),(714,262473513392659557448776220682),(718,123314123386407213708361757),(720,995409880751382726),(721,563003285104230429),(731,1026944424528289937),(736,7248633891),(750,1917155),(751,1859799),(752,14942313108601580388418),(768,128106460143654),(770,4026982432),(772,30226724455986042302103581),(775,8389328952),(776,12684025888),(783,20771479616324770603422877892775002144),(784,13282160193960348811304),(785,145657469730896578290034604044681839067154),(786,1058448728514551943),(788,5132043911673302775957305420914833),(789,1753189),(790,128108541313192),(791,131957033337000),(793,277331515939638287204775952418),(802,9335110973667195592874),(803,1062978718434410635),(811,102265051119690),(814,13429734148749316948012),(815,20605326109425830526890306145717125186),(816,13429788193594314162220),(819,8892389092256384262289),(820,436899747228770336),(821,139103993028781),(824,9335133493862006169661),(825,8855504637148823773366),(826,1080994218401956012),(827,130307833176253),(828,76171182131347189663367340),(830,16616688732435513717128868009200525318),(841,9298240006267967332527),(847,5534662808035803062311),(859,1085491219214500000),(860,4966318099),(863,16913440980),(864,2176963525618153365536),(865,8486466158036574757010),(872,9335137998013805740176),(880,4612194982363979513904),(881,111608819621914),(885,68725987008586),(888,139104597278893),(894,14351864145614343323654),(895,8486466158039661658246),(896,14499438098204019736582),(897,14647012050793696149510),(898,14315123789751604543522),(899,14942159955973048975366),(900,15089733908562725388294),(901,15089887040847405711394),(902,123314123386405015691821122),(903,1085468127255675049),(905,47830500761611),(906,6174728218),(907,118477903405421912725274630),(908,5132014178744612506526785484234889),(909,1382798666589732142444542366306068702817484834),(910,14499591230488700059682),(911,277331515939561726010775109666),(912,14794739135668052885538),(913,14499591248083033849922),(914,3187043),(915,1058448728581857446),(916,3186983),(919,3350823),(920,3186987),(923,3350827),(924,4766935778193287541307972288364679),(925,3186995),(928,3350835),(929,2515266397298923009767857142906908),(930,113259898847265),(931,2028448957264014187361744988487686),(932,3187015),(933,14647165200672710262850),(934,3219787),(935,14942313105852063088706),(936,15052993570294320398402),(937,2990435),(940,262473514573395310948597170186),(941,3285347),(944,8892389116445774422183),(945,3285329),(951,9298086813503637274674),(952,3285353),(953,1035908187906162790),(954,1080944184179867760),(959,4612194978516896579613),(961,8389361693),(964,5906292758),(966,1053922586415644778),(967,9335137998013806002377),(969,43433863626774),(973,76171219020333936612565192),(974,14563336217),(989,810742502202212376),(995,76473450479740094088970416),(1004,76171219020333936612573384),(1005,1139534413333651629),(1008,792729752825872427),(1010,141574081956652013061777192131489945632800),(1018,2535548817783755674507600392880145),(1019,508960090112991264),(1021,819735405792378934),(1023,626470506145563418837789630672),(1024,72845455409661261185933454),(1026,7600900817820719300686),(1028,963869287847886934),(1030,1008886590141939808),(1032,563013732679909480),(1034,1026919683100868776),(1036,32439351377949),(1038,132505983885488),(1040,1135006073687965820),(1042,70730462446173659377959064),(1044,123314603015258981840576578),(1045,626470506329972302883050610859),(1046,103366643605651),(1047,5906292806),(1048,8855473106452397064288),(1049,12683968544),(1050,9335137998015148032176),(1051,8855473083362115977266),(1052,1139543211440201929),(1056,72846193360509896199102668),(1066,1008923976758140986),(1081,9335137998015013798062),(1091,8671010148973494280327),(1104,16175112400),(1110,1135006073687965813),(1117,72846193360510446021640349),(1118,1085496717980852429),(1119,132506990485703),(1120,6980165699),(1121,6980165667),(1122,12415533088),(1123,1053956125748215946),(1124,125359158403281),(1125,11878719520),(1126,1035951067181686880),(1127,123616354679162591376637986),(1128,1049465170840576134),(1129,3959685142),(1130,1058459725644046478),(1131,1058459725644292241),(1132,6936818045462168944774),(1133,62126165327889),(1134,123157785346075),(1135,1026940026482163865),(1136,6510280784),(1137,63779258556504),(1138,126456320278555),(1139,5132046385739734056614862401945740),(1140,1026937277300465809),(1141,1058448728514674830),(1142,265743168031686678),(1143,463901001410535466),(1144,62126165450784),(1145,6899911046515263742099),(1146,1080949679992578107),(1147,3959685134),(1148,6510043150),(1149,65289410557456870878118033),(1150,15033565217),(1151,508955691529404448),(1152,508960089575915552),(1153,3691397158),(1154,1139543212648169641),(1155,6973711533054597242934),(1156,8389492795),(1157,1139543212648366288),(1158,2028478670243140771177216585777168),(1159,1139543212648317130),(1160,1085491219751624864),(1161,1139513522008596634),(1162,1085492869622636697),(1163,6752269527285920596103),(1164,1085491219751575712),(1166,1139534414273028249),(1167,1139543211977072800),(1169,9335079445721024561305),(1170,1139536065151606984),(1171,1026944424327389391),(1172,16980418780),(1173,42041724009313180107943578230047760545),(1174,62126433763345),(1175,1085463728806281351),(1176,1008923976489705526),(1177,123157516910649),(1178,68008792688825782694953014),(1179,14315123807345938333762),(1180,72846525437937515333279914),(1181,9596829725),(1182,32989308706842),(1183,968388282987126926),(1184,1139531657842524185),(1185,1139543212312625357),(1186,138550948626493),(1187,68722698223645),(1188,1035930179346415677),(1189,8855256867692672892945),(1190,62129319755814),(1191,1053968771675086944),(1192,123155772080155),(1193,842269899086766219),(1194,932347939015483531),(1195,139104395690157),(1196,72846193360509895997751472),(1197,1058460275534078091),(1198,138553498763357),(1199,8892371093803075444872),(1200,1040445877024571527),(1201,972895730300797011),(1202,1053956125546889354),(1203,6494024117452704669832),(1204,968388282986643591),(1205,131951865233441),(1206,8389361724),(1207,64328477147168),(1208,65289669010057027776749704),(1209,1135037413930401964),(1210,102816753819802),(1211,1085492869623087313),(1212,8855279414832968810608),(1213,2170465435547780508135207559380998),(1214,132506990485680),(1215,5906276408),(1216,3959603214),(1217,481917598876090382),(1218,8389279794),(1219,1053944579265749130),(1220,32439351566358),(1221,131953878499355),(1222,9298244509318241714379),(1223,1085492868750647503),(1224,32439284351002),(1225,463924642386993199),(1226,1884387),(1227,129207784136843),(1228,129207784038539),(1229,3691380768),(1230,71032804631086303169601739),(1231,1139543212648317098),(1232,1058448728581857422),(1233,68723436617760),(1234,1139544862318485724),(1235,53881573171255),(1236,1859767),(1237,57730937856082),(1238,16443449524),(1239,68916704763853643288092819),(1240,1139534413400612981),(1241,139104060407989),(1242,117653918908449),(1243,96218677321870),(1244,1085481323139809415),(1245,9335043396576731594800),(1246,4381495706021261461097490666356870),(1247,1085497268072218825),(1248,1139534414742790297),(1250,132506722107441),(1252,138552290484302),(1253,1085491220020134095),(1254,72846451628440476129616079),(1256,131951059410991),(1257,1139540460647653546),(1258,563012083009585200),(1259,564567458592767445992035500180),(1260,1085485721589465289),(1262,1085497268005109960),(1264,846779545692635279),(1265,1026944424662982860),(1266,8412710712440176369806),(1267,9298239994718128570424),(1268,1085491219147604166),(1269,9335137998015013806255),(1270,123709555318944),(1271,1013427577661161624),(1272,123709823721632),(1273,9335137998015148269772),(1275,819734300642893839),(1276,5906292761),(1277,247613398214211335395356065798),(1278,14027415695),(1279,56826413324833400894414988),(1280,563012083009732682),(1281,6174621755),(1282,1026944424662892697),(1283,132502963167313),(1285,9335110972568892022937),(1286,58830046748701),(1288,8892357563211104788655),(1289,32437740740630),(1290,68725986902042),(1292,114363102093451),(1293,58830785011762),(1295,927825092095434830),(1296,508966138500882511),(1298,563003285641101341),(1299,15089733922307694616582),(1300,8389042208),(1301,51132592922694),(1302,68725987016736),(1303,1058460275534569670),(1304,62129319985222),(1305,14315123789751940145186),(1306,1823994135250690054),(1307,48384350666807),(1308,1080977169930641450),(1309,114363102478471),(1311,8486466158589753508040),(1312,47832447057946),(1313,130307229155533),(1314,76171182131347189529133243),(1316,76472675635408810423017624),(1317,3959832618),(1318,8634008563437687357575),(1319,8892357587952868188320),(1320,47832514355250),(1321,1026944424931295389),(1322,1062978719843991756),(1323,2751725585),(1324,5839077435),(1325,68725986951200),(1326,123709354016928),(1328,6174728221),(1329,846779546498138282),(1330,43432856993809),(1331,8634112172071934607410),(1332,132503030833198),(1333,103366643630131),(1334,792729753094414482),(1335,13429788193594314203180),(1336,259998541189180248672323338274),(1337,15033630753),(1338,47832447057949),(1339,8892384612298606108870),(1340,1053956675907190982),(1341,9298244509318241714380),(1342,9335151511563212128460),(1343,2535581007851665260734022372622370),(1344,123615875086320927827410954),(1345,15089999657227509891106),(1346,247605539200129040543652315146),(1347,16617114724944771795730637837180223498),(1348,68726658031645),(1349,1085491220019650705),(1351,70730646913613844503167147),(1352,123616539322239865447612450),(1353,123159866687693),(1354,1085497266527469600),(1355,1139543212648267988),(1356,9596829722),(1357,30226208005707572233650182),(1358,56630687948822),(1360,55616380669045303061651592),(1362,14905419600110645796898),(1363,7785340978),(1366,102816485294234),(1367,5839142937),(1368,463919145969926223),(1369,7969961829224621981831),(1370,2147721230),(1371,1080977165501472815),(1372,846779542068232279),(1373,1139544860908806301),(1374,65288746528717261354746001),(1375,2068998919981883390543564107759622),(1376,8265132239754171080737),(1377,2028456387322359833842423351623686),(1378,247614305093061503154592694290),(1379,9335137998015013961932),(1380,43432857018385),(1381,116010692018355),(1382,20771540470983943131799324541116284994),(1383,68723436552224),(1384,8389279773),(1385,8892357587952868196564),(1386,9335137998015014084814),(1387,58830046773327),(1388,901257829432717505183217172523),(1389,1026944424863801489),(1390,1013430876330262673),(1391,1085497267669303441),(1392,58830449516621),(1393,68727060914268),(1394,76473192009122789901680778),(1395,139104060408025),(1396,59380809392207),(1397,8892393618398818992328),(1398,13282178212207149121608),(1399,6510051353),(1401,103916064104594),(1402,1139536064882999453),(1403,47832715681824),(1404,842273197286178962),(1405,307042983687456028022492430370),(1407,1058449279075721355),(1408,15369764897),(1409,62129319837744),(1410,8634044614779057307849),(1411,8855504625054531518568),(1412,58829375660091),(1413,1062978719843836079),(1414,68727060521001),(1415,797232803033186448),(1416,563003285909766176),(1417,1049465718582927530),(1418,1139540462862295197),(1419,1040428282691068039),(1420,56630755123279),(1421,102265050628110),(1422,30238717460505),(1424,247606446115881703097323814922),(1425,50583441170465),(1426,1085463728873414798),(1427,8670987639222433071242),(1428,6174687291),(1429,9297996768450533654542),(1430,569517707961641409315949715604),(1431,98531217830747915955060808),(1432,1139539913106686157),(1433,1058449279075868826),(1434,1085494517749383337),(1435,10470162465),(1436,64383048328715367900954771),(1437,1338782651207984607975840436797446),(1438,1134986279256711183),(1439,2109625644654627951987072470450248),(1440,463924643125338182),(1441,123160135016604),(1442,97318390079534),(1443,15089945614031377539106),(1444,481939041164943371),(1445,8892380109248801398926),(1446,932356186829086859),(1447,8486322025257252274310),(1448,262466865186225991416331493382),(1449,123159127375905),(1450,1085463728604979342),(1451,8670987641421523443850),(1452,508950193299922958),(1453,932345188155047969),(1454,109413622153383),(1455,932341891634348177),(1456,8117414157133615882380),(1458,7637771781922016583734),(1459,1040428282691272873),(1460,103366643761299),(1462,968388282986668167),(1464,128657893703713),(1465,134702389682322),(1466,1085497268004839597),(1467,76171182126845790266327114),(1468,98416425255046),(1469,508963387439718415),(1470,139104060137645),(1471,842273197621723275),(1472,70729023460506175280332935),(1473,8412526041763293757582),(1474,32439351566374),(1475,65288783381671362860073107),(1477,936862535235526801),(1478,29922832695026112912244742),(1480,8389460024),(1481,9298244509316563935374),(1482,8671005660219421368459),(1483,68917073748281311054004381),(1484,5132029055486136986701179913887948),(1485,1049465171377447046),(1486,10470228001),(1487,1035947225669755014),(1488,8633724795425248198672),(1489,129207784546474),(1490,113259361722383),(1491,463918595744325646),(1492,43433863675926),(1493,48384350765111),(1495,927843788289327131),(1496,1080966175620202523),(1497,1085496717980688557),(1498,8265078190510791786529),(1499,76170628643448889009602715),(1500,508960089509019662),(1501,68723436568618),(1502,163425616307353245215308726278),(1503,837768498281513018),(1504,8412526042313250930856),(1505,132506520920271),(1506,56826413423925238221193362),(1507,842269349062525062),(1508,846779546095444138),(1509,83572547854352),(1510,1139513522277163178),(1511,139104060145844),(1512,9298244509318241452204),(1513,8670996648620509708426),(1514,102816753819818),(1515,101716571013289),(1516,6862977020473640075402),(1517,1139543212312354989),(1518,842269349196808334),(1519,8892375604000980631728),(1520,1008908581582118970),(1521,1139543212648366256),(1522,58829241442374),(1523,58829241442318),(1524,1080992018774425760),(1525,563012083009732687),(1526,123708548259985),(1527,12483747926),(1529,8486430115491096485970),(1530,1053968768856514614),(1531,9335151511563211866284),(1532,1058470170803527855),(1533,1053969871657287846),(1534,138553297805468),(1535,1135030814645682332),(1536,123709823385689),(1537,623994626140594960057253593254),(1538,792729753027223687),(1539,788223404620783751),(1540,1026944424327389329),(1541,1139544862318485692),(1542,1085496717980590253),(1543,1139531664219070610),(1544,508960090381475872),(1545,62129655570480),(1546,62129655570479),(1547,72846193360505497414140073),(1548,58830046748698),(1549,1085492868750647441),(1550,72846451646456524242100439),(1551,486447590205251631),(1552,4787193422950786419182440184782988),(1553,1013423729169260689),(1554,9335151509361906786461),(1555,6510272537),(1556,58830784872486),(1557,837753099548024890),(1558,83568655515672),(1559,963870386016690230),(1560,131957033410728),(1561,76171219020333935337275560),(1563,1135035757279961163),(1564,5839077402),(1565,113259361976353),(1566,15033663521),(1568,941344690761965702),(1570,12415631392),(1571,1085491219280551951),(1572,128104850071694),(1573,53332153073696),(1574,8855364996965891448886),(1576,8412728725739174199456),(1577,65288783476248604570755208),(1578,927841582420713487),(1579,1085481323139833991),(1580,9335156008563756302517),(1581,70428415323580756971954324),(1582,1058470170803470504),(1583,1582191371073917348503010435743750),(1584,65289927079803932852248712),(1585,58830852251686),(1587,1085497268072161425),(1588,1139543212648112304),(1589,72544219988849090931982360),(1590,130305752514731),(1591,76171219020333934464827560),(1592,15772459214),(1593,16175112368),(1594,62126433959983),(1595,72846488521905530851418279),(1596,579425459516324627911827079302),(1597,2028471242300489109506482273075206),(1599,936862531476668442),(1600,1135033558256984169),(1601,936862535235256395),(1602,8707921672960638042284),(1603,14462490573459618586630),(1604,20605305834445075151186452002658992134),(1605,1053968764226060393),(1606,76472970648196653763477643),(1608,138552827355222),(1609,58830449401898),(1610,1035945026109628550),(1611,10470252679),(1612,85772310077578),(1613,1058442681200779430),(1615,927826745054322822),(1616,9335079445721964552407),(1619,1139543211641249949),(1621,8892393620598513311920),(1622,8412728729038313152669),(1623,124806650757288),(1624,8412557571359201657000),(1625,1026919682631073959),(1626,138554572185712),(1627,1026944420635943057),(1628,914334090999971996),(1630,63779258556472),(1632,16913440985),(1633,100065759068192),(1635,18777373921608059924081185396179214370),(1636,5838675990),(1638,9335133493863080468652),(1640,122105197400136856654594080),(1644,2028374673607142817089751238328326),(1645,138548935098401),(1646,20771540473460729425083411451777187874),(1647,8375664084311025746090),(1648,1139513522210095258),(1649,1053941280395296874),(1650,846779546028318867),(1651,1026919682631098536),(1652,927840490828922958),(1653,8486430115490425069607),(1654,1008919573410086987),(1655,117657945169943),(1656,8486322008206566809616),(1657,1008905284121591904),(1658,12483526683),(1659,963872585039691799),(1660,117659959230487),(1661,8634004068080235757582),(1662,6641602578039987363855),(1663,1035926881885814886),(1664,463903200970727471),(1665,1085495067438088337),(1666,43435675926575),(1667,129208052473995),(1668,47832514355238),(1669,136123914136696357036982884273683326713862),(1670,1135037413930401981),(1672,62126433886240),(1673,4026982425),(1674,968367938397724810),(1675,1008919572671488015),(1676,96218407903247),(1677,14942159963120948363279),(1678,3154296849),(1679,8634112172063478898702),(1680,594274089419844137426158207116),(1681,126454038577185),(1682,76473450479740095229968564),(1683,25840670949393),(1684,6899875013319594303622),(1685,58827831894033),(1686,122408351372412926619615298),(1687,65288746582760457151651976),(1688,100066027577372),(1689,43434669105184),(1690,30239187271695),(1691,90068884532268669761585190),(1692,123315045737123898500644930),(1693,53331616145440),(1694,72845344589573134576918664),(1695,1134986276773445648),(1696,846779546430816403),(1697,10847144907794660253719),(1698,102264782405689),(1699,842268247806033966),(1700,1013428127618302105),(1701,1022419930287661190),(1703,824255500577259655),(1704,14351864159359312551942),(1705,113262180548635),(1706,6510051384),(1707,1085496716705767594),(1708,1013428677307007121),(1709,4027015218),(1710,8412728726285708402833),(1711,76171182126842490523484202),(1712,14362001441),(1713,4027015223),(1714,8265132240304329556001),(1715,102266795671609),(1716,96768433111086),(1717,6457126068525012877334),(1718,14351864157160289263626),(1720,9335137998015349260457),(1721,391856601981779985),(1722,8597218666330316988586),(1723,1013430876934217881),(1724,8412728728488490205391),(1725,53331817357341),(1726,11878760480),(1727,30239724142609),(1728,32989308665885),(1729,1139543212648169648),(1730,68917073743777711762178193),(1731,1139543212648267893),(1732,131953610063929),(1734,5903665253400881897533),(1735,6936818045460759527558),(1736,76171182126832587670929450),(1737,4027015210),(1738,68723436609568),(1740,8389402683),(1741,68727262158908),(1742,1085495068646301872),(1743,64986551913254707258335368),(1744,9335137994166656237728),(1745,9298001285247925452954),(1746,58830046748731),(1747,1139536065151049873),(1748,842269348994678816),(1750,8633913992795529773222),(1751,139104060121269),(1752,564565645203929936007949082760),(1753,8855364980471941685280),(1754,2515288693821595256376713460154402),(1755,5301813265),(1756,932341891634348167),(1757,96768164479022),(1758,3288653839),(1759,1135020362305347662),(1760,1080977167783157775),(1761,932341341543014539),(1762,65288746528713412862705809),(1763,64987511238522682488291475),(1764,8855473083357954695207),(1765,211690075019395083),(1766,43432856961041),(1767,8389320733),(1768,932341341542989959),(1769,53332488675360),(1770,436892599530430478),(1771,100067639189653),(1773,1058448728513773600),(1774,12215058489),(1775,2515308499047396165929477815418908),(1776,391856601444909081),(1777,824254950418817166),(1778,8412526040113757782171),(1779,9335061411529963667552),(1780,463901001410535438),(1781,9335137998015282348220),(1782,14462706763836066160646),(1783,1085491219751206945),(1784,13355384919),(1785,7637758287067730985106),(1786,508960090113040416),(1787,100065222270992),(1788,819734301045547040),(1789,1134986277444886544),(1790,623994323983012566448336543792),(1791,1085491219147350155),(1792,131951865233435),(1794,8412557569709464420508),(1797,96768432914478),(1798,8486322025807343861928),(1800,53331481591834),(1801,1139534415279685789),(1802,102265050628118),(1803,508963388580814865),(1804,2535548817784198423396314847182882),(1805,1103507265045233832),(1806,12483518599),(1807,9297978721614015414304),(1808,102266795638811),(1809,8670987631525918793884),(1811,3154403342),(1812,62126098341920),(1813,1085481323140030609),(1814,8264983604474263158880),(1815,138553498443872),(1816,309519165075162510639734587426),(1817,8855473096552094556231),(1818,62871780292669494613074056),(1819,8154420235271450837128),(1820,463924643528040486),(1822,43985767284783),(1823,1139534415279661209),(1824,1035927976699158551),(1825,113261912113209),(1826,819754099772031033),(1827,53331616178208),(1828,1080962878159519856),(1829,594245071879327059109264850984),(1830,7674566190327541407759),(1831,32437740740622),(1832,9298244509318241558704),(1833,1135035756072149085),(1834,1040445325121503367),(1835,58827831918639),(1836,58830382293021),(1837,1010196854678518973768973959200),(1838,7181320203),(1839,1026919682966642856),(1840,262473513392673069347169959946),(1841,8633913981795178242106),(1842,481942341645951023),(1843,30225580676782081947467790),(1844,8855473085557246476344),(1845,1139514622124163105),(1846,1135009369000509454),(1847,927843781712404495),(1849,37887237359087562859652910133361606792),(1850,37887480728195765903539943364824760456),(1851,10402054158),(1852,481917599077490714),(1853,1135039055009611832),(1854,139104395600045),(1855,9298240005716868702286),(1856,968387183005720710),(1857,465519862336850895076083253388),(1858,68917073743773313178796185),(1859,8671005666816961405067),(1860,138550948364315),(1861,9298212957725321977899),(1864,1058470170803527819),(1865,927843780974084118),(1866,62129319903288),(1867,1139534415615197217),(1868,9298240005718479339570),(1869,1139534415615098913),(1870,563012078982660125),(1871,1053942375476756512),(1873,508965588677877839),(1874,7969808679346279465096),(1876,76473450479740095162712240),(1878,139102986379445),(1879,1135033560404377661),(1880,132503030800430),(1882,1139534415615557660),(1883,927827290380279867),(1884,837755300986978362),(1885,1135039062928457784),(1886,7600878292671192629274),(1887,1946296334),(1889,13623812122),(1891,842273747645841542),(1892,1035945572240769113),(1894,76170960747889306391732262),(1895,93469629595694),(1896,1135030265761988697),(1897,14315231909132372639788),(1898,59927343505434),(1899,8265105214309727010905),(1900,1080987070233444441),(1902,62128917250065),(1903,109408991109218),(1904,139104395993293),(1906,47834057793561),(1907,1139534415279661201),(1908,5839044630),(1909,1058448727910498350),(1911,85772107980828),(1912,9596829718),(1913,8264979100320919912480),(1914,1008906382290452540),(1916,1062978719844016334),(1917,12027736551604970176584),(1918,1062978719843991753),(1920,62129655373841),(1922,113260167282721),(1923,1085497266461343889),(1924,1085481865244311577),(1925,481918149437284378),(1926,1013430876934242385),(1927,100065222246433),(1928,128104447197230),(1929,1058449279075876910),(1931,9335137998015349252265),(1932,85771570855950),(1934,5301985309),(1935,62129655382063),(1936,58830449418317),(1938,1053968769124950074),(1939,8264961052936457420826),(1940,3948067134974747607087),(1941,129207046324394),(1943,14905446625006609326090),(1944,264950301936689644872428437518),(1945,131951059927073),(1946,8892344039765488893968),(1947,1085491215791685665),(1948,6174728251),(1949,72846488521905530851418254),(1950,1013428677306949777),(1951,1013427028039540881),(1952,3689646078158121992209),(1955,6577381426)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500204 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2c328823f0c71 0x1acc51883e90ea2 0x1b6c471830f0432 0x185c2ed83870f82) (w 0x1f2c3e187b90fa6 0x1f344f1845d0a7e 0x1f3c22683eb0fa2 0x1b143ff42198d8a)) (q (w 0x1f342b0821912ee 0x1b246ee86d88433 0x8643ea86b10a7e 0xac44cd8c2c8433) (w 0x294c48c897d032e 0x1ba432583a90f6e 0x14a43e685890dca 0x2f9a187c7d50432))) (q (q (w 0x12a427387950112 0xc3c4e585cf0f8a 0x1f543e886b10432 0x173c3488bc8861f) (w 0x1b9437385890726 0x177c58586b10c96 0xe1e3ea821904b2 0x123c11c843b1e55)) (q (w 0x139c3ca808b036a 0x27342e787c50952 0x3be2045c2190f9a 0xac434c83eb89aa) (w 0x192c321823911de 0x177c04585890dca 0x1ef436487bf0faa 0xc3c3ea86b1070e)))) (q (q (q (w 0x1624527408b8f9e 0xe6c4d186e9032e 0x1f043ea87cd1bba 0x1b243ea86b10116) (w 0xc3e2be848e8117 0x1f42045c6c50115 0x25dc3e2878f141a 0x16c43db89250b12)) (q (w 0x22c3e6821915a6 0xac414c87bc870f 0x31a4495807f0472 0x29dc25286630c86) (w 0x2b4c492838707f6 0x1f340458da112ee 0x1f021c3c9950432 0x56c32587b7162a))) (q (q (w 0x110c0c88637029e 0x65c56387d10bb6 0xf744ca87cd1b42 0x139c3ca80890f9e) (w 0x16a44e587c50b9e 0x1b1410c808b070e 0x1f544d88cbc8117 0xe4c1cc839b0f6e)) (q (w 0x2d1c1e44387927a 0x2fdc3b483931cd6 0x2ac20b87db0abe 0x1f442ed8e650bfa) (w 0x185c2dd87cb0f72 0x1acc35a86af1d2a 0xd4c65e86b10faa 0x1b143e78529185a))))) (q (q (q (q (w 0x3a6a1ffc08b0fa6 0x65c5ce85d10b6e 0x1ac43ea83ff18d6 0xd4c10c87cd197a) (w 0x1b143e78529185a 0xe1a10cc08b0fa6 0xd4c10c87c102b6 0x14a43628c2d0f9e)) (q (w 0x2e72045c08b0fa6 0x2b3a10cc1971c26 0x1a2a1c3c2c7034e 0x113636b83ff8786) (w 0x19ca22ec5db17d5 0x163449b44839486 0x22441f44f38b16 0x328452745618f3e))) (q (q (w 0xac02645659b42 0xae29e8141063a 0x22a0a0c5f31c35 0x1354251431d821e) (w 0x10a42688a768b97 0x10a410444d18c5a 0x62104c62d07b2 0x25f405a44298d8a)) (q (w 0x2644c0462d8d32 0xc7618e8cee8ccb 0x27a23afc4db1485 0x1b7c353478788ea) (w 0x1b7e221863715ae 0xfc43a58b4117c9 0x18f41248bbd0e66 0x16b45cc474b8886)))) (q (q (q (w 0x23d44b583c88f1f 0xd5453f479190c2 0x1ef604c819086ab 0x22e23e1c1a70f5d) (w 0xda23ffc8b507ce 0x9c438f43699482 0x69c0d187949233 0x72c0e3833a9237)) (q (w 0x24ae12a8a629243 0x22d24bbc3450fe1 0x1ac4353497d9916 0x1b924d8c4f51303) (w 0x161a4e1c5970cb2 0x13da222c159088a 0x28c442e44f782aa 0x2b1424749c790c2))) (q (q (w 0x276e1668c9a939f 0x264417882950675 0x23d647a886093bf 0x30624facced16ed) (w 0xd441e34a098b32 0x285e29f86da941f 0x287616782cb001d 0x3162511c1471321)) (q (w 0x7a437b86f50cda 0x291e021883e947b 0x21fc527c5db0c71 0x10c4294a5f90fa) (w 0x291e523884a94ff 0x5965b081650301 0x2eaa0c0c61718c5 0x12f46634a8d89ea)))))) (q (q (q (q (q (w 0x215c6fa8852953f 0xbc473c4aa390c2 0x2aae16f853c9553 0x210a2d6c5ad1525) (w 0x5164238ca1028a 0x211c65088430362 0x2b143c1884e958b 0x210a3c1c7dd0b12)) (q (w 0x183c5128ddd0ace 0x170a512c7dd0a7e 0x210c562c53f0b22 0x2bc63ee819d0ace) (w 0x2bc457ecddd035d 0x14fc0ce8a25109e 0x1f723c1c7830fba 0x28963ee819f158a))) (q (q (w 0x21322bbc3d70aed 0x127441f4ac59bea 0x192c23d84751e02 0x1e7c7708ae7109a) (w 0x15b45028da7124a 0x14fc41783e5108e 0x1e0c51288430032 0x6429f878919f2)) (q (w 0x32ac42644758f06 0x1b9c158867f0c96 0x281430a83a9064a 0x1b543ee884719f2) (w 0x11d442787830d62 0x289442187890a7e 0xc963c180190a7e 0x1bf46a884cb03d5)))) (q (q (q (w 0x196c57644758e4a 0x1b9c23a877b0e0a 0xe9c21c44758736 0x1dc439081eb15da) (w 0x11d417b873d0eb6 0x10644c286a70bee 0x20f43fc88450a5a 0xd6c35886d50442)) (q (w 0x45408d853f0c1e 0x11d641780188443 0x6423a82210f11 0x183c6ee853f0ace) (w 0x33e43c442218a7e 0x2bf223ac53f0032 0x1e7c0d085b10a7e 0x213c42384750b6e))) (q (q (w 0x11d63df83250442 0x212c2b084a917cd 0x369c22789c1126a 0x16c423a81bb1416) (w 0xc944238221109e 0x11d618d838a8443 0x1bf40ac87130321 0x171c2e1841509e6)) (q (w 0x12763c481150236 0x211400c882f0356 0x210c29f883d0ff2 0x6ac42144cb8442) (w 0x3222fbc2210a5b 0x2d840c28b65026e 0x3b7441f879f00f2 0x241c293884d1bea))))) (q (q (q (q (w 0x170c42784a90b12 0x237c2fb8a2d0b8e 0xc9429f88470996 0x1bd209bc2211086) (w 0x61428f81050652 0x41619283b516c2 0x5be1da816f08e9 0x1bf40478b6d107d)) (q (w 0x51c0c781910216 0x1fec00a816f02fe 0xed441e87f901f6 0x12a42b8810500e6) (w 0x1efc0d2853f0b8e 0x3ee19282211086 0x1b5407d841d09e5 0x171c37a86af135a))) (q (q (w 0x69429f883d108a 0xed411088430f7e 0x14fc2e18589064a 0x88442187bf034a) (w 0xca40f2805e81f7 0x15dc0a286f5135a 0x69419283b501f6 0x210c3df8c270032)) (q (w 0x1efc0d28e1f0442 0x884421853f026e 0x88409a884280bf 0x88442181ab0b12) (w 0x141c597856e81f7 0x1c7438587550ea2 0x1a0c42483c9072e 0x211442688e31bea)))) (q (q (q (w 0x119c41d883d0ff2 0x14fc11088430b86 0x1b3c1af835b083a 0x1d4446783c8820b) (w 0x364a09ac4bd153e 0x237a09bc23f072e 0x20bc12f86c51286 0x4dc3858751082a)) (q (w 0x4d442689a51096 0x1abc35986b1109e 0x1b546ee835b06be 0x20f43fc88450db6) (w 0x119c254883b108e 0x6ac29f88e10b86 0xf2a09ac2211086 0x1b3c3a883971522))) (q (q (w 0x4de35986b512de 0x17d4353890b17e9 0x34e45768507109e 0x1c74385877d0ea2) (w 0x14fc41e87f9108a 0x51633d82211086 0x5141cb89c50791 0x1b641ad835f020a)) (q (w 0x4d430a841d026e 0x23842e184a908ce 0x20f43fc88450356 0x20ec11088430a7e) (w 0x1efa07dc0fb00be 0x148c4eb41058346 0x6743ee413587ba 0x211c65b852c828b))))))) (q (q (q (q (q (q (w 0x5e46c24145828a 0x2fc742416f8206 0x2fe0248a5300f2 0x4f20a2c1451e1d) (w 0x5be03c8a0502de 0x33e400c8c2f0f11 0x4160a28104830b 0x3bc20d2c1bd1ab9)) (q (w 0x8840d2447599f2 0x268c42744cb908e 0x272a28fc83b020a 0xb1c2d8884d0442) (w 0x1e7c0828cc30a3e 0x236c426451f8996 0x1e7c08282211396 0x2ac5998a788a47))) (q (q (w 0x2edc2ea836b02ee 0x16ac65684cf07f6 0x148c2d88a530b5e 0x211c0c28ddd0a3e) (w 0x616265879f020a 0x20fc1b5cb970ba1 0x213430b88471296 0x147c265879e8a3f)) (q (w 0x147228fc8490442 0x1a4c4258bf50c9a 0x208c1e4883b074e 0xe1c1e5835d06b2) (w 0x1efc3cf8f41058e 0x213c28f81bb037a 0x41441e87f9108a 0x26ea1c3c84d132a)))) (q (q (q (w 0x12a416383c90726 0x16c477385cf0f3e 0x884082884d070e 0x12441f489fa870f) (w 0x64c086810b091e 0x12a441f85610a06 0x14762e789cb15a6 0x211c3fc88450b62)) (q (w 0x147e3df84cb020a 0x211c3fc88450a39 0x20ea28ec7bf020a 0x33ec47b852397f2) (w 0x14b608284870112 0x20fc4ec84750b95 0x115223ac1050a5a 0x13d45998019160a))) (q (q (w 0x10ec50185811076 0x20fc32a874a88ab 0x2fd44ec8f210c6e 0x13c459980191096) (w 0x160441d815909ea 0x211450186b90b0a 0x208c4248105107a 0x23dc291884a8a5b)) (q (w 0x41441f85610886 0x642a289f88a47 0x148c24389d90986 0x115423a852d08be) (w 0x1fe44228f411046 0x26542dd8105107a 0x104c3df879f0cf6 0x16bc2e6816d02ee))))) (q (q (q (q (w 0x213c28e858914a6 0x88442381bb0a3e 0x5de1c384cb1092 0xe1c0bb88bb0ba1) (w 0x152a0bbc221108e 0x132c3cf8dcd122a 0x20fc0bb8105108e 0x1ab41848b3a870f)) (q (w 0x28d43bb81eb0d4e 0x35c0ac80230afe 0x2d6447b8be7091e 0x1e7c2b08dcd14ca) (w 0x20fc082883d0ff2 0x132c41f879f096e 0x5dc2fa8387109a 0x6160dd818482ef))) (q (q (w 0x133c52982210ba2 0x17521c3c84702ee 0x5dc1c38221030a 0x270423d86f682ef) (w 0x215436c4185876a 0x2d0a1c3c33705e2 0x19bc4ab83270772 0xbc4355445587b2)) (q (w 0x1b641c388550a56 0x79c6d0832d0032 0x309461e4387832e 0x65c0f38da10cde) (w 0x368422a83870d5e 0x1a721c3c19703ce 0x16b41f184331cfa 0x19bc0f388c90a36)))) (q (q (q (w 0x7941c389ad0de2 0x30f21c3c66f16fa 0x65c0f385650772 0xe1e1a9838712ae) (w 0xee60ef824f1c19 0x255a219c3531031 0x3bca1c3c3870c22 0xd4c36b44559266)) (q (w 0xcdc6a1833488eb 0x130e47b883a88f7 0x358429f81090f11 0x36bc6cf8c531542) (w 0x2dc2265c049032e 0x198c27a8b5315ae 0x36c46b085890996 0x23f45808af50092))) (q (q (w 0x132e2da8a73032e 0x1bfc10480b90d35 0x3a944af80e702f6 0x1bbc22c80111072) (w 0x3400486630cde 0x36c407a85b31836 0x2bd471585b50092 0x316c6d780108173)) (q (w 0x319c783869505aa 0x2bd40cb8e2b0172 0x16cc47e8b011836 0x2e62658a7301ea) (w 0x82616a807701a1 0x4416b86270d35 0x306c02480b90412 0x23f45808a7315ea)))))) (q (q (q (q (q (w 0x2e661e85b3032e 0x1cc09e81271019 0x38b403244cb82f2 0x404752817b024e) (w 0x239c16b8cf3076e 0x12410484cb176a 0x306c0d5819714e6 0x16d405c83e311fa)) (q (w 0x892032cc3d0b66 0x314c6d7812b0d1e 0xb5c6798d2f1d4a 0x30f402482090172) (w 0xb4406412b832e 0x33c0bc8073027a 0x65c032812b176a 0x306c0d58a730092))) (q (q (w 0x16d405c83e311fa 0x26d2032cc3d0b66 0xf8c032853f0ad2 0x16d42d9858914e6) (w 0x652032cb01187a 0x16c453940b993be 0x3a5c61e412b973a 0x8963c08aec8413)) (q (w 0x132e277850f0d4d 0x211469686b10449 0x12744174225907a 0x107409b8dde899f) (w 0x1b6c36c821f04da 0x1efc6ee8cc315de 0x1634267801911be 0x14fc2e185c7145a)))) (q (q (q (w 0x41441e87f9108a 0x210c1928167108e 0x6e407d41378442 0x4dc1108577064a) (w 0x4dc110857681f7 0x38643fa83c8899f 0x21340ae8a57109e 0x12d426084bf107e)) (q (w 0x211429f85c30b8e 0x211c082883d0ff2 0x4dc1eb82211086 0xc9426781b90f3e) (w 0x8843628a928373 0x17e02f81b9026e 0x2354352863d1095 0x1e7c41f837d0b0e))) (q (q (w 0x204047805500ae 0x41447b807f02b6 0x3ec25185608373 0x23dc03f85c70952) (w 0x884421805f1076 0x1bf2192c1050a7e 0x1e7c21d81310d72 0x162c00d80fb064a)) (q (w 0x171c47b88d30372 0x14fc02f883b0b86 0x41441e87f9108a 0x17e09b82211086) (w 0x375a07dcc491705 0x4c61c5817f0636 0xd5a09bc51309fd 0x2b14421417f8d62))))) (q (q (q (q (w 0x210a0dcc105107e 0x145427f43259c3e 0x133e2c88582897f 0x75644381d516ad) (w 0x13be0f587530cb9 0x216a27fc5990e29 0x1c5455c898506e2 0x22b44b6839309ea)) (q (w 0x7a40f381e31042 0xd4c65e43718b12 0x266c79b87ea8a1f 0x31cc27382b10752) (w 0x25b428788a913ba 0x1b144238cff115a 0xf6c1b888890d92 0x79c0f188210be2))) (q (q (w 0x1faa1b8c58903d2 0x2eac568853f1aee 0x208427a83570f9a 0x78c0f488ad06e2) (w 0x143c67f435783ce 0x22b41ab88890d8a 0xd5e0f381e303d2 0x150c2a682dd1979)) (q (w 0x22b467f880911c6 0xd5c42386c70d92 0x2084435880f0bc6 0xd5e0f481e703c6) (w 0x31c44528cfd17cd 0x139c5e184a910f6 0x7a41ab88a90d2a 0x17c42f781e703c6)))) (q (q (q (w 0xf6c5068eb486af 0x22941ab89290b12 0x1a2c16387ac86e3 0xf9453c84a909ba) (w 0x33fc2ed86171462 0x79c0f181e90d8a 0x2f0c45483e107be 0xdc6452837110f6)) (q (w 0x7a41b88a611011 0xf6c75a81e703c6 0xdc61ab89290b12 0x2c2c05582091a21) (w 0x2f0c0a888a910b6 0xdc462e8a550876 0xf7c0f185ed03d2 0xe4c2d883db1d6a))) (q (q (w 0x16242f885f30de6 0x280a1abc3571252 0x17b40f48c5d0876 0x216c494858903c6) (w 0x11240588c5e86e3 0x280c47c801b01b6 0xf242e288d31652 0x21ac40784871602)) (q (w 0x22941c98357112a 0x1bcc2c4885b06e2 0xa3449485f10be6 0x2c46d2887a8163) (w 0x162442d8371114a 0x56c78540b19252 0xdc445280b10156 0x17cc379839310b6)))))))) (q (q (q (q (q (q (q (w 0x39141e340b18be2 0xed43f581b10726 0x22542f885f30de6 0x7a40f180b106ae) (w 0x3b5c2e1437183ce 0x24a42c483710d92 0x1bcc1da87eb0362 0xd5c44a85f10be6)) (q (w 0x79c0f481e30162 0x6c63268a4e8163 0x17b462e843b0dd5 0x2c44108357112a) (w 0xdc60f381e303d2 0x20841ab8a5b1129 0x78c0f481e70162 0x12cc51f887a87bf))) (q (q (w 0x22942ed8a010876 0x22541ed88a906e2 0x202467f882106ae 0x79c0f181e90162) (w 0xc2c1aa43718952 0x154465e896d0dca 0x203c45688e30b7a 0x78c058882110d6)) (q (w 0x22a425e81e903ce 0xd5c44a84a91142 0x7a40f381e319fe 0xf7c36486c5108e) (w 0x183c3638e4486ab 0x2284058882106e2 0x79c0f48ed70952 0xf7c1aa835703c6)))) (q (q (q (w 0x2c41ab8b008163 0x78e25486848163 0xa0f3c53f0da9 0x152425041e984c2) (w 0x2a7c2e2435586a6 0xdc60588da686af 0xf6e03f81091ced 0x27c1efc1ab1019)) (q (w 0x1754539409f91fa 0x1376478886087c3 0x143e3d48dfb0b89 0xaf2289c06f055d) (w 0x16da28ac8b91d16 0x1ac4768451b8162 0xf8a28ec6d70db6 0x2c449143e38162))) (q (q (w 0x148e05889248a3f 0x26ba295c0b111bd 0x2c4493452d8162 0x152e05889e28a8b) (w 0x422b2c0b11409 0x2c400740118162 0x2e058800a801f 0x27ca2b8c0b115d5)) (q (w 0x2c457a45778162 0x16ae05888148aff 0x263a2d6c0b11811 0x2c45e945b38162) (w 0x16de0588bde8b6b 0x32c22e6c0b11781 0x2c463b45e38162 0x17be0588ada8bdb))))) (q (q (q (q (w 0x37922f8c0b1196d 0x2c467345f38162 0x576058815c8bef 0x2732308c0b11919) (w 0x2c44ce465d8162 0x1b960588cac8d1f 0x306a375c0b114a5 0x2c473a46f18162)) (q (w 0x1d2e0588b828e4b 0x3aa23a9c0b11c09 0x2c4739475b8162 0x1df60588da08ee3) (w 0x24520a4c0b10291 0x2c44f247818162 0x1eb60588c508f07 0x70a1a0c0b10681))) (q (q (w 0x2c472f41c38162 0x1fae05888e88f9b 0x1aa404c0b1182d 0x2c4659406b8162) (w 0x1ce60588738901f 0x307240ac0b11415 0x2c450848198162 0xd1e05883469047)) (q (w 0x1f1a41cc0b11a49 0x2c46bc47c78162 0x216e0588f3a908f 0x113a26fc0b109bd) (w 0x2c4314444f8162 0x9de05882768c53 0x20d2435c0b112b1 0x2c43c748358162)))) (q (q (q (w 0x21ee0588a1c8f1f 0x4d238cc0b10e31 0x2c405f41358162 0x5be058816e817f) (w 0xdaa0d2c0b10349 0x2c4420436b8162 0x221e0588db09083 0x2942058c0b101f5)) (q (w 0x273c24840fb9266 0x222619983ca8923 0x20d244ac6c510cd 0xf2c30282b10726) (w 0xf4c4d348a186a6 0x47429a48a587a2 0x22541e883cd1153 0x22b60d383ca912b))) (q (q (w 0x1a6c15882d30f46 0x214412c8b0b1272 0x22544ca832d114a 0x214645288509177) (w 0x1a44017848d10c9 0x26541e783cd1616 0xcb445d88510952 0x264c413402f912a)) (q (w 0x21b41e983cd005e 0x18da017c353112a 0xf342fe848d0902 0x225443683d3079e) (w 0xf2a240c02f10de 0x1a5c1588353036e 0x135443484d90f46 0xf342fe86150d2a)))))) (q (q (q (q (q (w 0x21bc1e986370c96 0xf3c44a886d005e 0x28c2017c48110ca 0xbc43883d3079a) (w 0x173a017c89510da 0x1b1c41e41b78f1e 0xe646c043cf805e 0x1e8e57f8d8e8903)) (q (w 0x209e1e58d190325 0xbe01786c91079 0x1a9c29786cd1181 0xf3c436802f10ce) (w 0xbe1e883d3079a 0x6142e9878109d5 0x16c44f883710a3e 0xf3637685ce830b))) (q (q (w 0xf3e04781590321 0x1f221e8c3ad1a81 0x36dc3d743d3963a 0xb1c456452f90fa) (w 0x1ab41f289628f93 0x6b4430483d8bfa 0x23ac155821290a3 0x2f74556874a90cb)) (q (w 0x246a433c2590556 0x29cc434cb9d0a36 0x21be27e8b3890db 0xd5a438c4d916d9) (w 0x16441abc02f0782 0x225616082c50756 0xf942028a370031 0xaec15a8afa880b)))) (q (q (q (w 0x36241e348a584e2 0x23c245dcd11115b 0x399a460c8811c86 0xa6c0e38889108a) (w 0x23260178ba90132 0x1bf246dc8c10576 0x24601780970122 0xbc3de80591ad9)) (q (w 0xc1c5198091053a 0xce419a899b01b2 0x206c4268dc91b12 0x22ec46088db114e) (w 0xa7402c81908123 0x28cc5528d6d1a36 0x20dc19c80d9060e 0xa346e488bb1336))) (q (q (w 0x3624426881b114e 0x11942144097805e 0x1c12460c84d106f 0xce419a8d6d060e) (w 0xad44608293011a 0x229c45d899b0566 0x25c6c4884d1036 0x7c55f48c1805e)) (q (w 0x14d42a3805302aa 0x13d43c48193031e 0x2a344474547805e 0x17f420b86d491b7) (w 0x2b5401e48df8c32 0x239e12e899e91c3 0x161c0298a2b0e8d 0x150c4fd84930b02))))) (q (q (q (q (w 0x14e01784f50a9a 0x71c0e68e391025 0xf3c6b684f28e8f 0xbc2e385c3095e) (w 0x13cc20b8be4895f 0x22ca2dec02f0b7a 0x15f46ea48e987ce 0x238441c41a98352)) (q (w 0x23e60178a869073 0x6ec6308231027d 0x24aa118c0f50ace 0x23d41e3490b8762) (w 0x248e1488e4e922b 0x99c10d81c51c9d 0xdec48a879105d6 0x229c40d818f06f2))) (q (q (w 0x25ac47a87f110c2 0x362473d41c5805e 0x24565d881c48f23 0x5ba492c5db1169) (w 0x15b4375416f817e 0x12342bc8ab08adb 0x123644088b11c66 0x249e0d18393141d)) (q (w 0xd0406780bf0199 0x15b422740bf89ae 0xe6c68940cf86d6 0x6ec067456d90c2) (w 0x220404488f6819f 0x1f4c2f887b3019e 0x262c364888f08de 0x48400b492990c2)))) (q (q (q (w 0x12fc0be40178212 0x1f4c07a816f01e2 0x3d043d981bd155e 0x206c29484f5002e) (w 0xbf40d680ab114e 0x874017892902be 0x240af84cc802f 0x3d04055416f801a)) (q (w 0x17c479944bf805e 0x5e00b81a30fa6 0x213429f856711b5 0xdac44044cd802e) (w 0x64a46dc1bb099a 0x1ecc46d80891e66 0x5c426811d0be2 0x24a62c4871491b7))) (q (q (w 0x1341eb84310f59 0x223c0918c610462 0x6ec2f884cd11b6 0x3734440404d8012) (w 0x1b942e984c9099b 0x1332264c1a10a96 0x213418e84c906d6 0x1f4c3d981a1002e)) (q (w 0x5fc45c41a1809a 0x1f4c00b884d0b62 0x5fe0d0888f009a 0x223c0bf879d0ba1) (w 0x5fe02687d30342 0x5c426831d0501 0x6860bf81a5009a 0x5fc0d0851b111d))))))) (q (q (q (q (q (q (w 0xcdc4938a6a82ff 0x21342b6815f06a2 0x1bdc59984828343 0xa062d8815f076a) (w 0x26b2241c98910c1 0x16c41408abb07a2 0x68445c428182be 0x1ecc68e80ab0502)) (q (w 0x1f4c1a88483037a 0x2134026831d02fe 0x38040c74017802e 0x13600b896b002e) (w 0x17bc22b85df0661 0x282445a8371001a 0x38043f883711172 0x474447831d002e))) (q (q (w 0x2b220bfc881009a 0x22040bf87b30336 0x21920bfc0170fe2 0x12fc55a81c500fe) (w 0x3804453881b01a6 0x47444786c5065a 0x1fc40cd8009009a 0x34d461441a1802e)) (q (w 0x2ad403f896507ca 0x1ecc0cd81a1116a 0x1b1445880170fe2 0x474447800d02fe) (w 0x159c0bf8f3d009a 0x13408e831d111e 0x5fe0698914809b 0x66e02686c91099)))) (q (q (q (w 0x22e40cd8dcf111d 0x5fa0cdc0170fe2 0x6b425f417f802e 0x1f4c1b887b302fe) (w 0x25ac453881b0222 0x66c00b804d109a 0x5c4b58e01031e 0x5e026884d043a)) (q (w 0x5fe2218ad91925 0x17820cdc02f12f5 0xbc38141a1805e 0x160178004838b) (w 0x1c2210ec02f0e0d 0xbc5404281805e 0xd46017865e8663 0x1d3a1eac02f07a9))) (q (q (w 0xbc49b44bf805e 0x133601787508993 0x1bf22b6c02f0e45 0xbc38045df805e) (w 0x1436017850c8bc3 0x289a32fc02f1469 0xbc5de46e5805e 0x7c601781f08dfb)) (q (w 0x3372380c02f14e1 0xbc6964703805e 0x1c260178d0a8e0f 0x346a391c02f1a71) (w 0xbc6b6474f805e 0x1e760178d508ea3 0x2b322cec02f0b39 0xbc71848db805e))))) (q (q (q (q (w 0x24ae0178e66924f 0x188a49ac02f1911 0xbc1724623805e 0x2ee01780ba85cb) (w 0x2432154c02f0551 0xbc386490d805e 0x20a601788288e1b 0x317a304c02f0c11)) (q (w 0xbc0b44937805e 0x252e0178e5a82d3 0x3cc24acc02f1e81 0xbc16e495f805e) (w 0x154e017855285bb 0x19f216dc02f05b5 0xbc1cf467d805e 0x187e017861e873f))) (q (q (w 0x20a4b1c02f1675 0xbc3f24083805e 0xbb601782ec8fcb 0x38623fac02f0fe9) (w 0xbc279496f805e 0xbe017849c89e7 0x97a24ec3a70e01 0x794485428b8516)) (q (w 0x67e0cf86089217 0xf22304c76113b5 0xdea1b9c19106e6 0xd1c5ce4761829a) (w 0xd1e0cb8c3d166e 0x37da4bdc9450791 0x263e1e483c7058e 0x22da4cec2f30675)))) (q (q (q (w 0x269640f88ab0c46 0x22724d3c5df0991 0x9ac37e49af8356 0x9ae2218c930c6e) (w 0x312a0d4c1a91b6d 0x26d644884b5896a 0xd4c36c86a3066d 0x185c37087d48db3)) (q (w 0xf2c1e28d230346 0xaec6a780aa8dc3 0x1c12370c6e10562 0xf241e583a706be) (w 0x3b943e049bb9452 0x2845aa49c590a6 0x1c4d48b56939b 0x3a5c58d49cf8152))) (q (q (w 0x2c6a4ebc3190b62 0xd8c37a891b0b62 0x275c1a4831f0646 0x2c6c2d781828647) (w 0xc7c1b183211236 0x217470b88508307 0x34fc7368bbb10a6 0x246c0d98b36863f)) (q (w 0xb8c18f81b3832e 0x19e403d81830692 0x9c03f800b0646 0x97c4ca8e1d0142) (w 0x16d412882390d92 0x82c05486c7000e 0x1e5203dc9cf005a 0xf2c16381930222)))))) (q (q (q (q (q (w 0xd2c1b2891b00fa 0x1fc03d81e10602 0x82c364825f0142 0x1ee4e78009005a) (w 0x214c42e8cf71539 0x1f612f80c71346 0xc041a583651236 0x2eea0c1c6c903c2)) (q (w 0xd2c6a2834905c6 0x1e0458d407d80fa 0x6cc3648e6d00fa 0x1ec41c81830016) (w 0x26542da823904a2 0x1fc1058009000e 0x1b1c05480a1004e 0x1d2a016c02d139e))) (q (q (w 0x1ee15683010456 0x27ba0c1c6e113cd 0x102c01c80c3007e 0x25ea061c67907ae) (w 0x1ce41a08f3f173a 0x1ec16c82b10186 0xab4004800717b2 0x23ac36489a90d8e)) (q (w 0x33da061c20b005a 0xf9477484f51652 0x162429180410072 0x97c06183710632) (w 0xb640f083490d92 0x240038bd900f6 0x82c01688eb055a 0x3ab409583ca8083)))) (q (q (q (w 0xd8c36481830696 0xac436380410696 0x1c5ec807b055a 0x24105802d11d6) (w 0x13543488ef88083 0x10d421380388187 0x31a0c1c5d50ae6 0xabc11c825f00fa)) (q (w 0x26540618183032e 0x23ac36482ad0d8e 0x1f6105802d0082 0x172c4dc863f13b9) (w 0x1e0459b897a818f 0x31c4e682b100fa 0x1b1c15689950186 0x82c157804111d6))) (q (q (w 0x30c06388e1005a 0x2f6403d82ad055e 0x1043638995000e 0x82c01688eb0012) (w 0x63c1ae867c8083 0xe5c3ea88ab103e 0x197c0eb407b959e 0x63c1ae807d874e)) (q (w 0x21643fe87c110c6 0xf241e5830b00f6 0x42415682b1002a 0xb44758041024a) (w 0xe6c6c9407b8416 0x1ec0d187c10faa 0x10409282af0472 0x1ee105802d11d6))))) (q (q (q (q (w 0x27c43a583b71491 0x4ac5ce82191bc6 0x3512061c1971236 0x2f6406183cb11a6) (w 0x424092807b000e 0x23ac02082ad0562 0x2d22016c20b005a 0xba418a4041888e)) (q (w 0xe541ad86bb01e6 0x1cac2f0856d0e3a 0x1d44382407b83fa 0x226c2f887d28187) (w 0x25ac79981ab0346 0x3ce520856e818f 0x1542ca412b9316 0x91c36082e48307))) (q (q (w 0x229c4cd899111ee 0xf1a0d9c8b51036 0x120c08c81b3072e 0x1c120d9c8611316) (w 0x4dc07842198bbe 0x9463268042826f 0x293a174c2ed149d 0xbc405942ed8c96)) (q (w 0x34ec3a884f28603 0x163c40f88ab079e 0x13c42ab89a68617 0x170c2e2845f00ae) (w 0x16440c88a031af6 0xc7e21b86d6862b 0x16242c7803d10c5 0x35540b483c88643)))) (q (q (q (w 0x5a60a785c30b8a 0x13ec26684490501 0x160c70885850036 0x53e0a78ab5031e) (w 0x6ba191c057126d 0x11842e2435d8b12 0xf1a1b1c4ab091e 0xd6617b8359060e)) (q (w 0x13ca187c30f0b89 0x178438b43658bbe 0x12bc2a884c88817 0xb2221ac3cf0ea2) (w 0x240c1ca8397042e 0x23f2223c6051336 0xfc75242cb8596 0x16641a24449824e))) (q (q (w 0x17843aa434592da 0x16664bb87f288bf 0x1162b481270089 0x25c2119c2330a01) (w 0x1dc1f1800b0806 0x1b241b345af80f2 0x11240a180d10456 0x16d60938197007e)) (q (w 0x65c2da85d511f9 0xf822dac19707c2 0x5e402243e1832e 0x16ba022c5d70dd6) (w 0x11240a1813d0206 0x49c02288fd007e 0x1160cb85b507c2 0x65c02285d51879))))))))) (q (q (q (q (q (q (q (q (w 0x5e60d58896808b 0x4121f0c1ab10ad 0x1b1436481791bd2 0x1fc05082b10156) (w 0xfc03c80c901a2 0x159c2958c3d11fa 0x1164368045032e 0x2cdc2b386eb0ba1)) (q (w 0x10c40cb891b11fa 0x146c5ce45af808a 0xfc33cca730b6b 0x140455945af8b5e) (w 0x2408185d10dd6 0x21a42b38127027a 0x174235dc5af032e 0x3a9409e86bb016e))) (q (q (w 0x65c43481270ace 0x2aa05bc5af0012 0xd9c1158c050422 0x50c22484a90d92) (w 0x4f408186f10d8a 0x29cc2d78197024e 0x11405b88fd187a 0x185c1ff8e94824f)) (q (w 0xffe3628178827b 0x31c29f84a9027a 0x4f647e85630de2 0x2dc5398127008a) (w 0x2de2b385d0808b 0x1752093c7eb0945 0x6743ef4449832e 0x251436481051ac6)))) (q (q (q (w 0x16be2da83710a36 0x3102026c04d0ee9 0x65c0918c610462 0x4a118c567008a) (w 0x27b42754013834e 0x14f2275c567032e 0x13ac21284310466 0x2622119c567032e)) (q (w 0x4241dfc93d077e 0x69c3d0815b0466 0x246c59b82310f02 0x1b2408242338b5e) (w 0x5cc28042338466 0x5ce1ee847908fa 0x10c663080ed0e31 0x11f621280451d01))) (q (q (w 0x29ca0b9c2ef02e5 0x2d5209ec233027a 0x7b40fb80ab013a 0xbc436281791206) (w 0x27647e86c9020a 0xd4c29e81091311 0x41461e84e90a02 0x1141ef809d0d92)) (q (w 0x8cc1f0847d027a 0x13f40b983e2813b 0x48c630853d0092 0x65c23e813d013a) (w 0x8cc47e8c3d14e6 0x157c20b894c813b 0x2d1c153876903da 0xdec36d83090472))))) (q (q (q (q (w 0xac41e083c306f2 0x2ac345844d014a 0x226c0ad8211119a 0x5e40d5880b1126) (w 0x13643f585030d8a 0x29cc47e83e1025a 0x4f604e84a90a52 0x135c48d80cf166d)) (q (w 0x23f204ec09d027a 0x4f60cb891b1a92 0x11220b9c19d0b31 0x10ac0554233813a) (w 0xc26364893285df 0x2c921bcc0a50155 0xdee05289dd18da 0x2d6c18b8a231b8d))) (q (q (w 0xf8c09f86c909fa 0x1f341ef88d70202 0x8e413a8d15130e 0x65c15682af059e) (w 0x2941f08c3d008a 0x25340f6809d027a 0x12941f2837b018e 0x27409e80a50946)) (q (w 0x41213ac23302f2 0x4fc1a586c91a02 0x27c156c12301ea 0x5e461e8045032e) (w 0x65c15642af8156 0x1b240a242ad8156 0x3345b882b11e52 0xab41ef807312b6)))) (q (q (q (w 0x65c13a80ab055e 0x30f404e813d008a 0x516119817907c2 0x12471a888707bd) (w 0x8cc61e814507ae 0x27409e8045032e 0x8e42ec8ba2828b 0x1fc1f281b50c06)) (q (w 0x8ce0fb88d5145e 0x2dc47948e4d1305 0x1b2408281f70466 0x5e41f081970156) (w 0x15a42b183e300f2 0x159c61e809d027a 0x108c0634233828a 0x59400883b7135e))) (q (q (w 0x1e0c02382d30596 0x8cc05280c9019a 0x1140cb807107be 0xf8c03c81790a7e) (w 0x27409e85690ac6 0x19e40a28567187a 0x3522038c09d027a 0x4f6436809d032e)) (q (w 0x2e1a0a2c6b11021 0x190c22883df1a2a 0x514325864114aa 0x65c30b8cbd0696) (w 0x30f44ca886d008a 0x4f4358807102f2 0x31c77e89dc828b 0x192c4ca809d028a)))))) (q (q (q (q (q (w 0xf8403889af1212 0xc2436b4145827a 0xbac1b787011b36 0x8ec36f86a909e2) (w 0x14642ed86530caa 0x32120b2c6b116e2 0x31c34e82d305aa 0x14fc36a88e30c2a)) (q (w 0x23f44ca809d028a 0x24240b2864b0d62 0x1c45a98179135e 0x13320a2c13d07c2) (w 0x1ad435981658e16 0x41417881f30d52 0x194451883e90d92 0x185c46185db0c9e))) (q (q (w 0x10c429e42338bd2 0xf5c1ef8d15081e 0x190452a864308a2 0x23f461e8045032e) (w 0x110c119863684eb 0x15b43b342338bb6 0x3a5436b850b0abe 0x224c1e184ad0962)) (q (w 0x192c5108c130d0a 0x185c1198b7104ea 0x5e44ca812d0a52 0x4f41f0814516a6) (w 0x4f4111807110da 0xc9c1ec89dc825b 0x176c22186370c96 0x1942938ac716e2)))) (q (q (q (w 0x1965a98179132a 0x1a422d887b0199 0x2ac6108485076e 0x8ec31b82430c96) (w 0x65c5b885db0886 0x23f403c8b5307c2 0x14ac2bf8b31187a 0x19409685630ad2)) (q (w 0x4f461e8179028a 0x1964368071013a 0x21ec03f8de90155 0x4cc06880c90562) (w 0x2aa034c0730202 0x8ac0a1407185a6 0x19204ec04701a2 0xeb40bd40658d8a))) (q (q (w 0x1b245e240cd8202 0xf7c0b0825301a3 0x79403b83b113fe 0x29cc0328045032e) (w 0x34203bc8fd187a 0x3460cb8065019a 0x183a096c2d71a79 0x192c29f816b1266)) (q (w 0x88c21c8b710c8e 0x65c29586c9025a 0x29cc03b800f008e 0xed44d7839311fa) (w 0x1b9a099cc3d00ca 0x10e45b886470c96 0x11c09682230d62 0x23f403b800f14e6))))) (q (q (q (q (w 0x2af2096c197187a 0x4b44d741298252 0x2b042c4896c825b 0x2740348178827b) (w 0xf8c08284250802 0x26bc094813d0206 0xe4c1da8133025a 0x3403b800f01a2)) (q (w 0x30f40b080cd11fa 0x1a60cb806514e6 0x25b4362858f1061 0xf8c034804b0d62) (w 0x4a4096813d0206 0xe4c1da89af0266 0x3c00688fd01a2 0x29cc61e8161019a))) (q (q (w 0x12e03b819700ca 0x41414b81f707fd 0x29cc0cb842d0252 0x27544d7406991fa) (w 0xf8c23c8d65076a 0x1dc4111810300d2 0xac416b822b0952 0x259c0558b710192)) (q (w 0x8e412b825d00ce 0x33400780470096 0x29cc032819702c2 0x3e03b88fd187a) (w 0x11c6cf822b0e49 0x3d4066817d0022 0x3c1ef815f0246 0x29cc0328045032e)))) (q (q (q (w 0x3e03b88fd187a 0xf8c00882fb10dd 0x48c07a88fb008e 0xf7c295888702be) (w 0x1dc007807300f2 0x65c5398c3d11fa 0x2aaa007c065008a 0x35642e8804b881e)) (q (w 0x1140cb86c512ea 0x3a9409f804900ca 0x65c0ee812301ee 0x1260078567008a) (w 0xbfc57c817504f5 0x4d42d6406783a2 0x17541b380670246 0x1140cb86c90ba2))) (q (q (w 0x124007856700ca 0x48c71b85ac80d3 0x1142e885d500ce 0x4a4023804900ca) (w 0x65c007856700d2 0x4c11885d48093 0x65c2b38049166e 0x3c434800f008a)) (q (w 0x159c6ac8b36808b 0x3c0cb886d019e 0x19e1b88b368093 0x1940cb886d030a) (w 0x37bc0b94069801e 0x1a4007886d0ace 0x8e451c80aa80d3 0x146c3648af916fe))))))) (q (q (q (q (q (q (w 0x21b403481610f02 0x114006800f00ca 0x69c6fb400f8092 0x784083804e808b) (w 0x13e15d892a8093 0x19636285491119 0x1a64698e470869 0x1de264874907ed)) (q (w 0x1b6a03cc0950dc9 0x1d6204ec5c7140e 0x1bd445b40c982b2 0x3362c486af0d62) (w 0x3460eb858d097d 0x17e4032c065115d 0x34417389030d52 0x205c06686d7043e))) (q (q (w 0xe4c2a885571146 0x1a6c45a40cd84da 0xac436b86150d06 0x17fc03240d18952) (w 0x19636689030d42 0xb240fb86c5115d 0x19410b87e50976 0x34436686b506ae)) (q (w 0xf1c13680cd0b8a 0x15242a88e9f111a 0x19619688a3102e 0x30a2066c155031d) (w 0x18f200ec01d003e 0x2aa068c05900b6 0x2f740554103849e 0x48e15580aa820f)))) (q (q (q (w 0x2aa094c35d0b85 0x219c055412d9b52 0x4d636c85308267 0x642017c02f105d) (w 0x377419b413d81a2 0x50e6ed80aa827f 0x105477d874909e5 0x5162e185c7105e)) (q (w 0x384461c8b510321 0x5f60af83d082eb 0x1524516881f005d 0x45408d828083cb) (w 0x5142a38e110e1a 0x8ae16683b8843f 0x8c643e8df51161 0xba119c54904bd))) (q (q (w 0x2744495424f9036 0x213c57b886284a7 0x9d61f3884a84bb 0x1f7213dc5e11bd9) (w 0x175a155c1771b9e 0x14d429f81871252 0xab627a8197105e 0x23da157c1770fb9)) (q (w 0x20ec710821f0e26 0x87e27a843f1086 0x474520854711b9 0x13d4315843f043e) (w 0x24c40dc421f8032 0x20ec0cf87dc8597 0x16120cfc8450ff2 0x111a166c5c50912))))) (q (q (q (q (w 0x164417887d70fd2 0x11540cf82cd17c2 0x1ef40c88a650d8e 0xb5667a8c3d0cf6) (w 0x269a0cfc19f1085 0x2740c98551012a 0xf2c69d82b1086a 0x391c42c87fd1ace)) (q (w 0x23740ad81551c42 0x26cc65742d7879e 0x1c542b74309994e 0x20e478b83090b12) (w 0x34ec21a43098cc6 0xc5e72388591076 0x1e142f2817f1145 0xd5e1b4856e864f))) (q (q (w 0x1b1c24382d70612 0xe9c18f42d785aa 0x1ac451483cb1a76 0x3a243fe8d670c0a) (w 0xc7e46e815b1c42 0xb342c7830b109d 0x2272185c191031e 0xc2c42b88431b2a)) (q (w 0x19ec2fa82d7063e 0x3b5427742d78d8e 0xc244d789091362 0x2c242c38b71087a) (w 0x35841f084f502b6 0x19ec2fa82d7001e 0x124a16ac2d5090e 0x110c181819b0046)))) (q (q (q (w 0x19bc42f8bbf14fe 0x1a646c18b350c96 0x133216bc859090e 0x28b45888a830aa2) (w 0x12a416b8e6d0b1e 0x24ac18782b1056a 0x55442c8e471a76 0x1ef474988f711ba)) (q (w 0x2ac04c8e27090e 0x361c4d742d785aa 0x1de40f589b10d4e 0x46c2c48b710502) (w 0x19945948b09088a 0x35841f084f509ee 0x389c2fa82d7001e 0xb5616a80ab0132))) (q (q (w 0x177a16bc31710ad 0x212c26484430d72 0xc9a184c3cf108a 0x34ec18480690ea2) (w 0x146472382cd0b16 0x64404a818f079e 0xc2628d825e859b 0x1f046e68cc90f42)) (q (w 0x1e82185c781063a 0x3854532831d0bde 0xac40e1830b19ea 0x70e363883b1336) (w 0x1b5c1d3855d086d 0x35141e383cb0c1e 0xc2e35887fd0f82 0xc2c3c089451d71)))))) (q (q (q (q (q (w 0x17d40e188631452 0x2b7a0e1c2d50cf6 0x2284331856105a6 0x1b1c0ad848706ae) (w 0xb5447b87bd0156 0x3982169c1c302b6 0xf1c175821b108a 0x356c1e48d631b26)) (q (w 0x1e0418e430b928a 0xd84205430f82ee 0xbd4318884f04ea 0xc2c6b183c70396) (w 0x234c18789451ab6 0x254047815b0f7a 0x70c16986c711ee 0x14fc59141c385aa))) (q (q (w 0x139c2e985d50b12 0x65c0078d61046a 0xc420e1c2d50386 0x15843ee83711bba) (w 0x139c0de86b685a7 0xc2e1cd893c85ab 0x26fc187c5230b9d 0xc4677084d50aee)) (q (w 0xc5e12f8855005d 0x20fa18fc3710f41 0xc4410f43279142 0x17d433183270d8a) (w 0xb92188c6c70386 0x4641cb8217048e 0x24f44cd8991170a 0x20fc72188d311ee)))) (q (q (q (w 0x200c4298d5310fe 0x1b1410f432790f2 0x3b8453c43578bea 0x6dc29f8221080a) (w 0xc44193835709aa 0x220a110c1c30d8e 0xc46429883f1b2a 0xd766b3860f10c5)) (q (w 0x2bdc3ef80cf1855 0x9741558ad11756 0x1b1412f821f09ea 0x17d411086c70622) (w 0x228441d421f8386 0x9762a48f268443 0x1fc63f84a91895 0x974546884311ee))) (q (q (w 0x29e212ec4f502b6 0x1e0478243118b42 0x1f021b3c74516a6 0xefa1b7c3e10f02) (w 0x65c48f83e111ba 0x41408e81c306ce 0x6ac0078d610d8e 0x2374185437b843e)) (q (w 0xee60d583e1135e 0x174c3e085891e71 0x68c1bd83b909be 0x13640078d61032e) (w 0x4140e18367046a 0x1ae20e1c21f0d8e 0xb9c44a421f8896 0xb5c1e3833714b6))))) (q (q (q (q (w 0x21842a884b31336 0x214c41d8d6710ae 0xdee42c87fd1546 0x1a60348557095d) (w 0x206c4538d890906 0x15ba1dcc1c3109a 0xee61dc84b31896 0x220441f83550add)) (q (w 0x70c363837b0772 0xf0616282e48773 0x46447b899b011e 0xbc449e8337072e) (w 0x24cc40588931136 0x56c1dc88771086 0xdee36381c306f6 0xc7466483091c29))) (q (q (w 0x63a1dcc3710f82 0x1d441fc80d50afa 0x1874341867f0342 0x1b5c0eb87050eae) (w 0x1ac41d18a831386 0xf3c1dc886306ba 0x1f2416082c50f42 0x359c430899b078e)) (q (w 0x21643fe88531076 0x56c079884c87a3 0x70c1bd86c707a2 0xe5c1e040f38bea) (w 0x263c3cc87ab1336 0x5dc16943f78ac2 0x266a169c371063a 0x213c40f88ab0782)))) (q (q (q (w 0x213a1e0c3970736 0xf0449e8177068a 0x23c04a83f705a6 0x3cc53288f711a6) (w 0xdec36383d102b6 0x2da079c5f50386 0x220c12f85b10376 0xc2c5208eb70f8a)) (q (w 0x3cc41f893d0602 0x17d436383d102b6 0x240205bc37b0386 0x2b72079c2c70982) (w 0xc062d882d3837a 0x1b1c0e1812b1099 0x359c25088568257 0x2dc24383568617))) (q (q (w 0x162416943578d8e 0x13d4520858119ea 0x308c362843b04be 0x38a405587c90f42) (w 0xd5c095883b1ace 0xaba169c0b70d8e 0xe64362825f15ee 0x3b0c12f437b931e)) (q (w 0x23dc03f86c50946 0xb4c1bd84d702b6 0xd5c36380b70256 0x2dc0e180c6816f) (w 0x41408e83be8257 0x35841f088dd0d8e 0x70e05b800f0356 0x68410e83ef105d)))))))) (q (q (q (q (q (q (w 0x13dc22281eb0eee 0x1ac41f389b11386 0x1e843e0837110c6 0x13d442c87fd10a6) (w 0x7c2a1807683d7 0x14d43c48195082e 0x13d42c384610f26 0x56c1df40778e2a)) (q (w 0x4740d181a703d6 0x1b1c082800f1ac2 0x2dc2fa812b0386 0x1e842f887c08257) (w 0x414022898883d7 0x135c0528c7e85a7 0x56c05c80ab05a6 0x41408e828503d6))) (q (q (w 0x69c6b084f50d8e 0x2dc00781a3033a 0x2de0e1812b090e 0x1a1a034c06911a5) (w 0x188a05cc5e70bd2 0x12f408a84cd119e 0x312c4698e110b16 0x21143fc884b0cd2)) (q (w 0xd4c499835b06be 0x29405f412b82b6 0x17120e1c7a10f82 0x23220f5c4ab0b3e) (w 0x266c42742858562 0x87439a42d3959e 0x372a125c24b06af 0x254172437b8402)))) (q (q (q (w 0x64c16082c5011e 0x181442742a98552 0xf061b88796877f 0x414499811d1311) (w 0xbae175870287a3 0x28821fbcd17009d 0x35821ffc5e70bd2 0xf4600783e107a2)) (q (w 0x34ec26685511295 0x107436a41eb83d6 0x4640c94225844a 0x71c132881a87c3) (w 0x64c03c818e8803 0x311c42d80aa80f3 0x264027440580fe 0xc1406c8622883b))) (q (q (w 0x120450988450ff2 0x34c410d814d0866 0xc164a283c70792 0x65c0678add1235) (w 0x214c73188568847 0x1ef475b8f0a884b 0x205c18a87ee8857 0x33b461c43159132)) (q (w 0xc0038b80885b 0xc5421580ab085a 0x33d412f862b022a 0x2c6c70a801b00fe) (w 0x67c36480b7084a 0x542ef8784833f 0xf3c001817f0d72 0x20ec7928e470886))))) (q (q (q (q (w 0x1ff4429885710be 0xc560218a5e82ff 0x23420a843f06c9 0x170c47b882f09ea) (w 0x10ae05583658b8e 0x2c18c8ead0691 0x98c215820b0e1e 0x16246538003000e)) (q (w 0x42431582330b86 0x97c46981150236 0x2e05b89951072 0x237418cc42d1131) (w 0x20e4364825f0016 0xb32005c0b7132a 0x2c421883f1c42 0x265441c819f02fe))) (q (q (w 0x2e33d86dd016e 0x20e20bfc3990ec1 0x1a20cfc0b7132a 0x10cc75b81c90fd2) (w 0x109422a893d1322 0x1d0a034c32d19ea 0x8ec0f9833704ce 0x3c9416b899b0c0a)) (q (w 0x214c42f8d6710ba 0x2dc19688590ffa 0xb32034c06902ce 0x111a166c32d02b6) (w 0x202c4498d3314ca 0xbc419382cd11ba 0x1aa2166c32d00d2 0xb5e1d586b5060e)))) (q (q (q (w 0x1b74005819f0599 0xc842e1400b8cf6 0x2a449788550e96 0x21cc60680030d92) (w 0x2dc1108857132a 0x296412f419f8016 0x2654487843b0d92 0x5462c881508443)) (q (w 0xb444fe80b117c5 0xf41ec857513ba 0x243c6068663152e 0x20ac2bf403d932a) (w 0xf64ca899f007a 0x1f7401e825d04bd 0x10ec439884302a2 0xf61108995121e))) (q (q (w 0x26544cf82391495 0x2dc0cf803d05e2 0x250c22c403d8016 0x13644388c57147e) (w 0x98405589590f42 0x1ff442c8003000e 0x2f840a787de8163 0x53e42b87fd10b2)) (q (w 0x155c0a7816705ad 0xac4136809d0aa2 0x359c4cd81f30c0a 0x2c36e80b11076) (w 0x217c42b87fd10b2 0x2dc01e8f2510ba 0x18dc35c89348163 0x234c47b801b0c7a)))))) (q (q (q (q (w 0x101c625825e829f 0x116425184a70952 0x54600389b902ba 0xc0a8807f11ed) (w 0x2c401e800b016e 0x280c236814e82a3 0x1ca4264415d8c6e 0x34ac52b861903fa)) (q (w 0x1ea42818c290bfa 0x129c26c85b307ca 0x57421d84410946 0x23dc469807f0036) (w 0x253c44c8893112e 0x15e44d5415d8cf6 0xf942e285c70bfa 0x10ec25184a70952))) (q (q (w 0x130c03f8e11029e 0x2124710884b17ea 0x1b7405b815d02a2 0x2c401e800b0cf6) (w 0x5463f080aa829f 0x23dc72b899100fe 0x1940aec2f102b6 0xac4481809d03da)) (q (w 0xf41a982f11336 0x24da04ec0b1029e 0x8fc12382e514ae 0x2644554801d0226) (w 0x224c44b88f711a6 0x27446e88991016 0x2c24380b7029e 0x102a005c0b1007a)))) (q (q (q (w 0x216418b403d85ea 0x225204ec8570ffa 0x181473485510d6a 0x20ec6b3830b1336) (w 0x218404e86c90163 0x2dc42c87fd10ae 0xba0a7c00b0dba 0x15241278df51006)) (q (w 0xd420cfc25f0c56 0x304469d85510966 0x20fc42281b9109a 0x1b740cf86c91092) (w 0x1c120dcc0b70016 0x354c4c5879d07fe 0x264403f87e08443 0x8410b82210322))) (q (q (w 0xe541cb81ed038e 0x181448182b111da 0x244055899b06a6 0x2c0dc832d05e2) (w 0xfb402941b9816e 0x88608a84f51562 0x1ad413386c10b29 0x210c41889911336)) (q (w 0x254110825f0d92 0x34cc47b88d3079e 0x202c449889710ee 0x2dc00581b911ba) (w 0x373 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,126456119214177),(2,1805962143481282566),(5,1139543211909791776),(7,1761313),(8,98967590600851),(9,657604719695413281),(11,131956496031856),(12,14362787926),(14,58830784421895),(21,4381532852081048213366829793575056),(22,1058469619772547207),(23,3689785712290115633184),(29,1139534413333717165),(30,1744433319161059617160496953769990),(32,481939041500487691),(33,59380809195562),(34,100065222271009),(36,4868226491764799005373677431783558),(37,4665501443627175622582528554221702),(38,8855450541172038959159),(39,4169414546461900931086),(41,247614909666651772160175128582),(46,247610677356250354299502420008),(47,14564114486),(48,7896138809287613046923),(49,963884132261617799),(50,70726071594097529026175008),(51,1139534411253096481),(52,579423645832352683959213547552),(53,70729023460508926341406892),(55,1053956125547126926),(56,132503030603822),(58,113811735674913),(59,3763586198831395717142),(60,15089792469102850474006),(61,1115140717730323880311965597442635602092703750),(62,309515235217572420619851751430),(65,14351832620417891352593),(66,463914747386011655),(69,123709487775768),(72,8855473096556791848992),(75,8855473083357954695200),(78,1008923976757887008),(79,8265073670418691309601),(83,8486434621845811880075),(85,1425454),(86,113259563843727),(88,2676402520823398901182251319063140003060400160),(89,3691397145),(90,1139540462124204220),(91,1892538),(92,7584129072),(93,15089684368967763992590),(94,8892393606853006991505),(95,68009715026031669142495374),(96,66498631664601462463430801),(97,247604632505755320172889169930),(98,9335137998015013716113),(99,16107044897),(100,262473514573395310948597170203),(102,2147663891),(103,123708950945945),(104,58830448975883),(106,8389492828),(121,62128916791313),(124,527418073891008798754985894024),(125,8264961052936457609266),(126,1080990366688133217),(127,8633923006042299809964),(129,102815948431406),(130,12214255649),(131,842268248410013742),(139,128657894252640),(143,76170591740937046170452000),(145,1058448728111824942),(147,954876934013198478),(148,1139464037944721440),(149,579423644946580185307459035168),(150,842266592565116960),(151,9335137998013403193519),(152,66497856896849516015362202),(153,1058448727105191982),(154,48384350543894),(155,65592121722282586550730899),(158,481939038346002443),(159,819738698756538390),(160,134702188298408),(161,1058448720527736864),(162,30831298185885334071001120),(164,6973711529761297465501),(167,1139533863509770272),(168,792724803412148267),(174,6494001570311737630752),(178,247613398103517349159771635746),(180,30226724573080182369550365),(181,8389492833),(183,1139513522344140947),(185,138554572505121),(186,2150175604651712850545403567947782),(187,123707273224246),(188,126458870415393),(190,102816485187731),(191,3959767069),(192,62129588461606),(193,262473513392659557448776220687),(194,9335065914028267380889),(204,30238516133913),(205,264949393471234821048244518918),(207,8855401038963022766112),(208,1824012830639841356),(210,123709554925713),(212,53331615686670),(214,1080966727188471920),(215,1139531657909829664),(216,563012083009773610),(217,72544183090835353653141536),(218,463901001343385614),(219,76473192207307014848250063),(220,76472823159814102113017888),(225,4564054724219397685990250678255632),(226,1787947744971800582),(231,91819019944070),(232,94018043199622),(233,98416089710726),(234,581901641531112301753147728010),(235,14905419600110310195234),(236,92918531571846),(237,9298240006262598221958),(238,99515601338502),(241,114906549289064),(242,1134962088189026336),(243,14563573864),(244,70730646882077102843486305),(245,15053106169082507026464),(248,255045873156951779398740230154),(249,56631425949737),(254,10846928735012546469894),(255,2069053383298060412922936460328966),(256,10847144912192706764806),(257,100616656707630),(258,1008920128266493985),(260,139103053250593),(262,100617059360865),(264,8855473106445551394849),(265,1035927981128999046),(268,247603725516224686323537100806),(270,1823976541990764550),(271,99740291179273087862595594),(272,31133529595748043731427334),(273,131956428636193),(274,30242472492543235368094728755077586998),(277,8892366574258851537069),(280,72544035606949261717733408),(281,117660227215449),(282,16174415905),(285,58830784946218),(288,58829711204378),(292,10994520702001000833034),(293,262457192598933338477446643718),(294,10994736881380184383498),(296,563012083009577002),(297,72540862289556782375501838),(303,14362820694),(304,8634008573885799587975),(305,1053944578930204810),(306,62125561430054),(309,264948790004498734957665009670),(311,1058448728716075162),(314,8633895950353567440950),(315,8301971669862990356621),(316,1085494515534741673),(317,252563344724350982228952563718),(320,1841990940500246534),(322,819752444262473760),(324,138554573168781),(325,963874235381686358),(340,279804674938837614119545470998),(341,1013409980105809974),(342,1013424271206694945),(343,123707272380444),(347,62129655111721),(350,62125561430033),(356,2271877479334687806636249575604240),(357,8855446079358685855798),(358,579423645832352683962837426208),(361,1135007165615308832),(362,1085491217066860689),(364,131953543487632),(365,2535581007550024119649624467505186),(366,2535588436701417165011750259990562),(367,14832787611),(372,2515283741154743727621145616498722),(373,20771540473460729425083407603419381794),(374,130299309383722),(375,1085481321059459118),(379,11289668611578937106450),(383,100067639189650),(384,1139534414675681425),(386,76169189644257959229218848),(388,1013412181277024342),(390,1135007165749575709),(391,1139534415280079048),(392,1053963822799904966),(394,8634112167667311665194),(396,8634085146068741971994),(398,123705259122711),(399,9335065913478040993808),(401,193141315184890684246576979974),(402,9298167919527609155616),(403,8634004070286104313888),(407,10402136078),(408,15089828484155839725578),(416,1013423727491358865),(418,85770296500284),(419,113811198804001),(424,2515298597342020327989539324428360),(426,508960090045734944),(427,1346594981489491974),(428,92484965266054101745213458),(430,1135009372893282362),(433,436892599731879950),(434,2028481147332366436896941549961222),(435,132504976212001),(436,8634004068080705339418),(437,1013428677307007133),(439,8892168399374250156056),(440,139103321661585),(441,265738769448304654),(442,9335133493863080427692),(443,481918149437308975),(444,113809185431598),(445,5963280979563838061115823297224710),(451,139104395567159),(462,563013732276854829),(463,20771256487531676735806756017280270342),(469,2515266397298923014271456770277404),(476,76472859963207713775083552),(479,1135007169977483296),(480,9335065896985366331408),(486,9335156013512968044752),(487,5301862411),(488,1008908583326973985),(489,8264825944945488822298),(490,1805998431794724936),(493,10403111055),(495,1008886590141939745),(496,30238717362183),(497,14228750536),(499,68726658097231),(501,8892393622247848026321),(505,623994323983093627943027212330),(506,12027664488512367419398),(507,554659401448975089958113263648),(508,98531217821736868208263240),(510,1085494517682487497),(511,62129185759311),(512,131944549793827),(514,72846488508409026090237967),(517,212942008510136900825406062598),(518,72846304045474638944657577),(526,4169414564054959407136),(527,2535588436399259546611338247995426),(528,9298240006267967348906),(529,1013430876330237985),(532,15503638614),(540,68727060914236),(543,671779),(546,5503574027),(549,12175328513094859710474),(551,1013430876330262681),(555,121509860958346),(558,563012083009773647),(559,1472695771055865862),(562,47832447057934),(564,2515288693821595278891962281033762),(565,96768767647759),(567,47830903504921),(568,1053921485226065969),(570,7785480247),(573,88859811129698100147765288),(575,132506587996365),(576,3959832605),(582,594280739692173385788922978384),(584,247614305093066008950760161294),(586,128106460143714),(587,1085481322938507406),(588,8892371099300633370793),(590,309516747924517576079019769890),(591,932356183070220359),(592,508960090112852000),(602,436896997912608785),(607,1824012830304206920),(609,837769589873180686),(612,1747451636638908488),(613,53882311598165),(614,1837523629186318408),(615,53331817111578),(616,8892384613949349945512),(617,824256598410469415),(621,8892384605152250298575),(622,8855274856800871374880),(623,1085491219147202705),(625,9298244509318241820880),(633,1747451637511462984),(635,5839118355),(636,71031291808897980798419078),(639,68725315444762),(646,37783101318067909449646114),(647,9298167898636351176720),(648,15235342503),(649,8634008580482332409998),(650,76171182126821594299228177),(651,16443400338),(652,15704121379),(653,123709487816849),(654,1135030265761824824),(655,1139534414675706009),(657,139103322218696),(661,119311441690777),(662,7933045819780329840787),(663,1035941173657387034),(665,463919145969901590),(674,123709286916303),(675,30831187460379394424700950),(677,123709622509772),(681,15052993577441346977817),(684,8634085146068742012954),(685,1058470171138973835),(688,927841588460568591),(690,123709622419609),(696,1085497266998477000),(697,8301998717852187885720),(698,819754099772031030),(699,1139543212648243404),(703,139103053611165),(716,138554572505116),(718,15052993577442286829597),(721,563003285104230429),(725,98968060395688),(729,132505379938511),(731,1085495068646342832),(734,117269752556264099083395151),(736,7248633891),(741,1085491219147604110),(742,810744701695393960),(750,1917155),(751,1751918947952836614),(753,842273747646120104),(758,8892393593657189851303),(759,123709823328401),(760,123705595469969),(761,810742502202245275),(763,98967590625448),(768,128106460143654),(770,4026982432),(772,1085496718316134573),(775,8389328952),(776,9334894775043940892811),(783,2535581007852144785998599619362848),(784,13282160193960348811304),(785,17780452833154253255857309269333590034),(786,1058448728514551943),(788,626470204061668936626499461265),(789,1753189),(790,1139543212715114672),(791,131957033337000),(793,277331515939638287204775952418),(802,9335110973667195592874),(811,102265051119690),(814,8892389113150259781839),(815,222653386547206),(816,13429788193594314162220),(819,8892389092256384262289),(821,139103993028781),(824,9335133493862006169661),(825,8855504637148823773366),(826,1080994218401956012),(827,130307833176253),(830,2028387050589462625693962239942662),(839,8670983143871089336523),(841,9298240006267967332527),(847,5534662808035803062311),(859,1085491219214500000),(860,4966318099),(863,16913440980),(864,2176963525618153365536),(865,8486466158036574757010),(872,9335137998013805740176),(881,111608819621914),(894,17531121683048928624328710),(895,8486466158039661658246),(896,31738103172507353634668578),(897,2535588436701749197397876434862114),(898,14315123789751604543522),(899,14942425704640249831496),(900,16616587303057544092882480982233595910),(901,15089887040847405711394),(902,15052993577442018517068),(903,1085468127255675049),(906,6174728218),(909,1382798666589732142444542366306068702817484834),(910,14499591230488700059682),(911,277331515939561726010775109666),(912,14794739135668052885538),(913,15053106169082507141192),(915,1058448728581857446),(916,3186983),(919,3350823),(920,3186987),(923,3350827),(925,3186995),(928,3350835),(930,113259898847265),(931,126449676312611),(932,3187015),(933,810744151738220686),(934,3219787),(935,1823983689890152463),(936,1751930493898776586),(937,842272097908883612),(941,9335137998014946705584),(943,596758736424455113903668060365),(945,3285329),(951,9298086813503637274674),(953,1035908187906162790),(954,1080944184179867760),(958,1139543211977146528),(959,4612194978516896579613),(960,132506251927705),(963,8892398120348642025670),(964,5906292758),(966,1053922586415644778),(967,76473192207307015183794383),(968,1135039059707428952),(969,43433863626774),(973,76171219020333936612565192),(974,1751932692922064902),(977,71031328720404924974973062),(982,1013428127618662560),(989,810742502202212376),(990,43433863675930),(993,126453501706273),(995,9335137998013872963760),(996,7583760401),(1004,76171219020333936612573384),(1005,1139534413333651629),(1013,116562259992721),(1018,309515236545868603263935578129),(1019,508960090112991264),(1021,819735405792378934),(1023,9298240005710560288847),(1024,72845455409661261185933454),(1026,7600900817820719300686),(1028,8892344070006086434985),(1030,1008886590141939808),(1031,98967590600871),(1032,563013732679909480),(1034,1139539913442271385),(1036,8892389116998886039767),(1038,132505983885488),(1040,1135006073687965820),(1041,1085466478256726191),(1042,70730462446173659377959064),(1043,788221198013300758),(1044,15053052125886106181711),(1046,103366643605651),(1047,5906292806),(1048,8855473106452397064288),(1049,12683968544),(1050,1139543212648005808),(1051,1040431573171961870),(1052,1139543212648317134),(1054,65289927034738796164562994),(1056,8892344074404871397580),(1059,1013430876934668495),(1074,71032878246906568029356166),(1077,8892344074404670046384),(1079,64987621918987124745617555),(1080,1085485721588998279),(1081,9335137998015013798062),(1092,247724370401951767),(1104,1139543212646916128),(1106,37480722140563735369343010),(1108,47834259308599),(1110,1080963973643730976),(1117,1080963970153963552),(1118,1085496717980852429),(1119,132506990485703),(1120,1080963973643624480),(1121,6980165667),(1122,12415533088),(1123,1053956125748215946),(1124,819698566112337952),(1125,11878719520),(1126,1035951067181686880),(1128,1049465170840576134),(1129,3959685142),(1130,1058459725644046478),(1132,6936818045462168944774),(1133,2535588436399407120580972234022984),(1134,123157785346075),(1135,63778587426889),(1137,63779258556504),(1138,126456320278555),(1139,9335137998015013806219),(1140,9298194899894627131471),(1143,463901001410535466),(1144,62126165450784),(1145,6899911046515263742099),(1146,1080966175620202557),(1147,3959685134),(1148,2028456387322359838346022978994186),(1150,15033565217),(1151,508955691529404448),(1152,508960089575915552),(1153,3691397158),(1154,1139543212648169641),(1155,6973711533054597242934),(1157,1058448728984494237),(1158,247617025176164644919093821456),(1159,1139543212648317130),(1160,1085491219751624864),(1161,1139513522008596634),(1162,1080966175620202514),(1163,6752269527285920596103),(1164,277331515939561726011110653986),(1165,10201727009),(1166,1139534414273028249),(1167,1139543211977072800),(1168,3691274262),(1169,2176936502920877441053),(1170,1080992560946405475),(1171,37783101205464172722520098),(1173,3689565013364829323278),(1174,62126433763345),(1175,1085463728806281351),(1176,1008923976489705526),(1177,123157516910649),(1179,193132550029904561722414415878),(1180,72846525437937515333279914),(1181,9596829725),(1183,968388282987126926),(1184,1139531657842524185),(1185,1139543212312625357),(1186,138550948626493),(1187,68722698223645),(1188,1035930179346415677),(1190,62129319755814),(1191,1053968771675086944),(1192,123155772080155),(1193,842269899086766219),(1194,932347939015483531),(1195,139104395690157),(1196,450385803542265873),(1198,138553498763357),(1199,32342566154381060164829198),(1200,1040445877024571527),(1201,143617366974359995321851920390),(1202,1053956125546889354),(1204,968388282986643591),(1206,8389361724),(1207,309515236545922659105659748386),(1209,1135037413930401964),(1212,8855279414832968810608),(1214,1080992568865276009),(1215,5906276408),(1216,8389410898),(1218,8389279794),(1220,32439351566358),(1221,131953878499355),(1222,9298244509318241714379),(1223,819734304602423328),(1224,32439284351002),(1225,463924642386993199),(1226,1884387),(1227,129207784136843),(1228,129207784038539),(1229,3691380768),(1230,30239120080915),(1231,1139543212648317098),(1232,1058448728581857422),(1233,68723436617760),(1234,41875428258099370294367663538965790738),(1238,16443449524),(1239,138553498501153),(1240,8389410903),(1242,76170222400684871104331793),(1243,96218677321870),(1245,14315236406130836258848),(1246,4381495706021261461097490666356870),(1248,1139534414742790297),(1249,68727262289997),(1250,7600896311467748835375),(1251,8855473085556038615098),(1252,138552290484302),(1253,1085491220020134095),(1254,1085463728604979335),(1256,131951059410991),(1257,1139540460647653546),(1260,1085485721589465289),(1261,1085496714558021798),(1262,1085497268005109960),(1264,846779545692635279),(1268,1085491219147604166),(1269,9335137998015013806255),(1274,623994323983120713869133963360),(1275,819734300642893839),(1278,14027415695),(1280,563012083009732682),(1281,6174621755),(1289,32437740740630),(1290,68725986902042),(1291,14563475512),(1292,114363102093451),(1293,58830785011762),(1295,927825092095434830),(1300,8389042208),(1302,68725987016736),(1304,62129319985222),(1305,14315123789751940145186),(1309,114363102478471),(1310,9335137989766931775669),(1312,47832447057946),(1313,130307229155533),(1314,76171182131347189529133243),(1315,8634004068082114805802),(1318,8634008563437687357575),(1319,59380809392170),(1320,47832514355250),(1323,2751725585),(1324,5839077435),(1325,68725986951200),(1326,123709354016928),(1327,8634112167667311427626),(1329,846779546498138282),(1330,43432856993809),(1331,8634112172071934607410),(1332,132503030833198),(1334,792729753094414482),(1335,13429788193594314203180),(1337,15033630753),(1338,47832447057949),(1339,8892384612298606108870),(1340,1053956675907190982),(1341,9298244509318241714380),(1342,9335151511563212128460),(1346,247605539200129040543652315146),(1348,68726658031645),(1349,1085491220019650705),(1350,5906292791),(1351,70730646913613844503167147),(1354,1085497266527469600),(1356,9596829722),(1357,30226208005707572233650182),(1358,56630687948822),(1362,14905419600110645796898),(1363,7785340978),(1365,8154433776309922652310),(1366,102816485294234),(1370,2147721230),(1371,1080977165501472815),(1377,2028456387322359833842423351623686),(1381,116010692018355),(1383,68723436552224),(1387,58830046773327),(1390,1013430876330262673),(1391,1085497267669303441),(1392,58830449516621),(1393,68727060914268),(1394,76473192009122789901680778),(1395,139104060408025),(1396,59380809392207),(1401,103916064104594),(1404,842273197286178962),(1405,307042983687456028022492430370),(1409,62129319837744),(1411,8855504625054531518568),(1412,58829375660091),(1413,1062978719843836079),(1414,68727060521001),(1415,797232803033186448),(1416,563003285909766176),(1417,1049465718582927530),(1419,1040428282691068039),(1420,56630755123279),(1421,102265050628110),(1424,247606446115881703097323814922),(1425,50583441170465),(1426,1085463728873414798),(1427,8670987639222433071242),(1429,9297996768450533654542),(1430,569517707961641409315949715604),(1433,1058449279075868826),(1435,10470162465),(1438,1134986279256711183),(1439,2109625644654627951987072470450248),(1442,97318390079534),(1443,15089945614031377539106),(1445,8892380109248801398926),(1446,932356186829086859),(1447,8486322025257252274310),(1448,262466865186225991416331493382),(1449,123159127375905),(1451,8670987641421523443850),(1454,109413622153383),(1455,932341891634348177),(1459,1040428282691272873),(1460,103366643761299),(1464,128657893703713),(1465,134702389682322),(1466,1085497268004839597),(1468,98416425255046),(1469,508963387439718415),(1471,842273197621723275),(1474,32439351566374),(1477,936862535235526801),(1478,29922832695026112912244742),(1480,8389460024),(1481,9298244509316563935374),(1482,8671005660219421368459),(1485,1049465171377447046),(1486,10470228001),(1487,1035947225669755014),(1488,8633724795425248198672),(1489,129207784546474),(1490,113259361722383),(1491,463918595744325646),(1492,43433863675926),(1493,48384350765111),(1495,927843788289327131),(1497,1085496717980688557),(1500,508960089509019662),(1506,56826413423925238221193362),(1507,842269349062525062),(1508,846779546095444138),(1509,83572547854352),(1510,1139513522277163178),(1511,139104060145844),(1512,9298244509318241452204),(1514,102816753819818),(1515,101716571013289),(1517,1139543212312354989),(1524,1080992018774425760),(1526,123708548259985),(1527,12483747926),(1529,8486430115491096485970),(1530,1053968768856514614),(1531,9335151511563211866284),(1533,1053969871657287846),(1534,138553297805468),(1535,1135030814645682332),(1536,123709823385689),(1537,623994626140594960057253593254),(1538,792729753027223687),(1539,788223404620783751),(1541,1139544862318485692),(1543,1139531664219070610),(1544,508960090381475872),(1545,62129655570480),(1546,62129655570479),(1551,486447590205251631),(1556,58830784872486),(1560,131957033410728),(1561,76171219020333935337275560),(1563,1135035757279961163),(1564,5839077402),(1565,113259361976353),(1566,15033663521),(1570,12415631392),(1571,1085491219280551951),(1573,53332153073696),(1574,8855364996965891448886),(1578,927841582420713487),(1585,58830852251686),(1587,1085497268072161425),(1591,76171219020333934464827560),(1594,62126433959983),(1596,579425459516324627911827079302),(1597,2028471242300489109506482273075206),(1600,1135033558256984169),(1601,936862535235256395),(1603,14462490573459618586630),(1608,138552827355222),(1610,1035945026109628550),(1611,10470252679),(1612,85772310077578),(1615,927826745054322822),(1623,124806650757288),(1626,138554572185712),(1628,914334090999971996),(1630,63779258556472),(1632,16913440985),(1633,100065759068192),(1638,9335133493863080468652),(1640,122105197400136856654594080),(1644,2028374673607142817089751238328326),(1645,138548935098401),(1647,8375664084311025746090),(1648,1139513522210095258),(1649,1053941280395296874),(1650,846779546028318867),(1652,927840490828922958),(1653,8486430115490425069607),(1654,1008919573410086987),(1656,8486322008206566809616),(1657,1008905284121591904),(1658,12483526683),(1660,117659959230487),(1663,1035926881885814886),(1665,1085495067438088337),(1666,43435675926575),(1667,129208052473995),(1668,47832514355238),(1670,1135037413930401981),(1672,62126433886240),(1674,968367938397724810),(1675,1008919572671488015),(1679,8634112172063478898702),(1680,594274089419844137426158207116),(1681,126454038577185),(1683,25840670949393),(1684,6899875013319594303622),(1688,100066027577372),(1691,90068884532268669761585190),(1693,53331616145440),(1695,1134986276773445648),(1698,102264782405689),(1699,842268247806033966),(1701,1022419930287661190),(1705,113262180548635),(1706,6510051384),(1707,1085496716705767594),(1711,76171182126842490523484202),(1712,14362001441),(1715,102266795671609),(1716,96768433111086),(1717,6457126068525012877334),(1720,9335137998015349260457),(1721,391856601981779985),(1722,8597218666330316988586),(1726,11878760480),(1727,30239724142609),(1729,1139543212648169648),(1732,131953610063929),(1734,5903665253400881897533),(1736,76171182126832587670929450),(1740,8389402683),(1741,68727262158908),(1742,1085495068646301872),(1745,9298001285247925452954),(1750,8633913992795529773222),(1753,8855364980471941685280),(1754,2515288693821595256376713460154402),(1756,932341891634348167),(1757,96768164479022),(1758,3288653839),(1759,1135020362305347662),(1760,1080977167783157775),(1761,932341341543014539),(1762,65288746528713412862705809),(1764,8855473083357954695207),(1766,43432856961041),(1768,932341341542989959),(1769,53332488675360),(1774,12215058489),(1776,391856601444909081),(1779,9335061411529963667552),(1780,463901001410535438),(1781,9335137998015282348220),(1784,13355384919),(1785,7637758287067730985106),(1786,508960090113040416),(1787,100065222270992),(1788,819734301045547040),(1789,1134986277444886544),(1790,623994323983012566448336543792),(1791,1085491219147350155),(1797,96768432914478),(1800,53331481591834),(1801,1139534415279685789),(1802,102265050628118),(1808,102266795638811),(1809,8670987631525918793884),(1811,3154403342),(1812,62126098341920),(1814,8264983604474263158880),(1815,138553498443872),(1822,43985767284783),(1823,1139534415279661209),(1824,1035927976699158551),(1825,113261912113209),(1827,53331616178208),(1828,1080962878159519856),(1829,594245071879327059109264850984),(1831,32437740740622),(1832,9298244509318241558704),(1833,1135035756072149085),(1834,1040445325121503367),(1835,58827831918639),(1836,58830382293021),(1838,7181320203),(1840,262473513392673069347169959946),(1842,481942341645951023),(1844,8855473085557246476344),(1845,1139514622124163105),(1846,1135009369000509454),(1847,927843781712404495),(1855,9298240005716868702286),(1857,465519862336850895076083253388),(1859,8671005666816961405067),(1860,138550948364315),(1861,9298212957725321977899),(1864,1058470170803527819),(1866,62129319903288),(1868,9298240005718479339570),(1870,563012078982660125),(1871,1053942375476756512),(1873,508965588677877839),(1874,7969808679346279465096),(1879,1135033560404377661),(1880,132503030800430),(1885,1135039062928457784),(1886,7600878292671192629274),(1887,1946296334),(1891,842273747645841542),(1892,1035945572240769113),(1894,76170960747889306391732262),(1895,93469629595694),(1896,1135030265761988697),(1897,14315231909132372639788),(1900,1080987070233444441),(1903,109408991109218),(1904,139104395993293),(1907,1139534415279661201),(1908,5839044630),(1909,1058448727910498350),(1911,85772107980828),(1914,1008906382290452540),(1922,113260167282721),(1923,1085497266461343889),(1924,1085481865244311577),(1925,481918149437284378),(1926,1013430876934242385),(1928,128104447197230),(1929,1058449279075876910),(1932,85771570855950),(1934,5301985309),(1935,62129655382063),(1936,58830449418317),(1938,1053968769124950074),(1943,14905446625006609326090),(1946,8892344039765488893968),(1955,6577381426)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500204 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29620bac11502e9 0x312c2548a3b0876 0x93e00186c904be 0x1a9435188df167d) (w 0x280c2c3837d0b16 0x112a02bc05700aa 0x26c35c87110e9a 0xe5c6da409b926e)) (q (w 0x22ec4788c15072a 0x6c0ba80570136 0x23dc4698e1101e6 0x1fe4710884d0c2e) (w 0x15e05b8849108a 0x264403f829302a1 0xac40f6815b0322 0x15c178899b1206))) (q (q (w 0x15e24380b7049e 0x296408a846116a1 0x60a04dc01b0e2a 0x38a435a82c1058a) (w 0x210c418899b1322 0x234c04d825f0d92 0x202c449889b11ee 0x6e4243805711ba)) (q (w 0x18c400586dd016e 0xe540ff4057829e 0x240c16082c50232 0xbc44cd82a90c0a) (w 0x21f444f88131092 0x34ec2a883508137 0xffc2598df51822 0x224c40583f6829f)))) (q (q (q (w 0x2c364819e82a3 0x1b74034883a82eb 0xb34426406980ae 0x67e02b800b0dba) (w 0x133403d875100f1 0x17f457083f10992 0x71c16082c50082 0x23fc2a886170bb6)) (q (w 0x37d4608809b0302 0x6e40cf83ff0966 0x2441938d3b00d2 0x2dc005805702ea) (w 0x4541b2809c80d3 0x97c31582330f12 0x5413086c90156 0x2dc005805701fa))) (q (q (w 0x2c4430407980d2 0x213203dc8590ffa 0x24da04dcd890366 0x129c028843b0d72) (w 0x1fc243828d12ca 0x4ac1b0803c80a3 0x2ac4788e57011a 0x28c400e83e500a2)) (q (w 0x1fe45fa84c311a6 0x26c079884b1092 0x1a403c86dd00f6 0xf600580b700ae) (w 0x26440c88247126d 0x464089806502b6 0x240c19b84a1038e 0xf417883531c52))))) (q (q (q (q (w 0x1e403d809b01e6 0x15c36e8069090e 0x132201ec0b70016 0x2b8435c85df09e2) (w 0x33b40208b0907d2 0x202c44c88770ab2 0xbd40f840419126 0x395c0468651072a)) (q (w 0x2aa034cc151a22 0x7b402080690a26 0x6041f2802500fe 0x225c44d8a3111ee) (w 0x237444c88571126 0x2c02b803d129e 0x176c41e400b816e 0x10648c86e6807b))) (q (q (w 0x1b244e689b50f69 0x18ca02bc003041a 0x28a437486e706be 0x1ac41cd89a3159e) (w 0x1a642b880b113a 0x28b42a8855711b5 0x1e6358858f14b6 0x1ee318885910c6)) (q (w 0xe5c02a86c10185 0x213c3028991072a 0x79412f86c905a6 0x22ac40f8e6d11a6) (w 0x1ec6cc809b9d12 0x19ec318800b00d2 0x155c16e86d680d3 0x185c35888e30aa2)))) (q (q (q (w 0x1ff4430886310ba 0x366404d807b90b2 0x2c03480b700f6 0x2763818bee8137) (w 0x210c162850906b6 0x11d4567896d078e 0x238c30b839b1022 0x225c44d889d0d62)) (q (w 0x1a404d88571016 0x131a034c00b016e 0x3542e286530fea 0x1d8c38381eb1376) (w 0x1cf439f87410e76 0x1c0479085c48137 0x1b5c1d3896f0aa2 0xd4c30281f306ba))) (q (q (w 0x38404d82f7065a 0x19ec51488df0d52 0x3c9403d86b10d4e 0x1ff442f886310ba) (w 0x15c441407b90b2 0xacc330405783d2 0x2643ce83730f0a 0x136451d409b8f7a)) (q (w 0x118c21d809b1106 0x256460f863d0f6a 0x5402b80ab1d16 0x207c455867b0006) (w 0x15e45988b70bb6 0x2e1415881ed02b9 0x15c42782d306a6 0x2c034807b116e)))))) (q (q (q (q (q (w 0xd7c0204057816e 0x2c441e3859f06b6 0x10640b839b159e 0x26e1068b751b59) (w 0x55c0a981cb0431 0x26c0558f0b06ee 0x192c2f482710082 0xac41ad835f0dce)) (q (w 0xc00a8acf078e 0x59204dc39b0cf6 0x212442287f911be 0xd6c1af839d17ea) (w 0x1042cf859b06a6 0x1ac41cd8b11078e 0x19ec02b86b10136 0x2dc005806900f6))) (q (q (w 0x15e3648ed08083 0x28c01f81250071 0x37d41b088830faa 0x320400180570db6) (w 0x13b429f853c8073 0x1ab4250851d0212 0x213c1788353066e 0x1ed40f683e50072)) (q (w 0x320407981811462 0x22cc45b88b90bb6 0x22d440b861e8073 0x392c2ed88de80af) (w 0x9c402b84391162 0x2c44373859f0b36 0x268c10d86b11452 0x10401c839b159e)))) (q (q (q (w 0x1a400580b700f6 0x2b8428381648073 0x28a446f839d0436 0x2b3c35383c712da) (w 0x225c44e86b10736 0x226442b880b1126 0x2c0348039129e 0x9c431c400b816e)) (q (w 0x85c6314039847e 0x1fb43c087ce8083 0x22fc252845680af 0x37ac37b82a109c2) (w 0x1a612d86630eb6 0xf2415883eb1b05 0x243c03483930cc6 0x2dc4ca8873133e))) (q (q (w 0x2040c840698016 0x434085867d043a 0x75c38282c90106 0x1ed429f81a480f7) (w 0x186c16186db0107 0x256416a87b48137 0xf2c158809b00f6 0xe5c3c087d506c2)) (q (w 0x218c33d8945072a 0x398204dc81f1156 0x2cac0bf829100aa 0xd7c3ea87810fe6) (w 0xf1c1e4835b06c2 0x28e45588630136 0x22ca058c31d1311 0x2dc31880690146))))) (q (q (q (q (w 0x22458d40698016 0xfec12f40a38f02 0x148c1888cf50e2a 0x250c2b289cb0b12) (w 0x28c429812b89aa 0x54e3c083710f42 0x186c527805d0c6d 0x7b42f68c630c96)) (q (w 0xa3442f88591b5a 0x2ebc6ff826280bb 0x6641648dcd1ad6 0x17441d81f3063a) (w 0x216433d87df0742 0x9b415887c10ffa 0x5761468d450796 0x176035830300b9))) (q (q (w 0xc741d58307066d 0x59c02e883b03e6 0x1ff442c8bdb02ba 0x9b41588f2510ba) (w 0x5760a98d450796 0x293a0b2ce6f1635 0x18543258c63051e 0x5d61588d9d1e0e)) (q (w 0x5d44e2830902c9 0x57405589590f42 0x21640a98d450796 0x54e42e885f0ffa) (w 0xafc0558bdb00b9 0xac41b887a112b2 0xf1c1e48d671a8a 0x1ff442e8f2502a6)))) (q (q (q (w 0x2dc034800b10b2 0x1b4c010853280bb 0xfb461485fd03fa 0x2e7c53b41538bb6) (w 0x1f1426a82611396 0x16c412f872b02a6 0x1edc04587bf0e3a 0x15c3e887cb0f72)) (q (w 0x4ac3f14153851a 0x28e1b887970146 0x2dc0a9812b8f02 0x1e540de891e82a7) (w 0xf020aec7b70f8a 0x311c043815d1382 0x54c05583730132 0xd4c1b0835f077a))) (q (q (w 0xe5c1ca83990016 0x1ec30d804082a7 0x1fb43eb87e90f6e 0xf6451e40418fde) (w 0x17b433685b110d6 0x5dc0358dad02bb 0xac433d80b10082 0x4ac5ed828d0796)) (q (w 0x176c121871a8083 0x1fb43eb87e90257 0x1eac09541658fde 0x2a2c3d887af0f32) (w 0xae415a81650b62 0x54c1e580410156 0xe4c1cc8395072e 0x2dc034867b0016))))))) (q (q (q (q (q (q (w 0xbd4311404180ba 0x1f2c3dc814d0902 0xd841ad8eef0fa2 0x393a095c3c706be) (w 0xac4051817f08d6 0x594491817e8147 0x4ac05180ab0566 0xd7c1ad83c90cf6)) (q (w 0xedc0ae40a3878e 0x2dc5ed806b1b5a 0x1ae00581770562 0x1ac05582b91e69) (w 0xd8405185b11516 0x1041e383c90c0a 0x1a400580b700ba 0x120417a89a48083))) (q (q (w 0x1f543c087f3029a 0xf1c1ad836106be 0x10443188b30136 0x10600580b700d2) (w 0x304c345827308d1 0x185c1ad835f077a 0x195c414832280bb 0x1f04342810d0216)) (q (w 0x192c70a8b1b0b12 0x1bcc37a83711dce 0x1acc29f87a10e16 0xb0416286af0d6a) (w 0xf2c7348e950f92 0x2c1c9805d09ba 0x218430b87fd10b2 0x18c405b885d0082)))) (q (q (q (w 0x3514163831e80d3 0x3362035c3c70792 0x304c3d0865112b2 0xd6c1af83bd06e2) (w 0x1ff442c8d4506a6 0xee40fe409b80d6 0x1ad43d0871d0e56 0x39a43e482c1058a)) (q (w 0x9404d84dd0796 0x217c7928181138e 0x2174430806b00d2 0x10400588590ffa) (w 0x1743e74069816e 0xd843e987cb0f72 0x26e40a8e3e80d7 0x1fa402e40a38fda))) (q (q (w 0x28c04d88f50fae 0xc22035c63100d6 0x1f242d887af1282 0x28e45887ed0f9e) (w 0x1f7474a854f17dd 0x1ea085c8f50f6e 0x229c3e9861b13a2 0x32f436b8ee71036)) (q (w 0x1bd40d786af0a7e 0x2c4051810b0b62 0xe5c1ca83990726 0x1f241e040a38796) (w 0x30040d7410b91ea 0x28c08585b10376 0x393a035c39900d6 0x78a051c17f0306))))) (q (q (q (q (w 0x2b9c2e9810d8c96 0x3bbc2d88ee7037a 0xaec16087950146 0x1f2c3e78617058e) (w 0xd7c1b0835b0fa6 0x1fc416383c08147 0x6c17a824a8257 0x724148826700aa)) (q (w 0x5fc5098e4f0902 0x54c04d812a82a7 0x1ac1e383c90146 0x2c05b80410c62) (w 0x1abc471406b80d2 0x192c32786fb0342 0x304c12f81d70b62 0x1f2c3dc87cf1dde))) (q (q (w 0x26e3e887d30116 0x1e5c395895903f9 0xdc438e8a31004a 0x1f5c3f485db0302) (w 0xd4c47a89490fde 0xd841af83bd0136 0x56c29740a38726 0x1c520aec371019e)) (q (w 0x5964c580cf091a 0x159c12f815d1606 0x27042e884a90a7e 0x26c05185b10376) (w 0xe4c1b0835f077a 0x26e1cb83950732 0x17f4051c025190d 0xb140c085db0e3a)))) (q (q (q (w 0x1f5c3f4861711e2 0x5d647a89490fde 0x1ea0c1c1bd0c51 0x60c4e887b30586) (w 0x1ee40d88a70fa6 0x1bea0ccc1830f5d 0x14fc35785cf021a 0x66430b8e95197a)) (q (w 0x5d42d8807b0f92 0xe541cc83930162 0x1ee04d83cb072e 0x159c74a816504bd) (w 0x1744254815d0a7e 0x42c2d881bb1382 0x1ee1cc809b00f6 0xaec38e80a31461))) (q (q (w 0x1f3c2ed81810072 0x1f443e987cb0f72 0x7b40c0889e8073 0x2ac15389150c46) (w 0x72411c807f05ea 0x393c24081531e16 0xd6c095814d02fe 0xf2415883c706be)) (q (w 0x185c5838ae68137 0x159c2b5825f02ca 0x1744254815d0a7e 0x16c40dd891d1382) (w 0xd841af80390136 0xf1c1e4860506b6 0x2c034806b00f6 0x20a01cc0b70082)))))) (q (q (q (q (q (w 0x251402e8ebb0f92 0x22e440f88ab1166 0x17c42cc40698c62 0xb1c0a987d50f6a) (w 0x1a41e383c906c2 0x218c05b800b0c62 0x1a602080391172 0x7f43de85150989)) (q (w 0x1cac3ce864f082a 0x1c14609868b0eca 0xd7c1de870b0e3a 0x22e440f88ab06a6) (w 0xe5c1ca8025116e 0x193c342406b90c6 0x105c266407b9e42 0x3aec65e8b470a16))) (q (q (w 0x218c1ca806b0796 0x28c40c0881f1156 0x22e445988b70bb6 0xd7c1608cd880d7) (w 0xf243028d1106b6 0x9403d806b078e 0x22dc2ed81811462 0x207c45c8c8100d2)) (q (w 0x2dc01c88b31156 0x96020800b0b76 0x22406a8461091d 0x1e8425488530c96) (w 0x69434d8d9d0d2e 0x14fc2aa86150e02 0x1b5c4a283a70562 0x1f041e383cb0c1e)))) (q (q (q (w 0x1ac400586dd1a8a 0x21743fe80251452 0x169448c4039816e 0xf244b686e706be) (w 0x1e044a287df078e 0x19ec36e87fd0072 0x2c3188a290d62 0x18544614039804a)) (q (w 0x11b402b86970e3e 0x54c1b0864b04e2 0x25b437382b10436 0xe41cd8acf1346) (w 0x9405b86b11452 0xe6318800b0cf6 0x1cf437386550e41 0xd7c3c082f7128a))) (q (q (w 0x216436e8d4506a6 0x2b8406a40418ffa 0xe9c28287010ca6 0x1041e3860f0dae) (w 0x1a9c51486a901c2 0x1ff442e885f1e4a 0x132c26640418d62 0x176c385825f11be)) (q (w 0x1f443dc87cf0116 0x1ae40b871e80d3 0x1a742e7861503cd 0x2e9c042840a80f7) (w 0x1f5c3f1879702ae 0x393c0c880d700ae 0x2dc18284050326 0x1e0427384d50952))))) (q (q (q (q (w 0x9c4034806b00f6 0x1b9c32585e908da 0xd4c1ad83610b12 0xf1c4b682b10436) (w 0x1ac433d86dd159e 0x2c01c80410736 0x2fba01cc025016e 0x196c0eb80418342)) (q (w 0x28a46b3835f0cb2 0x238c30b86d71022 0x21643fe885d10c2 0x10436a40698d62) (w 0x22c4409867f03ae 0x1c7a020c2710bd2 0x142404e406b9036 0x1ac30b88e31186))) (q (q (w 0x54c2cc81770082 0xd6c1a9821b0dba 0x9c44b6846d078e 0x2b3c358839b0dce) (w 0x237c2838e4a8083 0x193445885db0d4e 0x1b9c23682710082 0xf1c4b6821b06b6)) (q (w 0x1a41cd86b1159e 0x9405b80390016 0x9621d84a68017 0x225a01cc5b30949) (w 0x24fc1f1404180ae 0xdc43d740578fd6 0x3772034c8970f9e 0x148c423406b86e2)))) (q (q (q (w 0x20e05080aa80f7 0x13545c9879b0b95 0x177c55289ba810b 0x22e514808d0e9e) (w 0x13dc54e811b00a5 0x2c9a029cb1907da 0x3c5ca86ff014a 0x65204dc20511fa)) (q (w 0x1dac2ef801d0236 0x26c426582f50b4e 0x22644a78a1b1cba 0x11840298b530136) (w 0xf4438a8c390876 0x2dc0bc8995033a 0x6ac449880b10ae 0x2c0078d6109ea))) (q (q (w 0x7600581ab11ba 0x61c6a98a9d11c9 0x348a04dc00f1ac2 0x6743e187ed0be2) (w 0x27605b800b003a 0x2862a6854305b9 0x272051c8e3197a 0x18ac6b0874700a6)) (q (w 0x27605b800b001e 0x185c4088b0d05d5 0x272444189850b26 0xdc427a87151102) (w 0x214c43e880306ce 0x26c04e87451876 0x2c007801d1ac2 0x17ec4d8409b816e)))))))) (q (q (q (q (q (q (q (w 0xaec74482ad0536 0x2184055837109ae 0xdbc0e187a10f82 0x69c0078d61032e) (w 0x56c67a81890346 0x2c05b801d11ca 0x108c5ce409d8136 0x1c542c48197089e)) (q (w 0x26c04e800f1ac2 0x8d2005c01d0016 0xf543b6401d89be 0x389c495409b8b4e) (w 0xd3c16283ca813b 0x2de04a83e08163 0x2b8a085c53f06d5 0x43645988b10b1e))) (q (q (w 0x7ec0c9801f1299 0x155c3fb401f8232 0x136405288008257 0x44c22f83f4814b) (w 0x66a0a6c11d0232 0xcec04982f305ce 0x87479741538326 0x6d46f4805904ce)) (q (w 0x55e0898119031a 0x23c0c8805b1771 0x28b46fa88b8811f 0x56e6e98dbf0a92) (w 0xfe20aec76f10f9 0x213a0b2c5bd0e92 0x964055417594b6 0x66610580aa82ff)))) (q (q (q (w 0x2aa054c0a90155 0x95c055419f841e 0x6ce15280aa835f 0x2aa0dcc2a30155) (w 0x81c05541bb8542 0x78e16780aa8387 0x2aa0f2c29f0155 0x26dc05541e792aa)) (q (w 0x7ee58980aa83d3 0x2aa0fecb4b0155 0x1c9c05541ff969e 0x82e5af80aa840f) (w 0x2b92107cb7f0155 0x2d9c0554217851a 0x8ce5e480aa8433 0x2aa11fcc030155))) (q (q (w 0x29b40554243980e 0x92e5eb80aa848f 0x2aa127cb570155 0x2c9405542578b9a) (w 0x96e67280aa84b3 0x2aa12ec28d1a41 0x370c055425f99be 0x98e6e880aa84c3)) (q (w 0x2aa138cb4d0155 0x236405542738e1e 0xa8627c80aa853f 0x2aa151cd290155) (w 0xa3458742a5962e 0xaa66ba80aa854f 0x2aa15cc28d151d 0x388c05542c58e96))))) (q (q (q (q (w 0xb3659980aa8593 0x2aa137c26f0155 0xa3407f41498292 0x6b60d680aa81ff) (w 0x2aa167cb0b0155 0x103405542d193d6 0xb562ad80aa85a7 0x2aa097c12f0155)) (q (w 0x9e405542d7925e 0xb7672a80aa84f3 0x2aa030c0610155 0x254c05542e59342) (w 0xbc66f980aa85d7 0x2aa17ac8230155 0x12640554305980a 0xc2e30480aa8613))) (q (q (w 0x2aa18bc28d0da1 0x1a4c05540a7814e 0xc866dc80aa863f 0x2aa191c6250155) (w 0x24e405543278fb6 0xd464ed80aa8677 0x2aa106c20d0155 0x8ac055435d978e)) (q (w 0x7560ea80aa8457 0x2aa1b2c8270155 0xd1c055436f90ca 0xdce4e680aa868f) (w 0x122016c02d0155 0x2940554049851a 0x14602880aa814b 0x3582055cb8b0155)))) (q (q (q (w 0xac46dd428d801e 0x384c10485d086ef 0x7b4767437d832e 0x297423f85b8872b) (w 0x1aa21cbc4d50ba6 0xd5a1ccc5eb0bca 0x724134824d01b2 0xcd419c80550036)) (q (w 0x7dc6f488ef170a 0x16021abc2bb18ea 0xe76324839b8876 0x1df2052c0710149) (w 0x1a1a1dbcee10aee 0xde470543b98576 0x21fc0a788ae8783 0x22c20a7c899116a))) (q (q (w 0x8ec40143d1924a 0x72420043e18392 0x22d415d8e9e87d3 0xfd62d88a8a87d7) (w 0x1ada040c0810279 0x259209ec4e700e2 0x17447843f798f2 0x134c13243f99176)) (q (w 0x26b41e6440191e2 0x246c1808b9c879b 0x128a202c1970a3e 0x128a206c4a900fe) (w 0x287c3c44415931a 0xfb47648788884b 0x1eba212cee9084a 0x8341b9442b8a36)))))) (q (q (q (q (q (w 0x3ac072817a841b 0x5ee106800281d7 0x1ec2106c0031019 0x22921b9c87f096a) (w 0x12fc552442d86b6 0x10ce5ff85728863 0x2fda1b6c36d0015 0xe8457d443596e6)) (q (w 0x18141d2863d08c6 0x22d41e881f3149e 0x213440d88b10fe2 0x122c05d859c8743) (w 0x19c430243a59822 0xe5221bc8431062 0x212c3cf818106f2 0x36241a980f31092))) (q (q (w 0x30f45e6812d086e 0x1fe45a344378016 0xd4c1ad89010b3a 0xd4c5c8443d8256) (w 0x111e42588b712fa 0x17a4427881f0749 0x6c46c8863d1462 0xe9609585db149e)) (q (w 0xe94459877f10f9 0x18f424480ba874b 0x22e41e881eb0b46 0x213440d88a71102) (w 0xfcc44b40bb874a 0xefe21c83be874b 0x2a1d2c3a51131 0xbec00542f985f2)))) (q (q (q (w 0xebe1d7800a85f7 0x2a1d6c3ad0015 0x5fc005425584aa 0xe161c2800a82ff) (w 0x2a1c0c3810015 0x57c005416182c2 0xe261c4800a82bf 0x2a1c6c38d0015)) (q (w 0xe2c005438f871e 0xed61da800a8717 0x9321c8c3910015 0xdb417b424d86da) (w 0x9261b6824885ef 0x2a081c1030015 0xbf400541af835e 0xdfe1bf800a85fb))) (q (q (w 0x2a1d9c3b30015 0xe0c00543b18762 0x79e0f3800a8707 0x2a1f9c9070015) (w 0x2da40054207840e 0x112e522800a8893 0x2a107c20f0015 0xdb437e4217842e)) (q (w 0x8ce119800a889b 0x2a11fc23f0015 0x93c005444f978a 0x1146335800a849f) (w 0x2a22aceeb0015 0x2f540054107820e 0x117e2f1800a88b7 0x2a12234ccb90015))))) (q (q (q (q (w 0xdb4590446b86da 0x11e61b68d3688eb 0x2a23ecce10015 0x97c005425b84b6) (w 0xeae1b683aa84bf 0x2a23fcde70015 0x199c00544819a8e 0x1216716800a8907)) (q (w 0x2a244c6110015 0xa84005429f853e 0x122e402800a8543 0x2a246cd4b0015) (w 0x4b400542a38546 0x12666d1800a825b 0x2a255ce910015 0x298c00544af8ea6))) (q (q (w 0xb26164800a896b 0x2a166c2cd0015 0x274c005426f84de 0x5260a4800a897b) (w 0x2a07fc0ff0015 0x25e400541ad835a 0xb3e167800a897f 0x2a168c2d10015)) (q (w 0x4bc00544c19e26 0x48e091800a825f 0x2a261c82d0015 0x19cc00541438286) (w 0xb96172800a898b 0x2a263caf90015 0x23cc00544cb9766 0x135e5e6800a89a7)))) (q (q (q (w 0x2a175c2eb0015 0x2784005403b8076 0x1386735800a89bb 0x258a053c0a70015) (w 0xc7c00544e986da 0x18e031800a863f 0x2a191c3230015 0x2ab40054327864e)) (q (w 0xd761ae800a89d7 0x2a098c1310015 0x754005422b8456 0x13b6763800a83ab) (w 0x2a0c2c1850015 0xdbc005417d82fa 0x4ce099800a86df 0x2a277c7a30015))) (q (q (w 0x242c00544f991ce 0x5be0b7800a8a07 0x2a135c36d04d5 0xdb41ac400b9226) (w 0x55e1b6815686b3 0x1e7a162c1e90589 0xf221b6c84d125a 0x1ab2282c26704d2)) (q (w 0x44c06c80db17ea 0x1416282844c8a0f 0x41e27581070589 0x18a182c1e30609) (w 0x33341a4450b8d92 0x145649983c68a27 0x147e00c854917e5 0x149e5fa8981109d))))))) (q (q (q (q (q (q (w 0x1f4a294ca990589 0x37740598ef50942 0x14f4296853f00be 0x2b2c07488fd0d96) (w 0xde41c982e30936 0x9bc32484eb098e 0x5fc5d18133059a 0x11dc06540b3932a)) (q (w 0x3e409380570fd6 0x37741bc8d15008e 0x12bc1e3898f0696 0x2c23e83930742) (w 0x8e410786dd0716 0xbec1ba40478206 0x11c065c37f00af 0x1b2c1ae80b30206))) (q (q (w 0x2a4526832081f3 0x23f41bc83f6824f 0x83c09380f9001e 0x15c1ae40f98166) (w 0x14fc59643218206 0xbfc00c831b105e 0xe2c1908009080e 0xf2c1e4834b0726)) (q (w 0xf9446382b11986 0x2cc07c81bb12ca 0x15fc0984477841e 0x11dc0cb8c3d076a) (w 0x83c07c81bb118e 0xed421b40f98166 0x2ce05980f9071a 0xffc259843d1821)))) (q (q (q (w 0xf1c1d08d311c86 0x1b741c983b50a2a 0x3e4190838a81f3 0x83c4ca824f0472) (w 0x2421a41318166 0x3e41c581030262 0x83c4ca824f0472 0x8ec0bc41318166)) (q (w 0x8e40988b7116a6 0x83c4ca80b3049e 0xd6c047846a8263 0xf1c1338d891c86) (w 0xe6407c85150792 0xed41718215187a 0x131c26b80110726 0x4c4275838d0722))) (q (q (w 0x265410780b3049e 0x3e61df88ac8167 0x4c60c089031091 0x99e6fd8ae30f69) (w 0x101c2d582fb06b9 0xde4105896503c6 0x3cc09881ed04ce 0xe4c1c582e31d32)) (q (w 0x40c22386cb01f2 0xc7c11c83a5035e 0x1272190c9950166 0xb9c36b85511e42) (w 0x1e441e888b914b6 0x213465a8d891d32 0x111c07c881b1162 0x21240d8884e877f))))) (q (q (q (q (w 0x25941bc88fc886f 0xa342a4882f07ca 0x8e41d281af0642 0xc864ca80b3063e) (w 0x10f6326823b1165 0x10e74c815d0086 0x194442780b10755 0x10c18381cb0c9a)) (q (w 0x17a405d80f9077e 0x6ac021c447062a 0xc7c11c83a50642 0x4c205dc9950166) (w 0x99c1718379072a 0xefc1c980f3071e 0x265418f844701f2 0x38bc418415d8356))) (q (q (w 0xe320aec15d04cf 0x111c07c83218726 0x6ac4ca831f072b 0x2ec0ae844713ea) (w 0x2ce4ca80b3063e 0x21143ee83f302d1 0xe4c1da86050ff2 0x2c41898b8c8177)) (q (w 0x145400f83cf0d72 0xc920aec8971086 0x21e20b4c54906aa 0x31340ba43a587fe) (w 0x8e40bf8d5e82eb 0x32f410587ae87ff 0x2fdc0f086af16ba 0x3264076853d06ea)))) (q (q (q (w 0x14fc09382a306ba 0xd4c4cd84a10562 0x3cc1c18103014e 0xf94028447782fe) (w 0x6440c78a310036 0x1463fc884917ea 0x1441aa84770031 0x1460bf814701e6)) (q (w 0x266c25f82b1024d 0x29c028884d0742 0x2cc36e817f0472 0x176c76f896480a3) (w 0x29c0c8810d00fe 0x144079c447077e 0x1460bf80b3028e 0x144086c00f0d95))) (q (q (w 0x2ac2c480c080a3 0xb6418d80370b0a 0x112425a82f103ba 0x2ec26082c90712) (w 0xc7c324843b014e 0x293201bc147132a 0x8cc17881dd0372 0x2ec1c48449096a)) (q (w 0x51c01b80f3014e 0xa3201bc0510166 0xa342a48105151a 0x8ec41f4037806e) (w 0x162437c40519092 0x1a0436b85c50d5e 0x2202055c64b0cfe 0x2aa060c8b10476)))))) (q (q (q (q (q (w 0x144060899b06a6 0x10c36e814f062a 0x2cc11c817f0706 0x265c12740ab806e) (w 0x112421a838881e7 0x2ac26b80bb0373 0x2cc01b899501e6 0x15428385048157)) (q (w 0x10c0c781910232 0x265407980ab02ea 0x10e01b80b3028e 0x3c14684f50a3d) (w 0xe2201bc0370086 0x101c23f8aab181e 0xdbc091852b0012 0xf2a021c17f0c8a))) (q (q (w 0x259449983e516f6 0x64400c807f0086 0xf4c0c78109023a 0x29c44b8843028e) (w 0xdc44d80b304ce 0xc8c22d813a8087 0x14fc752405582fe 0x1544b28e95006a)) (q (w 0xfc1828cf30202 0x24cc24283790902 0x65c5398c3d11fa 0x226c05980a70086) (w 0x3ca01ac037112e 0x5741354043932a 0xf2c1e788310582 0x33b400f89330d72)))) (q (q (q (w 0x225c44d88431132 0x225a00fc04310ee 0x21dc405889300a6 0xdc01a801f051a) (w 0x4741b6401f8166 0xd603f83790326 0x30e400c40378726 0x3cc107824e80ab)) (q (w 0x3264191848c8157 0x2ee35c826a8167 0x2a080ce7f14bd 0x27f4482415d85c6) (w 0x4bc25e8caf058a 0x4be0bf899f0cc6 0x5ac42783530285 0x4bc4ca86430c96))) (q (q (w 0x83e00f817f0456 0x50e10789330285 0x7c0a182ef11f9 0x2654055414382fe) (w 0x18b20a1c1430157 0x11ea107c23905da 0x1334397870b05ce 0x227c3d784410586)) (q (w 0x192c52785c10c76 0x155c03285510c5a 0x4a4158839304da 0x99e1a9899b1aaa) (w 0x36f4161c65f0321 0xcdc481872d0232 0x99a176c35308f6 0x4b2133c239014a))))) (q (q (q (q (w 0x99e133831b86a6 0x12a405a83f30b89 0x192c21d89d90ae2 0xf2205ac6390c7a) (w 0xd6c2358475057e 0x295c05a8239025a 0x212c5fa879f0102 0x1b2c0528267108a)) (q (w 0x4b2040c01f0286 0x266c1c982b1041e 0x225c49988990a2a 0x7c0a180811086) (w 0x2ad440f83aa8103 0x1fc2f586b10626 0x185478882150dae 0x9b405acbd118de))) (q (q (w 0xd4c4cd86050562 0xaa45e8420f8456 0x83c00f42678456 0x1c2a15fc1430102) (w 0x15442668a2914ae 0x296c25d86550aae 0x213c3cf816b145a 0xafc3fc88451096)) (q (w 0x50c040801f014a 0xafe171838a82d7 0x266c1d382b10169 0x210c11585151266) (w 0x50c040816b113a 0x7c05288fd003e 0xc5403281288103 0xe4c11c862d0c96)))) (q (q (q (w 0x1961a98d55025a 0x8e43ee83b50465 0x212c41f80511cb2 0x50c040801f00ca) (w 0x37dc04481a880cb 0xac403883cb1c86 0x196040801f00ca 0x366c13487370491)) (q (w 0x1ac402883cf03d6 0x2114425883f109e 0x204032801f041e 0x113411d401f8286) (w 0x266c05b83cf04da 0x226428a8ced0d72 0x7c421889710ee 0x2ea00fc1430102))) (q (q (w 0x22cc45b8c370bb6 0x47454e4065879e 0xa34082817916a6 0xa00fc081003e) (w 0x1c00140818a16 0x48a05ac081049e 0xc7c23f8ab500fe 0x13d444240b7932a)) (q (w 0xb444ae86c9073a 0xe2461e87e7016e 0xb5415084ed090a 0x26540bf801f0a16) (w 0x3cc4cc8132816f 0x265405a80b7049e 0x2ad43f340b5803e 0x8341fb816f00fe))))))))) (q (q (q (q (q (q (q (q (w 0x1841c840b78a16 0x286c17180b7035e 0x226444b86c9110a 0x165c32980d4816f) (w 0x13ec17b873d07aa 0x1a9c35488df09e2 0x2dc44e86b11452 0x22644498897065a)) (q (w 0x57444e40b7929e 0x30f44d88a1b090a 0x22644a780b7051a 0x2d42858081112e) (w 0x15240174081803e 0x141205bc875005f 0x110c11d808f0d72 0xe941f086c9016e))) (q (q (w 0x23e07e8015035a 0x3044259854902c9 0x23c43e82310886 0x23e0d683a50256) (w 0x304205dc6dd029e 0x2ec047887f1ca6 0x3a8c5a9408f835a 0x23c1468b7102f2)) (q (w 0xdcc446408f835a 0x2de40180b68177 0x133427984f115ad 0x34ec35c82810bbe) (w 0x110c28c8e47079e 0x1b2431580bb016e 0x2de001817b002a 0x2ee0b0815f03b9)))) (q (q (q (w 0x23c0bd88fd016d 0x7e04080b5003e 0x9ac04a83f10925 0x14c14686b9079e) (w 0x22644a78ced10ee 0x7c44b88931016 0x129200fc0b50102 0xcc2040c415092a)) (q (w 0x1c543868e5d031a 0x441d9825a811f 0x173c34786ca816b 0xaa46ce40b78dde) (w 0x27f405b831f05ea 0xb3432482cf09d6 0x5fc055813304de 0xdfc07840d5932a))) (q (q (w 0x131453e86f70a4a 0x14ec29b884707ba 0x231c03785230a72 0x6ec02340f1835e) (w 0x7c06a86cb01e2 0x3c61bf8374808f 0x40c06a80cb008d 0xfec2914047803e)) (q (w 0x1354770884114f2 0x2a4203806e8247 0x1b2c091804706ba 0xf1a023c01f01aa) (w 0xe4c035c98f00d6 0x32c096c38b0257 0x103c29640cb802e 0xf1c1ec84fd1bba))))) (q (q (q (q (w 0xe4c2fb8eb11012 0x1b2c770838b08fa 0x354081835d0196 0x32544044143803e) (w 0x17dc17a815d8a7a 0x50c17d80ef16f2 0x32c77086cb0a96 0x40c00f80d506ba)) (q (w 0x4b41d040cb835e 0x10d2096c6dd0016 0x34c2096c12d15e6 0xf1c6fb807f1d7e) (w 0xe4c2fb830505ae 0x40c1c5847d0016 0x5961a983648287 0x14f442581090066))) (q (q (w 0x192c2018501062a 0x303c37985230b52 0x152c0a18af316e6 0x240968ee10d96) (w 0x7c06a80470196 0x2122019c1030472 0x3e42234047929a 0x32e06a838b0726)) (q (w 0x13d403f84650a4d 0x10aa096c01907ee 0x6041a98eaf0f92 0xddc4cd4047808e) (w 0x1bc1f2804703da 0x111c21b80f9003e 0x185c01e40478472 0x71c75d82ed0a7e)))) (q (q (q (w 0x10dc098899b06a6 0x2de42fb8215088e 0x4b406582e305f6 0x40c11c835d002e) (w 0x7c06a8033035e 0x266c155884e807b 0x1bc15884070032 0x35401e80a9024e)) (q (w 0xf601981af003e 0x1a645cd875f12e5 0x2a40d981bb047e 0xf426a808514ee) (w 0xcc081801f01aa 0x111c21e8314807b 0xcc11c8101002e 0xd7400f80d5007a))) (q (q (w 0x31bc1148dba8197 0x21bc35f40f997a2 0xd2c1c982fb0656 0xf242fb8d1501ee) (w 0xac47588cc30796 0x290a07bc1af0206 0x6fc3ec8ddd142e 0x2b42738adf027a)) (q (w 0x31bc07c86150c4e 0x142093c01f17a2 0x647218df71ae6 0x1c407b83cb1d3e) (w 0xd7406581270562 0xf401981030472 0x302065c01f01aa 0x4042238315087a)))))) (q (q (q (q (q (w 0x3aba060c0d50472 0x3a7c3c08e430476 0x3de66183cb0792 0x12641c9860502ed) (w 0x31bc0f082ff0716 0x2406080f70562 0x40c019803d0196 0xce00f80d50472)) (q (w 0x5a01eca4d04c5 0xcc263838d0256 0x7c06a8395003e 0x48c0ae40c18066) (w 0x3bc07480b505ea 0xe44365854b0012 0x35477084c709d6 0x266c02f40cb803e))) (q (q (w 0x135426884e31396 0x1f742b08ab481df 0x3ac4077899b02ee 0x32c13382b100e2) (w 0x7c06a80330182 0x1f744a3884e8067 0x2a2441f40c182ee 0x5dc42587dd109e)) (q (w 0x212c21b884c8197 0x231c29b807a81ab 0x2a640d7817f12ca 0x2fdc1ba86bd0d96) (w 0xe0c0818147003e 0x13203dc17f0066 0x644b28407008e 0x7c0c88a4100fe)))) (q (q (q (w 0x5fc06a81af028e 0x11e019807b0472 0x1f62026c0a912d1 0xfec4e581bb103a) (w 0x48c53b84db010a 0x7c02384d50d96 0x6c43d7404782fe 0x1ee59e87b30f62)) (q (w 0x3e415888cb0181 0x145a077c19100fe 0x14442540f781da 0x3dc0f0802a80a3) (w 0x33341ba83710652 0x12a015c56717ee 0x146c2f78bed192e 0x404532807b0ace))) (q (q (w 0xda400c81910056 0x63c028831d0212 0x232c2db402b828e 0x14b4468840f07b2) (w 0x325c0b18ee101da 0xc74015878101de 0xda40c7801900a2 0x40c0d78383008e)) (q (w 0x51c00f823902fe 0x1ac426402b8066 0x213c21c884c808f 0xc04170404b9096) (w 0xdbc0f482e5192e 0x173c2d882c880a3 0x1a3c02889fd016e 0x192418f83270d96))))) (q (q (q (q (w 0x14f2028c995059e 0xb7c0b6849b1932 0x13440c865d03fe 0x135419d86cb0f5a) (w 0x19245d182cf00a2 0x1360538995003e 0x2a64053803d03fd 0xac0198147009a)) (q (w 0x11e3028046807b 0xc9c0dc801f0726 0xf4055802b003e 0x7c18d80ca809b) (w 0x13401e80ab0056 0x84c3c08c96809b 0x382c2b08eb1063a 0x64403f82591d9e))) (q (q (w 0x1340a3801f031e 0xae019802b007a 0xce11682271ad1 0x115201ec2d90775) (w 0x246a014c0270052 0x97c657813b03c6 0x65c1d681710762 0xae086802a809b)) (q (w 0x4a028c0cf1235 0x1724412401382be 0x65c211836b019e 0x4f411a406b801e) (w 0x60c48d407b832e 0x29e0cb8185076a 0x40c1ae83050bed 0x2de1c982be8157)))) (q (q (q (w 0x40454e88e9115d 0x3be11c838c81db 0x3924674845d1041 0xd2207bccff19c6) (w 0x326425782030496 0x5fc1c483b5075e 0x116c5fe89bc8247 0x58c25785cf01c6)) (q (w 0x33c2b284df1932 0x11bc3dd412789aa 0x4b60a383ad0516 0xbbc09681c1072d) (w 0x9cc03d86c9024e 0xe241438123063e 0x2e8c16a84ed0542 0x7c0168995059e))) (q (q (w 0x13b2091c17f0056 0xb4099826f1a0e 0x10a016c02b003e 0x36ea016c02d0246) (w 0x2f2a021c19300fe 0x80c0ec84d30416 0xac4163825703ce 0xec41e383c90696)) (q (w 0x6b42858393075a 0x48e015850b053e 0x64c0848c450691 0x6bc1bf83f700fe) (w 0x13b2096c3930a16 0x80c096839104c2 0xec1d784af0d92 0xa7c091802d003e))))))) (q (q (q (q (q (q (w 0xfda096c02b0a16 0xac40f386c91276 0xe4c09685990792 0xac016850b053e) (w 0x1ac03a41238246 0xac016801f0246 0x4b6364802a8247 0xfdc5cd81bb0d35)) (q (w 0xac28581af025a 0x4c600f84d514ee 0x29a4099c45f0721 0x4c413984d10d36) (w 0x48c00f84d50056 0xbe40784123805a 0xd2408480428263 0xf1c1e4834b0562))) (q (q (w 0x19e03384e08087 0xe4c2fb82030086 0x4c41c5847d0016 0x40c016802b003e) (w 0x2ad404a821c8263 0x524181859903ae 0x79410d82c101ee 0x10c1e383c90406)) (q (w 0x146408181ad079e 0x2561c982390202 0x12c461b8053073d 0x61c08d8d1f0b0e) (w 0xa3407684f50316 0x3b631581010a32 0x18ac11c81ad012a 0xa340cc8042812b)))) (q (q (q (w 0x25406984f706ba 0x8e4080838b0726 0x34fc3d340958056 0x22425b8d1e827b) (w 0xa3427b80ec8113 0x4b404a40ed8202 0x25601681230262 0x117c27683050279)) (q (w 0x404044809505c6 0x40c0d78131025a 0x6b401681230472 0x19c00f40958056) (w 0xac46b44067876a 0x117c10180670792 0xec1c683910726 0x19e0158095003e))) (q (q (w 0x4c60f18b4508bd 0xbac6b4819909d9 0x299c044813d0262 0x19c364839105c6) (w 0x6b40168123012a 0xec09940678056 0xe4c10180428113 0x40c23e838b0bee)) (q (w 0x1bd434683cc812b 0xb5c01385a9046e 0xcf41a1862d1012 0xbd41bf845f09da) (w 0x1ec770809505f2 0x40c015801f00ce 0x7946374027835e 0xe2a04ac1030406))))) (q (q (q (q (w 0x2232098c0430726 0xc5440b88af00a6 0x347c25486990c96 0x3e4364807f14ce) (w 0xb8c17c82f50732 0x40c01380950262 0x7c033807b0472 0x9e01681230056)) (q (w 0xe4c1e482b11865 0x9cc044838d01f3 0x19c03d802d004e 0x144a013c02b003e) (w 0x1b2407383f70366 0xb4015850b06ba 0xe0c1c281af0206 0x29c0c74067804e))) (q (q (w 0x2260a381091932 0x104c43a88071535 0x148c38a85850b06 0x14fc47140a78b12) (w 0x19d418a8a43115e 0x6c0c740e78c96 0xa8c104401b8322 0x39c37b80a70036)) (q (w 0x224289819903ca 0x51c03386c90c56 0x6b41c281af0472 0xb45fb86af0056) (w 0x7c01383830206 0xde40af8f1880cf 0x142c1fb835d00fe 0x9c0a3802d0056)))) (q (q (q (w 0xac44624089835e 0xd12053cdbb0692 0x29a073c5990752 0x39c0af835d0332) (w 0x6c03f810900ca 0x4040768191031e 0x8e40a3812d0112 0xac0d68027070a)) (q (w 0x21aa032c067005a 0x38c19586bd0dda 0xcfc407835d0c5a 0x29c101819903ca) (w 0x6440c7807f0212 0xe1408181471dc2 0x7c032807b0706 0x29a033c02b004e))) (q (q (w 0x6440c7807f0212 0x19403d8067012a 0xac016801f070a 0xdd2032c027028e) (w 0xd22033c2f90702 0x80c162824b07b6 0xe241d783b50be6 0xb4032802700ce)) (q (w 0x19e00f802b0076 0xf241588a991c15 0xf944a68eae8113 0x73c036816104e2) (w 0x7b4015850b035a 0x2241c9838880db 0x2560328027028e 0xfdc03a83790025)))))) (q (q (q (q (q (w 0x142c04a800f00c2 0x4e016802b004e 0x76412189171235 0x5c41d683b101ee) (w 0x57c0cb802d0056 0x16641c4802702c2 0x1940098095033a 0x3c044401380ce)) (q (w 0xbc4276806d00c2 0x19401381470a16 0xac00982fd00ce 0x64403f8ece80c3) (w 0x1940a3834300db 0x1d60158013004e 0x13d461c8985186d 0x1d4007828d14ce))) (q (q (w 0x51c00982e300c2 0x4e033802d004e 0xe4c1d7880f0085 0x3e2021c03b0712) (w 0x9cc021838904e6 0xb4032801300f6 0x91a00fc01f0056 0x7c17c82fd05ea)) (q (w 0x9c01580650026 0x70c6be8dba8027 0x34c453a8930803f 0xf9400f8149105e) (w 0xf1c1e4806f0562 0x1b1400c8393006a 0x24c427a88a8803f 0xe2a013c019105e)))) (q (q (q (w 0x1ba00fc26f003e 0x23f41bc802707ca 0x9bc00986c5003e 0xae302804a803f) (w 0x213a016c3930256 0x166401583a914ea 0x9bc016838a8087 0xd1a030c01f002e)) (q (w 0x7c030806580d6 0x3c44317401f84de 0x2a42528613085e 0xd74030c19f0812) (w 0x9bc00985dd003e 0xf2403f8376803f 0xeb4055406788ca 0xb2c0338c3d11fa))) (q (q (w 0x1b1400c819f003e 0x4c1ae838b0726 0xe4c023802a80d7 0x11e035826f0716) (w 0x11f400580ab166d 0x1ed41f387b080d7 0x16641d680ab1876 0x11c035819d034e)) (q (w 0x4c36280190716 0xb2a023c26f003e 0x70c362801900ce 0x40c009847d0bee) (w 0xe4c015801f0726 0xb2033c38b04de 0x11c033801704de 0x11c412887a4805b))))) (q (q (q (q (w 0xb41c540678f6a 0x10e46c68ae2805b 0x3d400589af018e 0x9bc5b88a73187a) (w 0x17bc59b406b832e 0x1d60058209173a 0xf1429f81a500cd 0x6741a98a8d0b32)) (q (w 0x9bc11c8393034e 0x5c1c58075051a 0x11c016810500d6 0x2fea00fc391003e) (w 0x2a44b081e11862 0xd7417f819f0812 0x3c2016c17f0026 0x7c01682fb02fe))) (q (q (w 0x3ec42140478206 0x14740b48d8880cf 0x9c1f28bfb0c2a 0x5fc362801900ce) (w 0x33c67c813e80d7 0x1b1400c804302ee 0x70c023806b02fe 0xb408182fb0bee)) (q (w 0xb6009801f05c6 0x5fc1bf81030869 0x5fc1bf810300ae 0x640ad80668087) (w 0x294421440478d8a 0x10c02380cb06a6 0x7c1718013005a 0x4ec48d402d82fe)))) (q (q (q (w 0x11e1a98a508087 0xb8c0168105051a 0x35f410c402d803e 0xe4c00980b500af) (w 0xb426384eb059a 0x18346be820680d7 0x226166831f0726 0x22204ac60d1ad1)) (q (w 0x41a035c01300d6 0x1b1400c838d006e 0x16aa01bc02d0026 0xaa044c4d709d6) (w 0x7c044838d0726 0x2b2015c06b005a 0x86417f8ecf03c6 0xdc01581e10386))) (q (q (w 0xae016801f0026 0x131c00883b102e5 0x7c044838d09d6 0x10a008c02b005a) (w 0xbfc0f180e501d2 0x78410c824b0066 0x4c01581970022 0x1292008c02d003e)) (q (w 0x1024054861303fa 0x25440c7401f833e 0x47c08e895d1ba6 0xc242fb817d0057) (w 0x177436280190206 0x1e1c686402d82fe 0x13546ce86990c0e 0x1bc30384148067)))))))) (q (q (q (q (q (q (w 0xb426a80330376 0x11f400f835d0716 0x177400983090bee 0xbec081801102fe) (w 0xc242fb801f06ba 0x177408180110026 0xb4c2fb402d82fe 0xce081847d0d8a)) (q (w 0xde4278275107d 0xe4c36280190c0a 0x177401680330716 0xce009801102fe) (w 0x592021c02f1139 0x192c0cf8a47023a 0x50417d86f306ba 0x1b1400c82d30bee))) (q (q (w 0x40c11c80110026 0xdfc016817f0bba 0x11c01b406b8066 0x4c362801905c6) (w 0x5fc016806b0066 0xd740be85f6805b 0x1c405282a505a6 0x3c03d8c3d11fa)) (q (w 0x5fc08185dd005a 0xe42016c0110026 0xc2c2d540338112 0x4413c826f09d6) (w 0x62023c02d0026 0xb41c8402b8056 0xbd40fd8e5080d7 0x9e4019838d09d6)))) (q (q (q (w 0x1be36280128067 0x1ac009802d0065 0x210a008c011008e 0x1fe400c802d805e) (w 0x24c40a2402f908a 0x6452088451086 0x6dc520805e8067 0xcc5fb86bd0a8a)) (q (w 0x1b1400c84870bea 0xe0c08181470067 0x11e009801102fe 0x1664520830d0095) (w 0xd740af804700d7 0x4c362801900c2 0x440a3817f0bba 0x290427f884e808f))) (q (q (w 0x57c02383750b32 0x1b1400c806106ba 0xe0c08181470026 0x11e0bf85dd0022) (w 0x22603783690031 0x5fc0088147008e 0x29e2028c3c808f 0x2a62cc84ff19b5)) (q (w 0x1841ae815f014e 0x5fc2ee81470026 0xdf418c4061851a 0x4740d581350a7e) (w 0x30ea055c28d028e 0x17440d285891742 0x67429f83ff0b32 0x47409a81ab034e))))) (q (q (q (q (w 0xa3408280610156 0x440a38047032e 0x13d4267404782fe 0x6452087dd1086) (w 0x1e3c1fe8a3c80c3 0x18477084d508b2 0x17dc1c181af028e 0x57c36281030612)) (q (w 0x5fc2ee801f06ba 0x1860088013008e 0xbe00c8a41005d 0x2b6188860709c5) (w 0x33040e081390655 0x135405689cb0ba6 0x57c0718061005e 0x7c36285f706ba))) (q (q (w 0x51c00980a50612 0x441c283830206 0x7e023817f0bba 0x18600c8a41006d) (w 0x440a3801f0111 0xa941ae401f82fe 0x30f447e815f00e2 0x4c023801f00f6)) (q (w 0xed425a401f8022 0x57c0b081dd03b6 0xebc02b84ae808f 0x4426b80470726) (w 0x15e00f801305ba 0x11a41788511094d 0xb241c4844909ba 0xb7402380570113)))) (q (q (q (w 0x15e00f80110026 0x35a41bc827f0079 0xf6210860d1d9e 0xb74023808900ae) (w 0x15e00f80110026 0x3cc0a3860d00d9 0x4c008801f00ae 0x1fec520801880af)) (q (w 0xb12036c2dd0d8a 0x6426b83af006a 0x1b201ac3930d8a 0x1b60a3815f02c2) (w 0xe4c01a8a410095 0xdd201ac6c50032 0x15c01a84d70066 0x4c0088147003e))) (q (q (w 0x1b1400c806d00d6 0x7c00881470026 0xda4214403380ae 0xcc0088013028e) (w 0x135c097403380ae 0x5840ee8528806b 0xb740a3850302be 0x704219404b8026)) (q (w 0x13541858a19024e 0x1bc6ab82ef04f2 0x4400f801305ba 0xd4037804b0056) (w 0xae00f80330022 0x7c015809501e5 0x115201ac0130022 0xd40388c9f0c1a)))))) (q (q (q (w 0x4c008802b01e6 0xb8c7a340358066 0x32bc00c83ad0712 0x67c64b83510d8a) (w 0xac07985d9006a 0x7c01982790022 0xebc12b402b8026 0x28640e940358466)) (q (w 0x12f41c484490d22 0x135c01a8529075e 0x4c16e8279028e 0x129430584148097) (w 0xbc26a8a991d9e 0x440a3804b0d8a 0xac009801f0066 0x1c475e8018805f))) (w 0x51c26b80350d8a 0x7c01982790022 0x19c02f0026 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,126456119214177),(2,1805962143481282566),(5,139100167577754),(7,1761313),(8,12215074862),(9,1884206),(11,131956496031856),(12,14362787926),(13,2147696647),(14,1085491219147202593),(15,12215214126),(18,113812742193227),(19,123159665098822),(20,129201811284014),(21,129204830453792),(22,67706560963669859177349152),(23,113811667664928),(25,139100435103776),(27,9298212968724330897462),(28,1085484072321990798),(29,139103321907373),(30,5111761502371993159837214854840366),(32,8892366527523834789912),(33,76170591335567995099693088),(34,100065222271009),(35,72544219966340995178782854),(36,4868226487533263457290449174183983),(38,37720678194094237106689669979703722017),(39,4169414546461900931086),(40,1013423726149107745),(41,463925743039668258),(42,117659958591514),(46,307043285808352090816887857186),(47,14564114486),(48,76170960675831716245667866),(49,117661637206151),(50,1053966021754732577),(51,1008906378532282418),(52,9335088385292863995920),(55,1761326),(56,132503030603822),(58,1139534412729499681),(59,3763586198831395717142),(60,4612190479866481352736),(61,132506251018273),(62,309515235217572420619851751430),(64,623994626214476528984481652834),(65,79724190687278),(66,76171219020333937753448590),(68,8670902063131857748014),(69,309515234700982517363571286022),(71,145657470359730513233985759893792879804439),(72,8855473096556791848992),(75,8855473083357954695200),(77,307039356430458417006519058460),(78,450386354170494990),(79,8265073670418691309601),(80,309520072839528462526049624098),(81,37783212016545651778838562),(83,139102113726497),(84,9298239962827928641562),(85,9335106456869937799201),(88,62126098292768),(89,8670992116981188083758),(91,10335264819),(92,7584129072),(93,99516339675270),(94,8892393606853006991505),(95,68009715026031669142495374),(96,9298172423124954775584),(97,247604632505755320172889169930),(98,9335137998015013716113),(99,16107044897),(100,262473514573395310948597170203),(102,2147663891),(104,58830448975883),(106,76171182126845787447410730),(117,6936782004019558244492),(119,12617728043),(121,1058470171071701038),(126,1080990366688133217),(127,1053945678844493871),(130,12214255649),(133,1013423726350540889),(134,15436529697),(139,128657894252640),(148,1139464037944721440),(154,48384350543894),(155,65592121722282586550730899),(166,23576710133417695477161994),(167,594281949503941181239244701728),(168,8265069148673967251488),(169,2170465432223050018738192322396182),(171,32040334496790677607899159),(175,10537361555),(176,10537361547),(183,139100503122067),(186,76171182000718603897716768),(188,126458870415393),(192,62129588461606),(194,1139534411521564825),(205,264949393471234821048244518918),(207,127004801294382),(208,1824012830639841356),(218,463901001343385614),(219,76473192207307014848250063),(226,1787947744971800582),(232,94018043199622),(234,71032915225943315145900078),(235,14905419600110310195234),(248,255045873156951779398740230154),(249,56631425949737),(256,10847144912192706764806),(258,1008920128266493985),(262,8486511180838037700742),(264,8855473106445551394849),(267,9335106441476708581423),(270,1823976541990764550),(271,99740291179273087862595594),(272,31133529595748043731427334),(273,131956428636193),(274,30242472492543235368094728755077586998),(282,16174415905),(285,58830784946218),(288,58829711204378),(291,792727003308638254),(294,1342130966025822218),(297,72540862289556782375501838),(298,15772000427),(302,594274089346003109689253003311),(306,62125561430054),(315,8301971669862990356621),(317,252563344724350982228952563718),(320,1841990940500246534),(322,819752444262473760),(324,138554573168781),(326,704545),(339,797231153564221487),(341,1013409980105809974),(342,1013424271206694945),(343,123707272380444),(347,62129655111721),(348,70730646913613844368941103),(350,62125561430033),(353,1823976542930321414),(364,131953543487632),(365,2535581007550024119649624467505186),(366,1040445324785672238),(372,2515283741154743727621145616498722),(379,1378131176279400466),(380,12282405043),(391,1139534415280079048),(395,9335137998013805494319),(399,1135039063265132590),(400,11409768509),(402,9298167919527609155616),(407,10402136078),(416,1013423727491358865),(427,4169441598847467315247),(428,11289650595529817792530),(433,436892599731879950),(435,132504976212001),(437,1013428677307007133),(440,139103321661585),(442,9335133493863080427692),(445,5963280979563838061115823297224710),(446,139103322177569),(447,12685041835),(449,12684976283),(451,139104395567159),(452,12617924778),(453,12617924762),(454,12617859226),(455,103366039781530),(456,11946770586),(460,827442),(461,13623853138),(463,20771256487531676735806756017280270342),(466,113257281790049),(469,307039355139001662269479469084),(470,12685058205),(471,16980091061),(474,16980091037),(475,1139543212648308896),(476,62129655578671),(480,932341891298631726),(487,5301862411),(488,1080992568865325155),(495,1008886590141939745),(497,14228750536),(500,16106512419),(501,8855491097756061524000),(505,851280391641473078),(506,1139543211976663185),(508,39880531579138626599483461024092536864),(512,55314923963861595010187296),(517,212942008510136900825406062598),(518,113813010128911),(526,4169414564054959407136),(527,2535588436399259546611338247995426),(528,9298240006267967348906),(530,8486466157486549950486),(532,15503638614),(534,37480722140566484148412450),(536,247613398103517349160107237410),(543,671779),(546,5503574027),(547,9298240005718479913066),(548,12617859219),(549,9298240006267967471818),(551,6936795525814429106322),(552,16980467885),(555,121509860958346),(572,10994736875882827579430),(577,1085496714423672977),(578,1008892638596743264),(580,1139511322314227851),(581,927827845304074318),(584,247614305093066008950760161294),(587,1085481322938507406),(591,932356183070220359),(597,129207784521867),(602,103366308298922),(609,12617703571),(612,1747451636638908488),(613,132506923581613),(623,1085491219147202705),(628,16322417255883433553510406),(629,12148097178),(630,100617327558790),(631,8670816491989286207622),(635,5839118355),(636,1139543212648317067),(643,1053968768855891987),(645,13893034119),(646,37783101318067909449646114),(647,9298167898636351176720),(654,1135030265761824824),(659,9298212981918470389814),(675,30831187460379394424700950),(681,15052993577441346977817),(697,8301998717852187885720),(698,819754099772031030),(716,138554572505116),(729,132505379938511),(751,1751918947952836614),(760,123705595469969),(763,98967590625448),(768,128106460143654),(770,4026982432),(784,13282160193960348811304),(789,1753189),(815,222653386547206),(827,130307833176253),(847,5534662808035803062311),(860,4966318099),(865,8486466158036574757010),(881,111608819621914),(898,14315123789751604543522),(900,16616587303057544092882480982233595910),(901,15089887040847405711394),(906,6174728218),(913,15053106169082507141192),(916,3186983),(920,3186987),(925,3186995),(930,113259898847265),(935,1823983689890152463),(936,1751930493898776586),(953,1035908187906162790),(954,1080944184179867760),(964,5906292758),(966,1053922586415644778),(969,43433863626774),(990,43433863675930),(993,126453501706273),(995,9335137998013872963760),(1023,9298240005710560288847),(1049,12683968544),(1050,1139543212648005808),(1051,1040431573171961870),(1052,1139543212648317134),(1056,8892344074404871397580),(1080,1085485721588998279),(1092,247724370401951767),(1104,1139543212646916128),(1117,1080963970153963552),(1118,1085496717980852429),(1119,132506990485703),(1120,1080963973643624480),(1124,819698566112337952),(1126,1035951067181686880),(1130,1058459725644046478),(1135,63778587426889),(1137,63779258556504),(1143,463901001410535466),(1144,62126165450784),(1148,2028456387322359838346022978994186),(1150,15033565217),(1153,3691397158),(1158,247617025176164644919093821456),(1159,1139543212648317130),(1160,1085491219751624864),(1168,3691274262),(1171,37783101205464172722520098),(1173,3689565013364829323278),(1176,1008923976489705526),(1177,123157516910649),(1185,1139543212312625357),(1191,1053968771675086944),(1192,123155772080155),(1195,139104395690157),(1196,450385803542265873),(1199,32342566154381060164829198),(1206,8389361724),(1215,5906276408),(1218,8389279794),(1225,463924642386993199),(1226,1884387),(1227,129207784136843),(1229,3691380768),(1230,30239120080915),(1231,1139543212648317098),(1239,138553498501153),(1240,8389410903),(1249,68727262289997),(1252,138552290484302),(1253,1085491220020134095),(1256,131951059410991),(1262,1085497268005109960),(1268,1085491219147604166),(1275,819734300642893839),(1280,563012083009732682),(1290,68725986902042),(1292,114363102093451),(1293,58830785011762),(1300,8389042208),(1302,68725987016736),(1304,62129319985222),(1305,14315123789751940145186),(1312,47832447057946),(1319,59380809392170),(1325,68725986951200),(1335,13429788193594314203180),(1337,15033630753),(1339,8892384612298606108870),(1341,9298244509318241714380),(1354,1085497266527469600),(1362,14905419600110645796898),(1363,7785340978),(1370,2147721230),(1371,1080977165501472815),(1377,2028456387322359833842423351623686),(1390,1013430876330262673),(1393,68727060914268),(1396,59380809392207),(1409,62129319837744),(1425,50583441170465),(1435,10470162465),(1449,123159127375905),(1464,128657893703713),(1478,29922832695026112912244742),(1485,1049465171377447046),(1486,10470228001),(1487,1035947225669755014),(1490,113259361722383),(1492,43433863675926),(1493,48384350765111),(1511,139104060145844),(1524,1080992018774425760),(1530,1053968768856514614),(1533,1053969871657287846),(1541,1139544862318485692),(1546,62129655570479),(1556,58830784872486),(1564,5839077402),(1566,15033663521),(1571,1085491219280551951),(1573,53332153073696),(1578,927841582420713487),(1585,58830852251686),(1587,1085497268072161425),(1594,62126433959983),(1597,2028471242300489109506482273075206),(1600,1135033558256984169),(1601,936862535235256395),(1608,138552827355222),(1626,138554572185712),(1640,122105197400136856654594080),(1645,138548935098401),(1653,8486430115490425069607),(1656,8486322008206566809616),(1657,1008905284121591904),(1660,117659959230487),(1663,1035926881885814886),(1665,1085495067438088337),(1666,43435675926575),(1668,47832514355238),(1672,62126433886240),(1675,1008919572671488015),(1679,8634112172063478898702),(1681,126454038577185),(1683,25840670949393),(1693,53331616145440),(1720,9335137998015349260457),(1727,30239724142609),(1729,1139543212648169648),(1732,131953610063929),(1742,1085495068646301872),(1753,8855364980471941685280),(1760,1080977167783157775),(1762,65288746528713412862705809),(1764,8855473083357954695207),(1769,53332488675360),(1774,12215058489),(1776,391856601444909081),(1780,463901001410535438),(1781,9335137998015282348220),(1784,13355384919),(1788,819734301045547040),(1790,623994323983012566448336543792),(1811,3154403342),(1812,62126098341920),(1822,43985767284783),(1824,1035927976699158551),(1825,113261912113209),(1842,481942341645951023),(1855,9298240005716868702286),(1857,465519862336850895076083253388),(1859,8671005666816961405067),(1870,563012078982660125),(1879,1135033560404377661),(1894,76170960747889306391732262),(1895,93469629595694),(1897,14315231909132372639788),(1900,1080987070233444441),(1922,113260167282721),(1924,1085481865244311577),(1926,1013430876934242385),(1934,5301985309),(1935,62129655382063),(1955,6577381426)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2500204 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x440a3806f00c1 0xae019802f0056 0x11c053803d0111 0x1212017c01305ba) (w 0xf02019c1ab00ca 0x30f45ce8b370682 0x4c16e802f0066 0xbe015801f0022)) (q (w 0xa416c804d0969 0x3cc12381d50166 0x4c0af8161008e 0x336c2ec89b08053) (w 0x2e7459b8371063e 0x7c0088029187a 0xa6017802b051a 0x58424582410f19))) (q (q (w 0x51c054814702be 0x2fa2019c0ab051a 0x20c5fd88fd045e 0x67c1238ecf0062) (w 0xbc01480330012 0x65c00f80110026 0x23f2004c02b020a 0x57c123402980f6)) (q (w 0x1ec0148c3d00e2 0x7c008802b0012 0x33c2004c0130d8e 0x3992008cdc9057a) (w 0x213c45988b71902 0x22ec03a8c3c8027 0x241c9837f076a 0x3c7c206809c803f)))) (q (q (q (w 0x192c31f82bb0122 0xe2c1718399179e 0xfe442440298012 0xfa447880b906a6) (w 0x7c014402b8576 0x972014c009012e 0x1fc0bc8d2304ee 0x3c7c14c88ef0952)) (q (w 0x8e45e7864b0576 0x4140cb800904aa 0x3422017c029003e 0xbc018cdc91b12) (w 0x24014828d020a 0x2f3c13e83748053 0xa5a00fc029003e 0x7c00489d10022))) (q (q (w 0x270c10f40118472 0x234358875d0e9e 0x2e414c870b03ae 0xac15d83a70746) (w 0x121c46088bb07d2 0x62403b401f8122 0xaec14c88ef1c82 0x3c3158105051a)) (q (w 0x414014c0310012 0x17dc10a801f051a 0x8e4004863104aa 0xbe71488c0803f) (w 0xa4146403381aa 0x2400f80d50066 0x642008c0110472 0xac460401f82ae))))) (q (q (q (q (w 0x7e00f81928057 0x4400483211175 0x1141b889328067 0x68c03483571bba) (w 0x41400481a70356 0x39941be88cc806b 0x68c09a80690a7e 0x2408e81a70356)) (q (w 0x4140188035051a 0xd60048033051a 0xa2422780eb071d 0x6742cc86430842) (w 0xb6a01ec197132a 0xd4c57182b70b2e 0x2432682bb0172 0xfa401e84470026))) (q (q (w 0xcc14681050062 0x460048011006a 0x22cc009c07d031d 0x344414b88ef1112) (w 0x24c478834d0162 0xfa415d80b9009e 0xb9c1a683348063 0xf241d384788067)) (q (w 0x7143a78733154a 0x2354225843b0d72 0x1fc6e08093011a 0x1ecc45c8631003e) (w 0xd6453881b12b2 0xf2415880c51bf1 0x2f3c1c989950012 0x1b5a01ec0110cc6)))) (q (q (q (w 0x155c3bd86b50c42 0x16c0948751171a 0x43c31c863b00d2 0x64c0c8864b0a0e) (w 0xacc149828f179e 0x18144cd88af0726 0x7d40f783531afe 0x11600481c703ee)) (q (w 0x11e48182f30e9d 0x12e40b88a3154a 0x10ec17484a71005 0x318c31e83e50bce) (w 0x26402585db1852 0xcc0da88ef00fe 0x318c2f3819a8097 0x7c2838119056a))) (q (q (w 0x72401981931bd2 0x134148899a809b 0x1d3c14e404b8096 0xbcc55281190336) (w 0x240c4cd82150672 0x227c4578cff06a6 0x114019804b1026 0x2436e867b070e)) (q (w 0xf2421683c6808b 0x192c2318bcf0726 0x13636e8a4f0c7a 0x15e14a828f0139) (w 0x1ad439e83590d51 0x160cd80050816 0x20fc283802307da 0xac41488d030326)))))) (q (q (q (q (q (w 0x9143fc89590f3e 0x186c30a86031096 0x2fd442280570bfe 0x1fc24b405b9092) (w 0x16c464892b107e 0x13402b860307ca 0x2fd442589590f3e 0x1143fc88451092)) (q (w 0xf6008803d0012 0x7e423185df1da5 0x11614e8a4f0c7a 0xce404687511465) (w 0xd4c4cd801f0066 0x16e0fb881f1156 0x240a00fce27003d 0x240fb8605016e))) (q (q (w 0x28cc3a8833880c3 0x21e440180331336 0x19604680991c86 0xd4c3028215083d) (w 0x22cc035ccff0d62 0x19ec0308813113e 0x265400884cb007a 0xd4c20f860480c3)) (q (w 0x1be0fc865e80db 0x16412640718ff2 0x1cc40388059853a 0x2741598aa51466) (w 0x21143fc86310322 0x128c21d86b880e3 0x24c62a808b09b2 0x1e7c514807100fe)))) (q (q (q (w 0x2114424884f12b2 0x4400480610ff2 0x30c0a94061807a 0x7cc1748245047a) (w 0x22ac45b85db1852 0x1c60fb8033103e 0x8740f985e703ad 0x91411e85db1cca)) (q (w 0x6d400f85070232 0x7dc01981931c4e 0x1d626c850e8067 0xd4c04585e70dad) (w 0xcc04986b10a0e 0xd4c19c83350396 0x1b2019c1f700e2 0x22cc358899b056a))) (q (q (w 0x19ec0198813113e 0x11b463d406d8012 0x13a4183896d0dce 0x8c614407181c2) (w 0x644068807103f2 0x1c646f86a90326 0x210c183872312d9 0x315404284e90502)) (q (w 0x1c403f8093011a 0x212c35488df01c2 0x149c4278bf50d62 0x1de3fc88451092) (w 0x44004806100da 0x311c03a4011807a 0x1fc00484a50952 0x460868010807b))))) (q (q (q (q (w 0x6ac0ce81a30081 0x18c401580088083 0x8e4275402b8dba 0x1d671488b080c3) (w 0xc445881f70069 0x265401584eb0472 0xae00480110606 0x21143fc86dd00b9)) (q (w 0x99435c81f08063 0x112c1d382390876 0x2354018884f09d6 0x1fc0468c5513ee) (w 0x2134688804f11e2 0xac3fc88451092 0x4418189950c62 0x10640a6402b8012))) (q (q (w 0x54c7328c29048a 0x9941de84870172 0x23c41f4834f07d6 0x7dc45d80911182) (w 0x320c31e403180ea 0x2c0c14a83e50952 0xd603f81811462 0x212c02782bb18aa)) (q (w 0x2114424884d17ea 0x2401580310ff2 0x7bc44480128057 0x2414b83c903ea) (w 0x227c40980110606 0xa4c16140139166 0x1d444ce403183ea 0xc414e808d0e9e)))) (q (q (q (w 0x240098aa51466 0x227c40980110606 0x2a52009c01100c2 0x20d46f582a709ca) (w 0x4c1d7899f0cc6 0x7844ca800906a6 0xf2009c02b0022 0x2672018cd030c02)) (q (w 0xf4032407b8226 0x1ec5c6860307ca 0x21c4cd82b50566 0xc0c00f8093011a) (w 0x7dc318802b0022 0x23ba01ec0090026 0xac4477406180c2 0xebc4cf88350472))) (q (q (w 0x26540048013007a 0x11e2009c02b0022 0x197c0f8803d8e6a 0x163c21d85850d72) (w 0x31541d384d90946 0x1e7c03f8093011a 0x256404e83c91086 0x1fe431883030182)) (q (w 0x1964278009108a 0x21243fc806f0011 0x24318819100b2 0x3154149803080b3) (w 0xacc3cf873100b2 0xac44ac8aa51466 0xac008830300ca 0x4c42488450ff2))))))) (q (q (q (q (q (q (w 0x22fc01c40318012 0xa646f5807f18aa 0x302c11c82b10d7a 0xebc4cf8663106a) (w 0x265400480130062 0x11a009c02b0022 0x1b401540318526 0xeac30240398026)) (q (w 0x64c0c887510296 0x28cc15a82b30062 0xe436e899b154a 0x441818813113e) (w 0x7dc02540318012 0xc401c80478dba 0x7c2018c0090026 0x64c122823d0a0e))) (q (q (w 0x30a201cc2990536 0x10ec1f2863d00ae 0x27dc26c84a3094a 0xc0c01c807f18aa) (w 0x212c5fa8849108a 0x7c401186028073 0x64428380d1043a 0xba4301404b8326)) (q (w 0x2a9402582930522 0x1dc36e80390566 0x21144248bf51096 0xac00980310ff2) (w 0x4e00883030012 0x41400480610081 0x3422015c0110026 0x2402081f70786)))) (q (q (q (w 0xac0098105051a 0x13ac11c80288057 0x4c082828d0022 0xcbc008c0090056) (w 0x3abc3a78cd08027 0x21c43b980bb01a6 0x21c3d78a410032 0x26544cb83030026)) (q (w 0x1ef443e889f1026 0x1ac00881470012 0x19ec409889f1166 0x22a009c9950996) (w 0xa604387990f56 0x264c0e685e50115 0xa426c84a507ca 0x7c03f801b00b6))) (q (q (w 0x240c781130c62 0x21e4401808a8063 0x6c08980311106 0x1ef4009801f031e) (w 0x18c400881470012 0x162442088428027 0x10ec2c28055142a 0x13640c8807f0946)) (q (w 0x256441f879f117a 0x1fe4422884f0f7a 0x51c4ca80090026 0xaec01e40138022) (w 0x22ec460874f074e 0x44c318805b07d2 0x7dc0a38191031e 0x4c00880750012))))) (q (q (q (q (w 0x1b8c225401f8012 0x27dc06088d51086 0x13c15d807f18aa 0x1fe4422884f109a) (w 0x26540048013003e 0xa62009c011028e 0x16cc45f84a500fe 0x115c29082b107c6)) (q (w 0x1bdc379883508e6 0x13e448782390706 0x2654004899f0cc6 0xd341998708803f) (w 0x23c468882bb0162 0xc6409889f1162 0x24009801f005d 0x17468840398022))) (q (q (w 0x1fe436e863111e2 0x21340048849108a 0xe40088013003e 0x227c04588b28027) (w 0x644004801b1026 0x63c2838033028e 0x440048013028e 0x16440af87ec803f)) (q (w 0x286421d87730b0a 0xc426c88710946 0x2443e87af00d2 0xba46144031828e) (w 0x1fc02380308067 0x64400c8507021e 0x63c69387bd0036 0x7c00481471482)))) (q (q (q (w 0xd200dc0130022 0x1164251401f8576 0x213426c8a191286 0x212c4248bf5003e) (w 0x1ef441f8d270f3e 0x440a3819100fe 0xc600d80130012 0x1a2421d849f0c05)) (q (w 0x193450082950522 0x21245fa884d01aa 0xe6427807f1096 0xc401c84d90101) (w 0x6443cf883f00fe 0x2fd44248d270f7a 0x4400981470036 0x290421440138012))) (q (q (w 0xc61a983388037 0x2401882931335 0x20dc009801b031a 0xdc4016401b8026) (w 0x1b1400c8cf9005b 0x1fe44ac879f0326 0x6c0098009108a 0x21143fc804e8063)) (q (w 0x37c201cc84d0012 0x13640db84a51262 0x1b1400c89f700fe 0x17c009803118aa) (w 0x377201ec0090036 0x23c442287f9005a 0xf4426802d8012 0xc44fb86c50032)))))) (q (q (q (q (q (w 0xf600980090036 0xf4450802f0011 0x1f1c1d78574805f 0x11441428d711b06) (w 0x2441f8c550072 0xe60178013007a 0x170c2c483f30ded 0x319c18788431262)) (q (w 0xb4426866309b2 0x1b1400c803113ee 0xf4017805f0072 0xa72016c0130012) (w 0x2ad4157402f8336 0xe60ba88430063 0x19ec318884500f1 0xe4018884f1086))) (q (q (w 0xc401b84288063 0x6c009800918aa 0x3242c04031805a 0x106c25c87150a82) (w 0x296c2c78a2d09ea 0x1b1400c8487108a 0x6c42780130062 0x210a01bc631005a)) (q (w 0x1b1400c80370556 0xb400d884f0026 0x151c25c808e806f 0x296c192858f09ea) (w 0x21143fc85f51086 0x1b1400c884d090e 0xdc155884b109e 0x64016884f109a)))) (q (q (q (w 0x6c00980310d8a 0x312c1128dd28063 0x1ac400c88431262 0x64018867b0556) (w 0xb400d884f0d8a 0x1b1c009c0130bea 0x6e02e887c8033 0x56414085530815)) (q (w 0x1b24009402d81ae 0x2e420e801a8063 0x6e4788d110576 0xde44780531161) (w 0xfa400d88a71102 0xc431880090dba 0x2e420e401b8032 0x229c01b40398576))) (q (q (w 0x6840eb40378072 0x238c32c865b06be 0x272460a8a290796 0x220c55b888110ea) (w 0xfa401b887d10f2 0x6400480310036 0x3fc17c83748037 0xfc34f85fc806f)) (q (w 0x176c0c08617024a 0x21f46d9807f174a 0x3f41f4841d009e 0x1b1c0a78151074a) (w 0x1b7400d80090026 0xd6c2a8897e807b 0x542ef87050992 0x1b1c1e880fd01a2))))) (q (q (q (q (w 0xacc15a80d71a76 0x24ac1b181930f7a 0x3704440889b116a 0x4c01e88a71036) (w 0x21f201ec01b0012 0x54401c8dfd0c2e 0x4c36383e90576 0xfe01e801b0012)) (q (w 0x1b2444087ff111d 0x6c009803d007e 0x39fc1b887c4807b 0x256460a83610f4a) (w 0x23c401c80b910fa 0x2400c83e90576 0x223a01cc03d0036 0xdc43e986c91bc2))) (q (q (w 0x1c4353403f8012 0xfc65a88b9008f 0x1b1c1e888b104a6 0x206c6e08881116a) (w 0xcb401e8039114e 0x6e00d80090026 0x28cc3948201005d 0x1ca41bd402f856a)) (q (w 0xad45528a33043a 0x18d435440399c4e 0x8417b8d05053a 0x28cc017873b0046) (w 0xf6126829c805f 0xe439880010042 0x615980d71466 0x8604c8e27005d)))) (q (q (q (w 0x22c06f80dd1309 0xbe0c781930126 0xfe06c80db0d55 0x10c2025c0930115) (w 0x224202ac6b50d66 0x22ac40f86c900a6 0x1664ca88391166 0x4c02c88391105)) (q (w 0x16600c89950036 0x24ac02a8aa70059 0x5410b82e30732 0xc1b18d3b000e) (w 0x2647138ba9065a 0x8ea003c7bd028e 0x225c4a883b501de 0x1ef40a380071132))) (q (q (w 0x1ebc1fa87ec800f 0x389c44f89591e3a 0x15ec35340158132 0x14c44685db12be) (w 0xb600480991c4e 0x29bc0298ae91119 0xb435a870b0f16 0x389c49582b3056a)) (q (w 0x18ac00487bd0132 0x1c00a86c91a3e 0x1e004867b0132 0x30a476683f10009) (w 0xad40688045051e 0x22dc49585db0566 0x35c00388b31156 0x2645d487bd1c4e)))))))) (q (q (q (q (q (q (w 0x16004867b065a 0x8c35486b50335 0xa3c1c88c2905c6 0xacc15a80450472) (w 0x24ac0a380d701a2 0x1e2ed81930322 0x5614882930065 0x134367805718c5)) (q (w 0x3fc17182f90d52 0xf241e5839312ae 0x21fc2ed8007002a 0x21f443c88031106) (w 0x19ec0098059000a 0x1600c80090036 0x227c4958a290001 0x1cc401e40019c4e))) (q (q (w 0x24ac1598a3303e2 0xfc4274401b9c4e 0x179c2f283990bfa 0x451483cf0036) (w 0x2ea43de8e2701ae 0x18c4004832d0132 0x6440ac801a8003 0x6e017803f1452)) (q (w 0x2724017803f0096 0x443e88791006 0x636e80090c62 0x227c45780211255) (w 0x1ef406b80991c4e 0x176c02340219752 0x6e3588e270036 0x318c06881f909d1)))) (q (q (q (w 0x179c2f288a30732 0x1ac451480210036 0x2ea43de8e2701ae 0xfc02540218132) (w 0x200c4e4801b005e 0x4010887d10f2 0x2400c80050dba 0x229a000c013065a)) (q (w 0x162f385e90772 0x22a010c1150199 0x2244648802f007e 0x114c25540238126) (w 0x5e00b8774805b 0x8e40e884c30801 0x2468883930712 0x5c44d403389da))) (q (q (w 0x265401680fd0066 0x7c02740178a16 0x225c44d8899129e 0xec01b401f800a) (w 0x6f405f87ce806f 0xee3d78eaf06c2 0xd645b85db0069 0x22c445a8015000d)) (q (w 0xdc1c983c91a22 0x3a0a01bc3e90dba 0x6f403980bf0092 0x360b0800d0012) (w 0x8604980210051 0x1664010800d0065 0xe4c01d80351d3a 0x344415d807f0046))))) (q (q (q (q (w 0xdc4ac804f11e2 0x18ac1f480fd003e 0x3600480170d92 0x223c1e889b11171) (w 0x18ac00f8037001a 0x241f480fd0d92 0x4c0008019002e 0x3600980010a16)) (q (w 0x24aa00bc81f0085 0x46c04581910072 0x7e514802f022a 0x201a00bc0171121) (w 0x860e581cd1e8e 0x1ed478484df0fa9 0x30e2014c4d51122 0x2772019c88512a2))) (q (q (w 0x13541db8317017a 0x7440b780030066 0x243c4cf86630876 0x1b24031802d0012) (w 0x22c00d4033932a 0x225c44280358236 0x34c0018021005e 0x18ac196820d002e)) (q (w 0x222c011801a806f 0x6c01a801e8037 0xa4358802f007e 0xcc01b802112b2) (w 0xb436480630c56 0x2654006832d0012 0x6e00980010032 0x5417188330711)))) (q (q (q (w 0x45c0038a1b0572 0x202c44b8899110a 0x18ac33d86dd0006 0x26c4442400780c6) (w 0x1c00b8003129e 0xe32003c62b00c6 0x16c415c84490d86 0x272c1418a7b0cee)) (q (w 0x2e7c6ce869507ae 0x135453b8b9b0822 0x6c0188063000e 0x4c004800d0032) (w 0x270c47c40018002 0x23e42568490800f 0x26429a84450a86 0x207c27a878909ee))) (q (q (w 0xeaa006c8b91106 0xb9c0f7829904d2 0x342415d8c750027 0x24cc44d8d1700ce) (w 0x6ac08286dd06fa 0xa3400283e9033a 0x13dc0ac8006802b 0x31c35885430f26)) (q (w 0xfa4007802716a6 0x4d429f8015001a 0xa34082811d000a 0x123c2c48f0c800f) (w 0x105c1f7839f0b02 0x26427a84f70a6a 0x2400283e9032e 0xa3408e81350a7e)))))) (q (q (q (q (q (w 0x7bc28682da802f 0x270c36b854305ce 0x22044e483371a12 0x1c00b8e43156e) (w 0x1429f8015001a 0x41408e813507d2 0x242fa8001051a 0x12442338580800b)) (q (w 0x150c1f788f91586 0x5540ac85350c56 0x24840ca84f50f12 0x2400283670132) (w 0xa34082811d001e 0x390c68440058002 0x4740ca809919d6 0x24000828d020a))) (q (q (w 0x1b1c0028011028e 0x2e741b88598800b 0x1e000819d166e 0x18ac0bc805316a5) (w 0x1f3a006c00f051a 0x1094088811b0442 0x56007828d0c56 0x18ac2f880530f85)) (q (w 0x340038015001e 0x14004828d07d2 0x28c44140158002 0x1d1443e81851392) (w 0x3400a8f051102 0x3c0cb83e90c56 0x240028001051a 0x389c156800c802b)))) (q (q (q (w 0xfb404c8e3d0952 0x1400a804106ce 0x16000828d0012 0x6542c3807f0049) (w 0x31d40c48012801b 0xd4c00680671a12 0x15241f4862b0576 0x9c3c483e51db2)) (q (w 0x13d461e8167001e 0x4e1468105023a 0x270c173890d124d 0x150c35889850576) (w 0x1e2400984170a92 0x121c082811d004e 0xfa427a88fd015e 0x3c14682230c56))) (q (q (w 0x1400080090d8e 0x65c08581348027 0x141468105023a 0x1b1c00980070002) (w 0x14d41f2800c8027 0x1424230809a802b 0x1c5461c84170b7e 0x4745d581470a6a)) (q (w 0x4c31581050022 0x414684f5001e 0x12240ef825c8023 0x27c24284a900e6) (w 0x5bc001821107be 0x2436e8011040a 0x23f40098005032e 0x460008c3d02ce))))) (q (q (q (q (w 0x147435880a111c5 0x88c30b8011135e 0xfa4007862b02f2 0x24000828d0026) (w 0x2c8c2c48adc8023 0xa340cb836b0a7e 0x14008800700a2 0x7d413d40078002)) (q (w 0x34684815902aa 0xf9420b843f06a6 0x121c00780270f12 0xa34082811d09ea) (w 0x400285f50012 0x13d400a40098d8e 0x414015811d028e 0x40048005051a))) (q (q (w 0x4dc6e2400d800e 0xeb409080f519e6 0x120c277820d09da 0xc24289951d0e) (w 0xb8c00589ae8023 0x2dc44a78a1b1362 0x81400184850022 0x29cc0048041001a)) (q (w 0x14146800f187a 0xe0008007046a 0x109c4f484f50735 0x24442e985730b12) (w 0x8d426c8003003a 0x4146800f032e 0x5000e 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h31 h32 h45 h55 h57 h59 h60 h61 h79 h95 h96 h97 h109 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2500204 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3991,(R u1 Z8 1),(R u1 Z8 1)⟩,Z941,Z1780,(R (R (R Z2619 u55 55) u59 59) u179 179)⟩,⟨⟨(R u15 Z302 15),Z4110,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u82 Z1114 82),(R u98 Z1949 98),Z2875⟩,⟨Z497,(R Z1286 u121 121),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3319⟩,⟨Z721,Z1479,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3799⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4016,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z985 18),(R u34 Z1814 34),Z2670⟩,⟨⟨Z332,Z4142,Z332,Z332⟩,Z1158,(R Z2007 u119 119),(R u57 Z2921 57)⟩,⟨Z541,(R u82 Z1328 82),(R u98 Z2160 98),Z3491⟩,⟨(R u15 Z782 15),(R u32 Z1512 32),Z2344,Z3902⟩⟩,⟨⟨⟨Z174,Z4039,Z174,Z174⟩,Z1037,(R u45 Z1860 45),(R (R Z2747 u119 119) u125 125)⟩,⟨Z395,(R u32 Z1197 32),Z2031,(R (R Z3013 u121 121) u124 124)⟩,⟨Z615,Z1381,Z2224,Z3561⟩,⟨(R (R Z824 u79 79) u96 96),(R u32 Z1620 32),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3924⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4061,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1072,(R u34 Z1910 34),Z2779⟩,⟨(R u1 Z426 1),(R Z1234 u96 96),Z2054,Z3195⟩,⟨Z652,(R u60 (R u32 Z1413 32) 60),Z2250,Z3691⟩,⟨(R u82 Z907 82),(R u98 Z1742 98),(R (R Z2539 u97 97) u121 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,Z1791,(R u123 Z2629 123)⟩,⟨⟨(R u15 Z309 15),Z4117,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u82 Z1121 82),Z1962,(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨Z512,(R u18 Z1297 18),(R u34 Z2128 34),Z3327⟩,⟨(R u15 Z726 15),(R (R Z1495 u95 95) u125 125),Z2329,Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4022,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1000 82),(R u98 Z1828 98),(R Z2694 u124 124)⟩,⟨⟨Z345,Z4146,Z345,Z345⟩,(R (R Z1177 u95 95) u119 119),Z2011,(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185)⟩,⟨Z548,(R u82 Z1334 82),Z2170,Z3498⟩,⟨(R u15 Z786 15),(R u32 Z1516 32),Z2367,Z3909⟩⟩,⟨⟨⟨Z185,Z4044,Z185,Z185⟩,Z1044,(R u45 Z1872 45),(R (R Z2752 u119 119) u125 125)⟩,⟨Z401,Z1205,Z2039,(R u127 (R u123 Z3063 123) 127)⟩,⟨(R u15 Z619 15),(R Z1388 u95 95),(R u60 Z2229 60),Z3633⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2472,Z3931⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4085,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),(R u34 Z1917 34),Z2787⟩,⟨(R u65 Z446 65),Z1241,Z2058,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R Z694 u142 142),(R (R Z1443 u96 96) u124 124),Z2258,Z3732⟩,⟨(R u82 Z914 82),Z1752,(R u34 (R u18 Z2560 18) 34),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,Z966,(R Z1796 u97 97),(R u123 Z2640 123)⟩,⟨⟨Z316,Z4123,Z316,Z316⟩,Z1132,(R (R (R Z1983 u47 47) u55 55) u167 167),Z2901⟩,⟨(R u15 Z519 15),(R u18 Z1305 18),(R u34 Z2137 34),Z3384⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R Z1499 u95 95) u125 125),(R u45 Z2333 45),Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4027,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1010 82),(R u98 Z1838 98),Z2700⟩,⟨⟨Z363,Z4154,Z363,Z363⟩,Z1182,Z2017,(R u60 (R u57 Z2966 57) 60)⟩,⟨(R Z590 u140 140),Z1344,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3517⟩,⟨(R u32 Z793 32),Z1534,Z2371,Z3913⟩⟩,⟨⟨⟨Z194,Z4051,Z194,Z194⟩,Z1053,Z1888,Z2757⟩,⟨Z405,Z1215,Z2043,(R u60 Z3087 60)⟩,⟨(R u45 Z628 45),(R u32 Z1400 32),(R u60 Z2235 60),Z3641⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1668 1) 34),(R (R Z2484 u111 111) u128 128),Z3935⟩⟩,⟨⟨⟨Z244,Z4095,Z244,Z244⟩,(R u18 Z1089 18),(R u98 Z1932 98),Z2799⟩,⟨Z455,(R u57 Z1248 57),(R u57 (R u45 Z2070 45) 57),(R (R Z3224 u125 125) u128 128)⟩,⟨Z703,Z1453,(R Z2272 u124 124),Z3765⟩,⟨Z924,Z1765,(R u98 (R u82 Z2586 82) 98),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4008,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z972 18),(R u34 Z1802 34),(R u60 Z2655 60)⟩,⟨⟨(R u15 Z320 15),Z4136,(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z1991,(R (R Z2909 u119 119) u128 128)⟩,⟨(R u15 Z529 15),(R u82 Z1319 82),(R u98 Z2152 98),Z3427⟩,⟨(R u15 Z778 15),(R u32 Z1503 32),(R u45 Z2339 45),Z3898⟩⟩,⟨⟨⟨Z139,Z4033,Z139,Z139⟩,Z1023,Z1850,(R (R (R Z2722 u55 55) u61 61) u181 181)⟩,⟨⟨Z382,Z4164,Z382,Z382⟩,(R u32 Z1190 32),Z2025,(R u60 Z2977 60)⟩,⟨Z610,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u123 Z2210 123),Z3546⟩,⟨Z814,Z1546,(R Z2380 u109 109),Z3920⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4057,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1064,(R (R Z1903 u97 97) u109 109),Z2767⟩,⟨(R u1 Z420 1),(R Z1229 u96 96),Z2047,(R (R (R u60 (R Z3094 u59 59) 60) u64 64) u188 188)⟩,⟨(R u45 (R u15 Z633 15) 45),(R u32 Z1406 32),Z2241,Z3661⟩,⟨(R u82 Z901 82),(R u98 Z1736 98),Z2488,Z3942⟩⟩,⟨⟨⟨Z288,Z4106,Z288,Z288⟩,(R u82 Z1107 82),(R u98 Z1942 98),Z2805⟩,⟨Z489,Z1262,(R u57 Z2080 57),(R Z3228 u125 125)⟩,⟨Z715,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u45 Z2281 45),Z3774⟩,⟨Z936,Z1770,Z2598,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3993,(R u1 Z14 1),(R u1 Z14 1)⟩,Z948,Z1781,(R (R (R Z2620 u55 55) u59 59) u179 179)⟩,⟨⟨(R u15 Z305 15),Z4113,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u82 Z1115 82),(R u98 Z1950 98),Z2878⟩,⟨Z498,Z1288,Z2117,Z3321⟩,⟨Z722,Z1481,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3800⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4017,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z997 82),(R Z1824 u164 164),Z2679⟩,⟨⟨Z333,Z4143,Z333,Z333⟩,Z1161,(R (R Z2008 u111 111) u119 119),(R u57 Z2922 57)⟩,⟨Z542,(R u82 Z1329 82),(R u98 Z2161 98),Z3493⟩,⟨(R u32 (R u15 Z783 15) 32),(R u32 Z1513 32),Z2345,Z3904⟩⟩,⟨⟨⟨Z175,Z4041,Z175,Z175⟩,Z1038,(R u45 Z1866 45),(R (R Z2748 u119 119) u125 125)⟩,⟨Z396,(R u32 Z1199 32),Z2032,(R (R Z3015 u121 121) u124 124)⟩,⟨Z616,(R u123 Z1382 123),(R u60 Z2226 60),Z3602⟩,⟨(R (R Z827 u79 79) u96 96),(R u32 Z1623 32),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3926⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4064,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1074,(R u34 Z1911 34),Z2781⟩,⟨(R u65 Z437 65),Z1235,Z2055,Z3197⟩,⟨(R (R Z666 u79 79) u109 109),Z1423,Z2253,Z3692⟩,⟨(R u82 Z909 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2541,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,Z960,(R Z1793 u97 97),Z2630⟩,⟨⟨Z310,Z4118,Z310,Z310⟩,Z1126,Z1971,(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨(R u15 Z513 15),(R u18 Z1299 18),(R u34 Z2131 34),Z3328⟩,⟨(R u15 Z729 15),(R (R Z1496 u95 95) u125 125),(R u45 Z2330 45),Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4023,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1007 82),(R u98 Z1829 98),(R Z2695 u124 124)⟩,⟨⟨(R Z347 u79 79),Z4151,(R Z347 u79 79),(R Z347 u79 79)⟩,(R (R Z1179 u95 95) u119 119),Z2013,(R (R (R (R u57 Z2935 57) u59 59) u61 61) u185 185)⟩,⟨(R Z564 u79 79),Z1337,Z2174,Z3500⟩,⟨(R u32 (R u15 Z787 15) 32),Z1525,Z2368,Z3910⟩⟩,⟨⟨⟨Z186,Z4045,Z186,Z186⟩,Z1046,Z1875,Z2753⟩,⟨Z402,Z1211,Z2040,(R (R u123 (R Z3068 u121 121) 123) u124 124)⟩,⟨(R u15 Z620 15),Z1394,Z2230,Z3635⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2474,Z3932⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4088,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),(R u34 Z1918 34),Z2788⟩,⟨(R u65 Z449 65),(R u57 Z1242 57),Z2060,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R Z695 u142 142),(R (R Z1445 u96 96) u124 124),Z2262,Z3742⟩,⟨(R u82 (R Z916 u66 66) 82),Z1754,(R u34 (R u18 Z2561 18) 34),Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4005,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z967,Z1799,(R Z2643 u119 119)⟩,⟨⟨(R u15 Z317 15),Z4133,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1135,(R (R (R Z1984 u47 47) u55 55) u167 167),Z2904⟩,⟨(R u15 Z524 15),(R u18 Z1306 18),(R u98 Z2145 98),Z3385⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z1500,(R u45 Z2335 45),Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1011 82),(R u98 Z1839 98),Z2706⟩,⟨⟨(R Z376 u136 136),Z4157,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u32 Z1184 32),Z2019,(R u60 (R u57 Z2968 57) 60)⟩,⟨Z593,Z1349,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3521⟩,⟨(R u32 Z794 32),Z1535,Z2374,Z3914⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4053,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1057,Z1894,Z2761⟩,⟨Z406,Z1218,Z2044,(R u60 Z3091 60)⟩,⟨(R u15 Z630 15),(R u60 (R u32 Z1401 32) 60),Z2236,Z3642⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1669 1) 34),(R (R Z2485 u111 111) u128 128),Z3936⟩⟩,⟨⟨⟨Z275,Z4101,Z275,Z275⟩,(R u18 Z1094 18),(R u98 Z1936 98),Z2800⟩,⟨Z469,(R u57 Z1251 57),(R u57 Z2074 57),(R (R Z3225 u125 125) u128 128)⟩,⟨Z704,Z1455,(R Z2273 u124 124),Z3769⟩,⟨Z926,Z1766,(R u98 (R u82 Z2587 82) 98),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4009,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),(R u34 Z1810 34),(R u60 Z2656 60)⟩,⟨⟨Z323,Z4137,Z323,Z323⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z1997,(R (R Z2910 u119 119) u128 128)⟩,⟨(R u15 Z530 15),(R u82 Z1322 82),(R u98 Z2154 98),Z3428⟩,⟨(R u15 Z779 15),(R u32 Z1504 32),Z2341,Z3899⟩⟩,⟨⟨⟨Z159,Z4034,Z159,Z159⟩,Z1025,Z1852,(R (R (R Z2724 u55 55) u61 61) u181 181)⟩,⟨Z383,(R u32 Z1191 32),Z2026,(R u60 Z2981 60)⟩,⟨Z612,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u123 Z2216 123),Z3553⟩,⟨Z816,(R Z1552 u96 96),Z2435,Z3921⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4058,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1065,(R (R Z1904 u97 97) u109 109),Z2768⟩,⟨(R u1 Z421 1),(R Z1230 u96 96),Z2051,(R (R (R u60 (R Z3096 u59 59) 60) u64 64) u188 188)⟩,⟨(R u45 (R u15 Z634 15) 45),(R u60 (R u32 Z1407 32) 60),(R u60 Z2242 60),Z3663⟩,⟨(R u82 Z902 82),(R u98 Z1737 98),(R u57 Z2499 57),Z3943⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4107,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1108 82),(R u98 Z1943 98),Z2859⟩,⟨Z491,Z1267,(R u57 (R u45 Z2083 45) 57),(R Z3229 u128 128)⟩,⟨Z718,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u45 Z2283 45),Z3793⟩,⟨Z937,Z1777,Z2610,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3994,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z949,Z1789,Z2624⟩,⟨⟨Z307,Z4115,Z307,Z307⟩,(R u82 Z1119 82),Z1955,(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨(R Z509 u66 66),(R u18 Z1290 18),(R u34 Z2119 34),Z3323⟩,⟨Z723,Z1490,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4018,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z998 82),(R u98 Z1826 98),Z2680⟩,⟨⟨Z336,Z4144,Z336,Z336⟩,Z1167,(R (R Z2009 u111 111) u119 119),(R u57 Z2932 57)⟩,⟨Z546,(R u82 Z1331 82),(R u98 Z2163 98),Z3495⟩,⟨(R u15 Z784 15),(R u32 Z1514 32),Z2349,Z3906⟩⟩,⟨⟨⟨Z176,Z4042,Z176,Z176⟩,Z1039,(R u45 Z1867 45),(R Z2749 u119 119)⟩,⟨Z399,(R u32 Z1200 32),Z2033,(R u127 (R u123 Z3061 123) 127)⟩,⟨Z617,(R u123 Z1383 123),Z2227,Z3613⟩,⟨Z830,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3928⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4079,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,(R u34 Z1912 34),Z2782⟩,⟨(R u65 Z440 65),Z1236,Z2056,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R (R Z670 u79 79) u109 109),Z1428,Z2254,Z3696⟩,⟨(R u82 Z910 82),Z1746,(R u34 (R u18 Z2551 18) 34),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4000,(R u65 Z28 65),(R u65 Z28 65)⟩,Z961,(R Z1794 u97 97),(R u123 Z2635 123)⟩,⟨⟨(R u15 Z314 15),Z4119,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1129,(R (R (R Z1979 u47 47) u55 55) u167 167),Z2897⟩,⟨(R u15 Z517 15),(R u18 Z1302 18),(R u34 Z2132 34),Z3359⟩,⟨(R u15 Z735 15),(R (R Z1497 u95 95) u125 125),(R u45 Z2331 45),Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4025,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1008 82),(R u98 Z1836 98),(R Z2697 u124 124)⟩,⟨⟨(R Z348 u79 79),Z4152,(R Z348 u79 79),(R Z348 u79 79)⟩,(R (R Z1180 u95 95) u119 119),Z2014,(R (R (R (R u57 Z2938 57) u59 59) u61 61) u185 185)⟩,⟨Z565,Z1341,Z2185,Z3505⟩,⟨(R u32 Z789 32),Z1532,Z2369,Z3911⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4046,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1048,Z1881,Z2755⟩,⟨Z403,Z1212,Z2041,(R u60 Z3085 60)⟩,⟨(R u15 Z621 15),(R u32 Z1395 32),(R u60 Z2231 60),Z3637⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1663 1) 34),Z2476,Z3933⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4091,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),(R u34 Z1922 34),Z2793⟩,⟨(R u65 Z450 65),(R u57 Z1245 57),Z2064,Z3220⟩,⟨Z701,Z1447,Z2267,Z3746⟩,⟨Z917,Z1763,(R u98 (R u82 Z2577 82) 98),Z3955⟩⟩⟩,⟨⟨⟨⟨Z88,Z4006,Z88,Z88⟩,Z970,(R u34 Z1800 34),Z2647⟩,⟨⟨(R u15 Z318 15),Z4134,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1141,Z1985,(R (R Z2906 u119 119) u128 128)⟩,⟨(R u15 Z525 15),(R Z1311 u154 154),(R u98 Z2148 98),Z3422⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u32 Z1501 32),(R u45 Z2336 45),Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4029,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1012 82),(R u98 Z1840 98),Z2719⟩,⟨⟨(R Z378 u136 136),Z4158,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u32 Z1187 32),Z2020,(R u60 (R u57 Z2969 57) 60)⟩,⟨Z594,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3524⟩,⟨(R u32 Z796 32),Z1536,Z2375,Z3917⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4054,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1058,(R (R Z1899 u97 97) u109 109),Z2762⟩,⟨(R u1 Z411 1),Z1224,Z2045,(R (R (R u60 (R Z3092 u59 59) 60) u64 64) u188 188)⟩,⟨(R u45 (R u15 Z631 15) 45),(R u60 Z1403 60),(R u60 Z2239 60),Z3644⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R Z1729 u2 2) 34),(R (R Z2486 u111 111) u128 128),Z3939⟩⟩,⟨⟨⟨Z277,Z4103,Z277,Z277⟩,(R u18 Z1095 18),(R u98 Z1937 98),Z2802⟩,⟨Z486,(R u57 Z1254 57),(R u57 (R u45 Z2076 45) 57),(R (R Z3226 u125 125) u128 128)⟩,⟨Z707,Z1464,(R Z2274 u124 124),Z3771⟩,⟨Z934,Z1768,Z2594,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4010,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z982 18),(R u34 Z1811 34),(R u60 Z2664 60)⟩,⟨⟨Z329,Z4140,Z329,Z329⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R Z2005 u111 111) u119 119),(R Z2911 u128 128)⟩,⟨(R u15 Z531 15),(R u82 Z1323 82),(R u98 Z2157 98),Z3488⟩,⟨(R u32 (R u15 Z780 15) 32),Z1509,Z2342,Z3900⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4036,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1027,(R u45 Z1854 45),(R (R (R Z2726 u55 55) u61 61) u181 181)⟩,⟨Z387,Z1192,Z2028,Z3010⟩,⟨Z613,(R u123 Z1371 123),(R Z2218 u111 111),Z3559⟩,⟨Z818,(R u32 Z1617 32),Z2446,Z3922⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4059,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1069,Z1905,Z2776⟩,⟨(R u1 Z423 1),(R Z1232 u96 96),Z2052,Z3177⟩,⟨(R u45 Z638 45),(R u32 Z1411 32),(R u60 Z2243 60),Z3670⟩,⟨(R u82 Z903 82),(R u98 Z1739 98),Z2511,Z3944⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4108,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1109 82),(R u98 Z1944 98),Z2871⟩,⟨Z492,Z1273,Z2094,Z3317⟩,⟨Z719,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u45 Z2285 45),Z3794⟩,⟨Z938,Z1778,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3995,(R u65 Z24 65),(R u65 Z24 65)⟩,Z950,Z1790,(R u123 Z2628 123)⟩,⟨⟨(R u15 Z308 15),Z4116,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u82 Z1120 82),Z1958,(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨(R Z510 u66 66),(R u18 Z1293 18),(R u34 Z2122 34),Z3325⟩,⟨(R u15 Z725 15),(R Z1494 u95 95),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z999 82),(R u98 Z1827 98),Z2692⟩,⟨⟨Z342,Z4145,Z342,Z342⟩,(R Z1176 u95 95),(R (R Z2010 u111 111) u119 119),(R (R (R (R u57 Z2933 57) u59 59) u61 61) u185 185)⟩,⟨Z547,(R u82 Z1332 82),Z2166,Z3496⟩,⟨(R u32 (R u15 Z785 15) 32),(R u32 Z1515 32),Z2355,Z3907⟩⟩,⟨⟨⟨Z184,Z4043,Z184,Z184⟩,Z1043,Z1868,(R (R Z2750 u119 119) u125 125)⟩,⟨Z400,(R u32 Z1202 32),Z2034,(R u127 (R u123 Z3062 123) 127)⟩,⟨Z618,(R u123 Z1387 123),Z2228,Z3632⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3929⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4081,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),(R u34 Z1916 34),Z2783⟩,⟨(R u65 Z443 65),(R u57 Z1239 57),Z2057,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z671,(R (R Z1442 u96 96) u124 124),Z2256,Z3726⟩,⟨(R u82 Z912 82),Z1751,(R u34 (R u18 Z2557 18) 34),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4002,(R u65 Z29 65),(R u65 Z29 65)⟩,Z962,(R Z1795 u97 97),Z2636⟩,⟨⟨(R u15 Z315 15),Z4120,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1130,(R (R (R Z1982 u47 47) u55 55) u167 167),Z2898⟩,⟨(R u15 Z518 15),(R u18 Z1303 18),(R u34 Z2134 34),Z3382⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R Z1498 u125 125),(R u45 Z2332 45),Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4026,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1009 82),(R u98 Z1837 98),(R Z2699 u124 124)⟩,⟨⟨Z353,Z4153,Z353,Z353⟩,(R (R Z1181 u95 95) u119 119),Z2016,Z2965⟩,⟨(R Z588 u140 140),Z1343,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3506⟩,⟨(R u32 Z791 32),Z1533,Z2370,Z3912⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4049,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1051,Z1882,Z2756⟩,⟨Z404,Z1214,Z2042,(R u60 Z3086 60)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u32 Z1399 32),(R u60 Z2233 60),Z3639⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1666 1) 34),(R (R Z2482 u111 111) u128 128),Z3934⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4093,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1088 18),(R u34 Z1924 34),Z2794⟩,⟨(R u65 Z452 65),Z1247,(R u57 Z2067 57),Z3223⟩,⟨Z702,Z1452,(R Z2270 u124 124),Z3756⟩,⟨Z922,Z1764,(R u98 (R u82 Z2583 82) 98),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4007,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z971 18),(R u34 Z1801 34),(R u60 Z2652 60)⟩,⟨⟨Z319,Z4135,Z319,Z319⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z1988,(R (R Z2907 u119 119) u128 128)⟩,⟨Z528,(R u82 Z1316 82),(R u98 Z2151 98),Z3424⟩,⟨Z777,(R u32 Z1502 32),(R u45 Z2337 45),Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4030,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1021,(R u98 Z1841 98),(R (R (R Z2721 u55 55) u61 61) u181 181)⟩,⟨⟨Z380,Z4161,Z380,Z380⟩,Z1189,Z2021,(R u57 Z2971 57)⟩,⟨Z606,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u123 Z2204 123),Z3525⟩,⟨(R u32 Z797 32),Z1545,(R Z2377 u109 109),Z3918⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4056,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1063,(R (R Z1900 u97 97) u109 109),Z2763⟩,⟨(R u1 Z417 1),Z1227,Z2046,(R (R (R u60 (R Z3093 u59 59) 60) u64 64) u188 188)⟩,⟨(R u15 Z632 15),(R u60 Z1404 60),(R u60 Z2240 60),Z3651⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),(R Z2487 u128 128),Z3941⟩⟩,⟨⟨⟨Z287,Z4105,Z287,Z287⟩,(R u82 Z1103 82),(R u98 Z1938 98),Z2804⟩,⟨Z488,Z1256,(R u45 Z2077 45),(R (R Z3227 u125 125) u128 128)⟩,⟨Z713,(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2275 u124 124),Z3773⟩,⟨Z935,Z1769,Z2597,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4015,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),(R u34 Z1813 34),(R u60 Z2665 60)⟩,⟨⟨Z330,Z4141,Z330,Z330⟩,Z1156,(R Z2006 u111 111),(R u57 Z2920 57)⟩,⟨Z536,(R u82 Z1325 82),(R u98 Z2158 98),Z3489⟩,⟨(R u15 Z781 15),Z1510,Z2343,Z3901⟩⟩,⟨⟨⟨Z172,Z4038,Z172,Z172⟩,Z1032,Z1855,Z2736⟩,⟨Z392,(R u32 Z1196 32),Z2029,(R (R Z3012 u121 121) u124 124)⟩,⟨Z614,(R u123 Z1376 123),Z2223,Z3560⟩,⟨Z821,(R u32 Z1618 32),Z2448,Z3923⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4060,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1070,(R u34 Z1906 34),Z2778⟩,⟨(R u1 Z424 1),(R Z1233 u96 96),Z2053,Z3194⟩,⟨Z650,(R u60 (R u32 Z1412 32) 60),Z2245,Z3690⟩,⟨(R u82 Z906 82),(R u98 Z1740 98),(R (R Z2538 u97 97) u121 121),Z3945⟩⟩,⟨⟨⟨Z300,Z4109,Z300,Z300⟩,(R u82 Z1113 82),(R u98 Z1948 98),Z2872⟩,⟨Z495,(R Z1285 u121 121),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3318⟩,⟨Z720,Z1478,(R u45 Z2294 45),Z3797⟩,⟨Z940,Z1779,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
