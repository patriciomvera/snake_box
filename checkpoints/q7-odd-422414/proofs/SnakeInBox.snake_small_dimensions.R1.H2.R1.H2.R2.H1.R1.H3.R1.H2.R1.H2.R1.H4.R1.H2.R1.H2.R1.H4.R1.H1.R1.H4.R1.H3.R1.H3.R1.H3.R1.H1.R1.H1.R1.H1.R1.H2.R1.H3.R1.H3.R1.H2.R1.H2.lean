import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2521674 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138548935098396) (lf 90119) (lf 90119)) (lf 8633859947400709554314) (lf 936862535504150670) (lf 132506722107568)) (node (node (lf 9731956871) (lf 15033172035) (lf 9731956871) (lf 9731956871)) (lf 102816485367955) (lf 16443416725) (lf 3457297)) (node (lf 118209782145171) (lf 103366643826858) (lf 123709890928797) (lf 3408207)) (node (lf 1482921) (lf 1035945575865450695) (lf 132506789404873) (lf 3539321))) (node (node (node (lf 4765048839) (lf 1335397) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 53331750363153) (lf 8389566517)) (node (node (lf 10035244958226898321416) (lf 123159664394326) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 16443187381) (lf 5973401685) (lf 3326245)) (node (lf 50031738707979) (lf 103916399665309) (lf 53332555800657) (lf 3473755)) (node (lf 88859811120682653817520134) (lf 15638012103) (lf 130307900334251) (lf 85771570872336))) (node (node (node (lf 756688309946753158) (lf 11677769774) (lf 756688309946753158) (lf 756688309946753158)) (lf 96218677297294) (lf 132506252353737) (lf 206715166064696)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 1515577) (lf 123709622509721) (lf 3359031)) (node (lf 14832345243) (lf 175925887434800) (lf 827491) (lf 3457383)) (node (lf 7046897705) (lf 58829979607051) (lf 68727060930605) (lf 85772107743256))) (node (node (node (lf 13624500363) (lf 131953610063926) (lf 13624500363) (lf 13624500363)) (lf 132503030849705) (lf 14228807826) (lf 3187075)) (node (node (lf 30238247673875) (lf 138554169589866) (lf 30238247673875) (lf 30238247673875)) (lf 101717040857256) (lf 12765570287405265141786) (lf 3473729)) (node (lf 123155772539024) (lf 56630151028807) (lf 15638257891) (lf 3408241)) (node (lf 58827831894059) (lf 15906480331) (lf 1974385) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 12215148598) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 1712209) (lf 7852417075)) (node (node (lf 13892722831) (lf 16107044931) (lf 13892722831) (lf 13892722831)) (lf 1482805) (lf 12617996333166656897094) (lf 3293463)) (node (lf 7896026202252887867526) (lf 1548349) (lf 139103053717661) (lf 3244369)) (node (lf 1876149) (lf 1646665) (lf 1080992019110461640) (lf 3391869))) (node (node (node (lf 11208351879) (lf 15704809578) (lf 11208351879) (lf 11208351879)) (lf 1360113478899417126) (lf 123709085573325) (lf 138554908639412)) (node (node (lf 10035389090457605750792) (lf 128657222615126) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 31339772796967) (lf 5973401673) (lf 3162411)) (node (lf 102814874558611) (lf 139100906021021) (lf 1585320401457315920) (lf 3318163)) (node (lf 100616656707719) (lf 14027399305) (lf 129758144512170) (lf 100065222246416))) (node (node (node (lf 1812062219) (lf 131953073193006) (lf 1812062219) (lf 1812062219)) (lf 3288719377) (lf 8265082710607389065360) (lf 1711436585663037500)) (node (node (lf 14161436819) (lf 15435874405) (lf 14161436819) (lf 14161436819)) (lf 466999) (lf 977398781112287384) (lf 3522871)) (node (lf 1237135) (lf 811075) (lf 1876195) (lf 3342697)) (node (lf 12416589993) (lf 128656552321162) (lf 110016824881924623227781164) (lf 100065759117336))) (node (node (node (lf 918828892453707914) (lf 117660227125306) (lf 918828892453707914) (lf 918828892453707914)) (lf 1080961228892078224) (lf 6241820755) (lf 3293443)) (node (lf 10256777027746147745798) (lf 1531963) (lf 68725987057755) (lf 3178821)) (node (lf 417827) (lf 56630151012359) (lf 15504007367) (lf 3506545)) (node (lf 90068884478223274941366282) (lf 1695823) (lf 62129454063665) (lf 100066027552796)))) (node (node (node (node (lf 89070240874630) (lf 13825761358) (lf 89070240874630) (lf 89070240874630)) (lf 7315365933) (lf 44535523123217) (lf 203417436438578)) (node (node (lf 113811198697611) (lf 123159127523406) (lf 113811198697611) (lf 113811198697611)) (lf 3825639445) (lf 12617996332616565440534) (lf 3391773)) (node (lf 10330573028832560988168) (lf 8389107771) (lf 6510338139) (lf 3342675)) (node (lf 56628003282983) (lf 5973352521) (lf 1925227) (lf 3359103))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (lf 97318524510375) (lf 132505178595529) (lf 1761463)) (node (node (lf 14027202705) (lf 827482) (lf 14027202705) (lf 14027202705)) (lf 1396146674501730326) (lf 5973385241) (lf 3359023)) (node (lf 837755303000948874) (lf 1135011022429913244) (lf 15101272273) (lf 3490145)) (node (lf 8486322024707362447522) (lf 1663051) (lf 1941613) (lf 117657408552976))) (node (node (node (lf 5033385995) (lf 113261912113206) (lf 5033385995) (lf 5033385995)) (lf 7583703085) (lf 5839167571) (lf 139104597410012)) (node (node (lf 46732801122323) (lf 16107044965) (lf 46732801122323) (lf 46732801122323)) (lf 466997) (lf 51133398278219) (lf 3473723)) (node (lf 1843357) (lf 1745097) (lf 1892455) (lf 3457387)) (node (lf 15637749897) (lf 7315497035) (lf 139104127639757) (lf 117657945423896))) (node (node (node (lf 43431850270727) (lf 15369453626) (lf 43431850270727) (lf 43431850270727)) (lf 3959857203) (lf 7852499029) (lf 3449251)) (node (lf 10268893319) (lf 1414163272303001626) (lf 68725718605853) (lf 3293509)) (node (lf 1466531) (lf 98531217821732469624815622) (lf 1044962122311188646) (lf 3424627)) (node (lf 102815948431499) (lf 12322848423588720623630) (lf 1657386792259289136) (lf 117658213859356)))) (node (node (node (node (lf 2617368583) (lf 1335386) (lf 2617368583) (lf 2617368583)) (lf 12684992683) (lf 62128917192781) (lf 958549)) (node (node (lf 13892968591) (lf 128656685744206) (lf 13892968591) (lf 13892968591)) (lf 12685058227) (lf 14430036119) (lf 3195173)) (node (lf 32437539397643) (lf 4094009373) (lf 6376087631) (lf 3490135)) (node (lf 56628003266567) (lf 7047028745) (lf 1630362445917470762) (lf 3473791))) (node (node (node (lf 40133852274697) (lf 113261375242286) (lf 40133852274697) (lf 40133852274697)) (lf 792729753094504590) (lf 132505178595473) (lf 7047159865)) (node (node (lf 3422740499) (lf 16107044954) (lf 3422740499) (lf 3422740499)) (lf 12282388647) (lf 5973286937) (lf 3522863)) (node (lf 10478020865789331144716) (lf 175925887434800) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 3288670247) (lf 58829040082955) (lf 68726792478797) (lf 126453501706256))) (node (node (node (lf 11476787339) (lf 12214640694) (lf 11476787339) (lf 11476787339)) (lf 91882494582086001678942224) (lf 6107586579) (lf 1139544861982818492)) (node (node (lf 117108525670547) (lf 128658296356966) (lf 117108525670547) (lf 117108525670547)) (lf 466969) (lf 12765570287955625001034) (lf 3350935)) (node (lf 10537345169) (lf 1876181) (lf 1612345848116297798) (lf 3309933)) (node (lf 25841543503883) (lf 5436448781) (lf 139104127393965) (lf 15369175064))) (node (node (node (lf 9961593089371192508422) (lf 138550948364346) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 3959840787) (lf 14832836821) (lf 3383707)) (node (lf 118207768879239) (lf 103916399648923) (lf 53332555702301) (lf 3260743)) (node (lf 1384611) (lf 118210990497927) (lf 7047274537) (lf 3375481)) (node (lf 129204361715851) (lf 114912858300559) (lf 132506789224625) (lf 15369207836))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11677319203) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913990596238000266) (lf 114363102478478) (lf 1085497268139327664)) (node (node (lf 96216999387271) (lf 1876035) (lf 96216999387271) (lf 96216999387271)) (lf 102816619585683) (lf 9003002018649834406036) (lf 3522833)) (node (lf 12282159239) (lf 103366643826842) (lf 139103322218701) (lf 3457359)) (node (lf 1876137) (lf 963883583378350214) (lf 132506789404841) (lf 3187075))) (node (node (node (lf 11208302727) (lf 15435874339) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 62127843385361) (lf 7852433461)) (node (node (lf 10035389073414974177288) (lf 14362124374) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 16443220149) (lf 53332287348809) (lf 3162407)) (node (lf 10537361555) (lf 139100906021045) (lf 12986944728738600517712) (lf 3490139)) (node (lf 100617059377319) (lf 13490512009) (lf 130307900137643) (lf 9663963152))) (node (node (node (lf 900812294115631238) (lf 15369355310) (lf 900812294115631238) (lf 900812294115631238)) (lf 1450033) (lf 123709085524113) (lf 2072701)) (node (node (lf 12013723795) (lf 128657893703776) (lf 12013723795) (lf 12013723795)) (lf 3825655861) (lf 119311441666201) (lf 3408183)) (node (lf 8117414155484147122316) (lf 581699) (lf 860261) (lf 3178857)) (node (lf 11879653543) (lf 129206509478091) (lf 62129722466349) (lf 10200834072))) (node (node (node (lf 15944059559947) (lf 138550679928886) (lf 15944059559947) (lf 15944059559947)) (lf 132503030849681) (lf 14363025554) (lf 3195139)) (node (node (lf 30238247673863) (lf 138554572243056) (lf 30238247673863) (lf 30238247673863)) (lf 101717040857240) (lf 1810525) (lf 3506497)) (node (lf 1335331) (lf 56630687899719) (lf 128108608643239) (lf 3441009)) (node (lf 58827026554891) (lf 14832771277) (lf 62129722695761) (lf 10469269532)))) (node (node (node (node (lf 1204363) (lf 12482723875) (lf 1204363) (lf 1204363)) (lf 4094042157) (lf 53331750412365) (lf 6644457523)) (node (node (lf 113811198713999) (lf 16912449603) (lf 113811198713999) (lf 113811198713999)) (lf 3825639475) (lf 12617996333166656897046) (lf 3424537)) (node (lf 1253401) (lf 4094124085) (lf 139103053652125) (lf 3162451)) (node (lf 1026919682631073954) (lf 5436416071) (lf 1080992019110461608) (lf 3416479))) (node (node (node (lf 13355835527) (lf 16107044899) (lf 13355835527) (lf 13355835527)) (lf 1360113478899417102) (lf 132505178595533) (lf 134705476960436)) (node (node (lf 10035389090457605734408) (lf 131955757547606) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 31339772796951) (lf 5973401625) (lf 3244331)) (node (lf 102814874558603) (lf 139100905971869) (lf 1585320401323098192) (lf 3375457)) (node (lf 100617059360903) (lf 15638143177) (lf 1062978719843958954) (lf 102264245534736))) (node (node (node (lf 2885804043) (lf 138550143057966) (lf 2885804043) (lf 2885804043)) (lf 7583703087) (lf 8855378520966094717072) (lf 1711436585662906428)) (node (node (lf 7748434236364146507923) (lf 15436914790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825655849) (lf 52233044189267) (lf 3359035)) (node (lf 10335993998) (lf 630857) (lf 1908965) (lf 3359083)) (node (lf 11879653513) (lf 1679437) (lf 139104396091627) (lf 102264782405656))) (node (node (node (lf 1171471) (lf 12482986042) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 7852433491) (lf 3326211)) (node (lf 10268893331) (lf 33539064487979) (lf 53332555816989) (lf 3195205)) (node (lf 811043) (lf 56630687883271) (lf 15504007335) (lf 3539313)) (node (lf 102816082665643) (lf 44535523139655) (lf 1657386792527921232) (lf 102265050841116)))) (node (node (node (node (lf 1105927) (lf 14362001443) (lf 1105927) (lf 1105927)) (lf 7315234829) (lf 62128917192783) (lf 203416228479026)) (node (node (lf 11745222791) (lf 13825253454) (lf 11745222791) (lf 11745222791)) (lf 7852204085) (lf 14564384967) (lf 3490077)) (node (lf 7969822186296669536392) (lf 68723570860061) (lf 6510338135) (lf 3359063)) (node (lf 56628540153895) (lf 7047094345) (lf 59930565173323) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 100067235512366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510351) (lf 114912858284177) (lf 15436791990)) (node (node (lf 7674638247921714299016) (lf 1876058) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396146124410372118) (lf 6510288969) (lf 3408175)) (node (lf 1286173) (lf 1135011022429847708) (lf 123709823844560) (lf 3514795)) (node (lf 8486285992611741450374) (lf 50033081294923) (lf 68727060930667) (lf 9664413712))) (node (node (node (lf 5033517067) (lf 117659958689846) (lf 5033517067) (lf 5033517067)) (lf 3288670225) (lf 6107603027) (lf 139104597409980)) (node (node (lf 29139004497941) (lf 16108003440) (lf 29139004497941) (lf 29139004497941)) (lf 3825639449) (lf 51133398212635) (lf 3506491)) (node (lf 1253521) (lf 1876169) (lf 57731273482311) (lf 3506539)) (node (lf 8560118009301034123400) (lf 5167996941) (lf 139104127639725) (lf 10201284632))) (node (node (node (lf 43433863553039) (lf 126456320278586) (lf 43433863553039) (lf 43433863553039)) (lf 3557187603) (lf 14832804051) (lf 3482023)) (node (lf 12282175639) (lf 1414163272302936090) (lf 68725987057749) (lf 3342661)) (node (lf 1859747) (lf 118211393167559) (lf 1908841) (lf 3506547)) (node (lf 129205167038635) (lf 12322848423588720590862) (lf 132507057856721) (lf 10469720092)))) (node (node (node (node (lf 4764852231) (lf 15033172003) (lf 4764852231) (lf 4764852231)) (lf 15906218155) (lf 53331750395921) (lf 958517)) (node (node (lf 7600842263877932630150) (lf 131955220676686) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12148170901) (lf 972895731106496662) (lf 3227941)) (node (lf 50029725442059) (lf 8389107757) (lf 6376054863) (lf 3539287)) (node (lf 56628540137479) (lf 99135754527527676485877768) (lf 1630362445917274154) (lf 3506559))) (node (node (node (lf 9740205152083657170950) (lf 117659421818926) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 96768768688294) (lf 132506252353741) (lf 206715971502168)) (node (node (lf 5570224147) (lf 16912449626) (lf 5570224147) (lf 5570224147)) (lf 12282388631) (lf 123709622509781) (lf 3211569)) (node (lf 10478164998020038606868) (lf 21475328056) (lf 126459139874978) (lf 3342691)) (node (lf 3825541159) (lf 58829979639883) (lf 68726792478765) (lf 128652524994576))) (node (node (node (lf 13624270987) (lf 15369420854) (lf 13624270987) (lf 13624270987)) (lf 97318524526737) (lf 102157552558725185994768402) (lf 1139544861982818492)) (node (node (lf 117110136283283) (lf 131956831289446) (lf 117110136283283) (lf 117110136283283)) (lf 3825541145) (lf 12765570287955625000986) (lf 3375425)) (node (lf 15100780697) (lf 125358554317000) (lf 1612345848116297766) (lf 3342701)) (node (lf 58827026571307) (lf 7315628109) (lf 8855504637150434525356) (lf 126454038577176))) (node (node (node (lf 9731956875) (lf 13825065027) (lf 9731956875) (lf 9731956875)) (lf 92484965266054652776169490) (lf 16443449557) (lf 3326217)) (node (lf 118209782161559) (lf 103916399583387) (lf 68725987057693) (lf 3342663)) (node (lf 1417379) (lf 127008023109831) (lf 7584161865) (lf 3408249)) (node (lf 129205167022219) (lf 114912858267791) (lf 132506990739664) (lf 126454307012636))))) (node (node (node (node (node (lf 1138823) (lf 11678277678) (lf 1138823) (lf 1138823)) (lf 3288703019) (lf 114363102445710) (lf 7852548179)) (node (node (lf 113809185431687) (lf 15435874371) (lf 113809185431687) (lf 113809185431687)) (lf 819754100241744018) (lf 1761367) (lf 3162391)) (node (lf 14429642887) (lf 103366643761306) (lf 123709890863261) (lf 3490127)) (node (lf 1482925) (lf 1035941177416278150) (lf 128108608430249) (lf 3219847))) (node (node (node (lf 13355786375) (lf 15436374118) (lf 13355786375) (lf 13355786375)) (lf 26941189349415) (lf 62128917192721) (lf 139104664330421)) (node (node (lf 82209907429028706310520840) (lf 15369683030) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 9002857885867424759956) (lf 6510288983) (lf 3211559)) (node (lf 10537361547) (lf 103916399599773) (lf 1585320401457348696) (lf 3539291)) (node (lf 96218610196615) (lf 14564335817) (lf 129207851638955) (lf 10939924496))) (node (node (node (lf 900812294652559497) (lf 126455514972206) (lf 900812294652559497) (lf 900812294652559497)) (lf 3288719405) (lf 132505178546321) (lf 68727329366077)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (lf 3825655849) (lf 123709622493337) (lf 3424567)) (node (lf 1269911) (lf 614467) (lf 893029) (lf 3211625)) (node (lf 12416524455) (lf 129206509461643) (lf 110016382146554406048989228) (lf 10939990040))) (node (node (node (lf 24740957921293) (lf 12482797626) (lf 24740957921293) (lf 24740957921293)) (lf 132503030800529) (lf 1744981) (lf 3219847)) (node (lf 47832447000599) (lf 101717040758936) (lf 53332555817045) (lf 3522881)) (node (lf 319523) (lf 56630687948871) (lf 15638257863) (lf 3457393)) (node (lf 58827831861259) (lf 15906513101) (lf 62129722695729) (lf 10940022812)))) (node (node (node (node (lf 1335435) (lf 12483584058) (lf 1335435) (lf 1335435)) (lf 3288702989) (lf 44535523155985) (lf 203417436569682)) (node (node (lf 11745222795) (lf 117661569302606) (lf 11745222795) (lf 11745222795)) (lf 4094074931) (lf 12617969311018801217558) (lf 3522841)) (node (lf 13745439023113) (lf 4094124077) (lf 1008927826794610844) (lf 3277139)) (node (lf 1368103) (lf 5973286983) (lf 1049465172316979368) (lf 3441021))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (lf 1360113478899384334) (lf 114912858316945) (lf 1892567)) (node (node (lf 11879456911) (lf 138552827412566) (lf 11879456911) (lf 11879456911)) (lf 1396146674501828646) (lf 6510288981) (lf 3309867)) (node (lf 12550627475) (lf 139100905906333) (lf 15101305049) (lf 3408225)) (node (lf 127005875364007) (lf 14564270217) (lf 129758144315562) (lf 9664225296))) (node (node (node (lf 5033287691) (lf 102266795671606) (lf 5033287691) (lf 5033287691)) (lf 62125695688721) (lf 8855446076609772716176) (lf 1711436585126035516)) (node (node (lf 1220629) (lf 15704342629) (lf 1220629) (lf 1220629)) (lf 3825655833) (lf 52233044189259) (lf 3391803)) (node (lf 1286297) (lf 11953940565911115726914) (lf 1941733) (lf 3391851)) (node (lf 15637815465) (lf 5436448843) (lf 132507057873101) (lf 10201096216))) (node (node (node (lf 25839664226315) (lf 123157785346106) (lf 25839664226315) (lf 25839664226315)) (lf 3691421747) (lf 6241853525) (lf 3350935)) (node (lf 100615582834835) (lf 32439015923739) (lf 51133398294557) (lf 3227973)) (node (lf 1368227) (lf 98530627489893313900199942) (lf 127008828350631) (lf 3359091)) (node (lf 96218878664843) (lf 52232238784587) (lf 1657386792527921200) (lf 10469531676)))) (node (node (node (node (lf 4764803079) (lf 14362632278) (lf 4764803079) (lf 4764803079)) (lf 90673421238059478307651596) (lf 53331750412305) (lf 2007157)) (node (node (lf 13892706439) (lf 15369617486) (lf 13892706439) (lf 13892706439)) (lf 93091568025198314593337364) (lf 119311441649815) (lf 3522845)) (node (lf 1269787) (lf 4094074909) (lf 6510338127) (lf 3408215)) (node (lf 30239724199943) (lf 7047159881) (lf 59930564976683) (lf 3408255))) (node (node (node (lf 13745036271623) (lf 102266258800686) (lf 13745036271623) (lf 13745036271623)) (lf 97318524477583) (lf 132506252353743) (lf 7852597337)) (node (node (lf 1204243) (lf 15435874394) (lf 1204243) (lf 1204243)) (lf 12416639155) (lf 53332287234073) (lf 3440943)) (node (lf 51129237069845) (lf 1135011022027194524) (lf 1859683) (lf 3539297)) (node (lf 8486322021408760414342) (lf 58829174317131) (lf 62129722712141) (lf 123154966773776))) (node (node (node (lf 11476770955) (lf 12214550582) (lf 11476770955) (lf 11476770955)) (lf 7583703081) (lf 5704933395) (lf 139104597278908)) (node (node (lf 46731190542357) (lf 16912449637) (lf 46731190542357) (lf 46731190542357)) (lf 3825541145) (lf 52232909905995) (lf 3522875)) (node (lf 1843353) (lf 1745101) (lf 57731273482279) (lf 3178861)) (node (lf 1400875) (lf 6241787981) (lf 139104396091597) (lf 123155503644696))) (node (node (node (lf 43433863536651) (lf 128655343566906) (lf 43433863536651) (lf 43433863536651)) (lf 3959873587) (lf 16443416787) (lf 3514795)) (node (lf 14429659287) (lf 1414162721943142426) (lf 53332555767837) (lf 3162439)) (node (lf 368681) (lf 127007486189767) (lf 7584161895) (lf 3539315)) (node (lf 102816082649227) (lf 12322848423038629232654) (lf 132507057856689) (lf 123155772080156)))) (node (node (node (node (lf 2617434119) (lf 15033720928) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 62127843418129) (lf 8389566517)) (node (node (lf 1187857) (lf 138552290541646) (lf 1187857) (lf 1187857)) (lf 16443154611) (lf 1777753) (lf 3260709)) (node (lf 50031738724379) (lf 8389107741) (lf 12913153249393756520526) (lf 3359067)) (node (lf 88858040197222780681601030) (lf 14027399367) (lf 1630361895557480490) (lf 3539327))) (node (node (node (lf 84122371432583) (lf 11677679662) (lf 84122371432583) (lf 84122371432583)) (lf 96768768688270) (lf 123709085556881) (lf 206715971502136)) (node (node (lf 5570453523) (lf 15033213024) (lf 5570453523) (lf 5570453523)) (lf 12282290327) (lf 119311441764505) (lf 3326259)) (node (lf 10478164998020038606860) (lf 21475328048) (lf 128658163130530) (lf 3359079)) (node (lf 3825606697) (lf 50033081278475) (lf 59930564993069) (lf 131951059927056))) (node (node (node (lf 11476885643) (lf 126456051843126) (lf 11476885643) (lf 11476885643)) (lf 132503030849709) (lf 118211795902611) (lf 3129438)) (node (node (lf 954862087250813074) (lf 138553901154406) (lf 954862087250813074) (lf 954862087250813074)) (lf 101717107974297) (lf 12765570287955624935450) (lf 3408193)) (node (lf 15100780689) (lf 1630279) (lf 1612345848116068390) (lf 3285391)) (node (lf 58827831877675) (lf 14027432139) (lf 9298226494919463764140) (lf 128653061865496))) (node (node (node (lf 96216999387275) (lf 14362001475) (lf 96216999387275) (lf 96216999387275)) (lf 102816619602099) (lf 16443482325) (lf 3293455)) (node (lf 12282159251) (lf 102816351084699) (lf 68725718491165) (lf 3424585)) (node (lf 1482915) (lf 118211393151111) (lf 7584161833) (lf 3424633)) (node (lf 6862972516324592599178) (lf 113813078204559) (lf 132506990739632) (lf 128653330300956))))) (node (node (node (node (node (lf 1204359) (lf 12214255651) (lf 1204359) (lf 1204359)) (lf 4094009387) (lf 113813011087502) (lf 7852548147)) (node (node (lf 11745239183) (lf 15704342595) (lf 11745239183) (lf 11745239183)) (lf 837768498751226002) (lf 47834326425623) (lf 3277079)) (node (lf 14429905047) (lf 102816283967642) (lf 139103322218653) (lf 3539279)) (node (lf 1876141) (lf 1035945575462789254) (lf 132506789159081) (lf 3375485))) (node (node (node (lf 10134610055) (lf 15704342563) (lf 10134610055) (lf 10134610055)) (lf 26941189349391) (lf 101553901283135817486237712) (lf 138554908639444)) (node (node (lf 10035389090457605750796) (lf 126458199326806) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1499191) (lf 53332287348761) (lf 3309863)) (node (lf 12550643867) (lf 139100906021037) (lf 1585320401457348688) (lf 3211615)) (node (lf 127005338443943) (lf 15638077641) (lf 129758144512202) (lf 95667175669776))) (node (node (node (lf 1138699) (lf 128654538260526) (lf 1138699) (lf 1138699)) (lf 3288719401) (lf 132506252353681) (lf 1711436585663037532)) (node (node (lf 14161240211) (lf 138553498501216) (lf 14161240211) (lf 14161240211)) (lf 3825655833) (lf 123709622395033) (lf 3473719)) (node (lf 1269903) (lf 680003) (lf 958565) (lf 3309929)) (node (lf 15637749927) (lf 113263389532298) (lf 110016824868412175078228012) (lf 95667712540696))) (node (node (node (lf 42333143965709) (lf 113262180548666) (lf 42333143965709) (lf 42333143965709)) (lf 797232803100295312) (lf 5973385299) (lf 3285391)) (node (lf 10256632912558071889926) (lf 101716906541208) (lf 53332555817037) (lf 3547567)) (node (lf 352291) (lf 47834057990151) (lf 15638257831) (lf 3482023)) (node (lf 90067113590792198824411146) (lf 15906611405) (lf 62129722499121) (lf 95667980976156)))) (node (node (node (node (lf 1335443) (lf 13825064995) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 53331750412361) (lf 203417436569650)) (node (node (lf 13892706443) (lf 13825163342) (lf 13892706443) (lf 13892706443)) (lf 4094107701) (lf 12617996333166656798742) (lf 3375389)) (node (lf 10330573028832560988180) (lf 4094124061) (lf 1135028616360984732) (lf 3293523)) (node (lf 30239724216359) (lf 7047028807) (lf 1080992018976014504) (lf 3539325))) (node (node (node (lf 13355901063) (lf 16912449571) (lf 13355901063) (lf 13355901063)) (lf 1360112928808026126) (lf 123709085573321) (lf 1892535)) (node (node (lf 14026940559) (lf 15033172058) (lf 14026940559) (lf 14026940559)) (lf 1396146674501828630) (lf 53332287332377) (lf 3391789)) (node (lf 12550627467) (lf 851282596235411612) (lf 15101305041) (lf 3440993)) (node (lf 127005338427527) (lf 8560262142083443769480) (lf 129207784521898) (lf 113259361976336))) (node (node (node (lf 2885902347) (lf 12214362166) (lf 2885902347) (lf 2885902347)) (lf 3288702993) (lf 1728595) (lf 139104127525053)) (node (node (lf 15944596496403) (lf 15705350250) (lf 15944596496403) (lf 15944596496403)) (lf 3825639449) (lf 52233044189211) (lf 3440955)) (node (lf 1286289) (lf 1679561) (lf 2007269) (lf 3441003)) (node (lf 15637881001) (lf 6241755211) (lf 132507057873069) (lf 113259898847256))) (node (node (node (lf 25839664226311) (lf 12483076154) (lf 25839664226311) (lf 25839664226311)) (lf 32439150206995) (lf 5973385237) (lf 3416479)) (node (lf 118207768879251) (lf 1414163272303001642) (lf 51133398229021) (lf 3260741)) (node (lf 1400995) (lf 98531217785703672605851654) (lf 15503777959) (lf 3391859)) (node (lf 129204361732267) (lf 12322848423588720623686) (lf 1657386792527724592) (lf 113260167282716)))) (node (node (node (node (lf 1543626759) (lf 737315) (lf 1543626759) (lf 1543626759)) (lf 11879686315) (lf 62127843434513) (lf 1024117)) (node (node (lf 113811198697607) (lf 126457662455886) (lf 113811198697607) (lf 113811198697607)) (lf 12416622771) (lf 118211661586583) (lf 3178789)) (node (lf 50029725442067) (lf 8389107765) (lf 6376087639) (lf 3424599)) (node (lf 56628540203047) (lf 5973286921) (lf 1630362445917470794) (lf 3441023))) (node (node (node (lf 22541666230281) (lf 11677491246) (lf 22541666230281) (lf 22541666230281)) (lf 96218744414351) (lf 123709085573265) (lf 7852466233)) (node (node (lf 1812127763) (lf 15704342618) (lf 1812127763) (lf 1812127763)) (lf 100617327796375) (lf 6510288921) (lf 3457327)) (node (lf 51129237069837) (lf 4094107697) (lf 7181492323) (lf 3162467)) (node (lf 1384489) (lf 58829979623499) (lf 62129722712109) (lf 15369109520))) (node (node (node (lf 10403045515) (lf 123157516910646) (lf 10403045515) (lf 10403045515)) (lf 7583703057) (lf 6107619411) (lf 139104060407996)) (node (node (lf 99516071190675) (lf 16913309820) (lf 99516071190675) (lf 99516071190675)) (lf 466985) (lf 52232909905947) (lf 3277117)) (node (lf 1843345) (lf 1876173) (lf 57731273252903) (lf 3244397)) (node (lf 32438747504683) (lf 7315529805) (lf 139104396091565) (lf 10201374744))) (node (node (node (lf 43433863536647) (lf 131953878499386) (lf 43433863536647) (lf 43433863536647)) (lf 3691405331) (lf 14295916693) (lf 3547567)) (node (lf 100615582834823) (lf 103916399648939) (lf 68725987057741) (lf 3211591)) (node (lf 10773348927599370633250) (lf 113812943986823) (lf 7047274569) (lf 3252619)) (node (lf 129205167055019) (lf 114912858300615) (lf 132507057660081) (lf 10469810204)))) (node (node (node (node (lf 4764917767) (lf 1876003) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 62128917192777) (lf 8389566549)) (node (node (lf 44533509398541) (lf 14362034262) (lf 44533509398541) (lf 44533509398541)) (lf 12685090997) (lf 53332287348821) (lf 3309861)) (node (lf 50031738707987) (lf 95509714816837451367415836) (lf 1843297) (lf 3391835)) (node (lf 88859811084653856798556166) (lf 14564270279) (lf 130307900334283) (lf 83572547584016))) (node (node (node (lf 92918464454791) (lf 123156980039726) (lf 92918464454791) (lf 92918464454791)) (lf 96768768655502) (lf 132505178579089) (lf 206715971371064)) (node (node (lf 10403094675) (lf 15369764960) (lf 10403094675) (lf 10403094675)) (lf 828762948696850582) (lf 123709622509769) (lf 3391797)) (node (lf 12684861595) (lf 21475295280) (lf 1876069) (lf 3424615)) (node (lf 7046832169) (lf 58829174300683) (lf 68727060930637) (lf 138548129792016))) (node (node (node (lf 13624369291) (lf 128655075131446) (lf 13624369291) (lf 13624369291)) (lf 97318524493969) (lf 14363033811) (lf 3162371)) (node (node (lf 1237015) (lf 131957099724906) (lf 1237015) (lf 1237015)) (lf 101717107875993) (lf 12765561280206010400794) (lf 3440961)) (node (lf 15100747921) (lf 47834058006599) (lf 1612345298024710182) (lf 3375473)) (node (lf 32438747488267) (lf 14832738507) (lf 9298240007367613317292) (lf 131951596797976))) (node (node (node (lf 113809185431691) (lf 737347) (lf 113809185431691) (lf 113809185431691)) (lf 100617462112403) (lf 14832803989) (lf 3375377)) (node (lf 14429642899) (lf 846779546229620890) (lf 139103322218709) (lf 3359055)) (node (lf 1417385) (lf 127007486173319) (lf 108807456308923179341512744) (lf 3449251)) (node (lf 8633913991695816810658) (lf 114363102478534) (lf 132506990543024) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9a472c5450b8d 0xfba473c2570496 0x1562474c4130a2a 0x156a475c3430692) (w 0xd6a476c16502d6 0xe7420148ef874a 0x239c2f848f1880e 0x1cf63c9873c91e7)) (q (w 0x230247ac77f0d69 0x12dc3ed48f78aea 0x23ee3c986da91f3 0x23f646284b70fbd) (w 0x2302372c6770dc9 0x45418148f991f2 0x24063bf877c91ff 0xcfc31e89038dbe))) (q (q (w 0x1df43bf8762920b 0x242612b833e920f 0x1ac2261c4c306b5 0x1dfc397490b8f26) (w 0x14a4487c77d121b 0x15d431d49118c7e 0x19e43c8865c9227 0x245e3c98790922b)) (q (w 0x14a448cc65d0e56 0x24763c986ca9237 0x247e46d84250f71 0x1d02490c77f0dbd) (w 0x24962af89238ce6 0x197448bc9170ef1 0x24a63bc863c924f 0x1d7a495c8fb0d61)))) (q (q (q (w 0x17c4496c7910f26 0x10cc1ad492f8cba 0xea4019442d885a 0x1ddc3ab443387f2) (w 0x24ce2e3869b1263 0xd342e389310dd9 0x24c60fb82408b8f 0xcfa49ac1970451)) (q (w 0x24e641f89378496 0x24ee45c84eb0ffd 0x1e7249ec79b0cb9 0x1ffa49fc65d0cee) (w 0xd742024941861e 0x251621285289287 0x227a4a3c099047d 0x22ba4a4c5110a26))) (q (q (w 0x25244a5c8a10a2e 0x23ce2ba88f2929b 0x246a4a7c1e10455 0x2546434886d094a) (w 0x1f44275814d0fe1 0x149c25284b7113e 0x18e42f849538a52 0x1d7c19f852912ab)) (q (w 0x10124abc6db0e56 0x41c0a54959886e 0x257616482ac92b7 0x17b24afc3110671) (w 0xd6a4b0c641120e 0x258e1ce83850856 0x259611e805b0b59 0x194a47fc30911fd))))) (q (q (q (q (w 0x1b6a4b3c2190436 0x172c2fd4969923a 0x25b62e585a692d7 0x25be3c4878b0e59) (w 0x424b8c8150021 0x25ce418884b011a 0x1b8c4bac7330e61 0x1c0e3b3870292ef)) (q (w 0x1b12382c7330e09 0x1e2c36e49798ce2 0x25f619e897b8f12 0x1cac4bfc7930e39) (w 0x19d633a86d29303 0x1c8a369c78b0d99 0x206400846758cea 0x26164bf87869307))) (q (q (w 0x261e45d85171159 0x424c4c8310021 0x2034008498b903a 0xd3433686f2931b) (w 0x10bc1ad498f8d42 0xffa4c8c50309fe 0x1e5c32e499386f6 0x24fe49f86c88f2f)) (q (w 0x265628184ff06b5 0x8ea25ec4bd0985 0x26444744c3835a 0x146c44f4997907a) (w 0x23c44749998a32 0x19cc35b499b9306 0x267e370822d133b 0x26864c5808f1121)))) (q (q (q (w 0x268e4488099107d 0xd6a4d2c499080d 0x145c42a49a78852 0x145c45949a990a6) (w 0x144445949ab914a 0x144445d49ad917e 0x1e4c36049af918e 0x26ce481863e9363)) (q (w 0xac44dac9b10db5 0x15342a78650936f 0x26ee3bf87169373 0x1de4389c7930e25) (w 0x18ac1f28650937b 0x202400849bf86b6 0x27063b387989013 0x8b435bc65d0d6e))) (q (q (w 0x1ae633b86b89387 0xaca4e2c2c910a5 0x129442949c784ea 0x1c4c39549c990ae) (w 0x27363c587889397 0x8f24e7c2c910ad 0x20540c549d18132 0x1ba41a64815914a)) (q (w 0x15342a7865293a7 0x235c418818a93ab 0x275e15e82409063 0x19b60bb866d0d41) (w 0xa461a682910de6 0x1a86337876f0c21 0x21a24ecc9770679 0x260a4edc86d0a26)))))) (q (q (q (q (q (w 0x8ea4eec12f025a 0x2340a549df83ee 0x424f1c12f13c3 0x52a4f2c12f025a) (w 0x24cc0bb49e78132 0x27a636986c29267 0xcf24f5c27505e1 0x1e4c37f49ed933e)) (q (w 0x1c7e3c5871e8dff 0x23d436249ef8e2a 0x27c60d6824091eb 0x20024f9c4571169) (w 0x1e424fac311061e 0x1e4632e833d11f6 0xc3c3fd48fb863a 0xc7442549f790e6))) (q (q (w 0xc7447049f98fce 0x15d42ae49fb8ffa 0x2016402801093fb 0x230a408c8110021) (w 0x7d411e49ff8a6e 0x1802501c0911403 0x5b40d9496392c6 0x17f41d3858c8367)) (q (w 0xa741434a058bfe 0x1e6e399879a940f 0x28261d283ab0c01 0x20ea505c6730ec9) (w 0x13c44574a0d894a 0x177a507c7f5118e 0x1132508c54d07ca 0x1d2a509c35106aa)))) (q (q (q (w 0x28563bc874b8f26 0x1012483c9070c81 0x1b2c1794a1786fe 0x6041714a198cf2) (w 0x92419f42e385ca 0x9244cf833e85cb 0x286e3bf8770933f 0x8ec1f2821b0bb9)) (q (w 0x231441f86010bfa 0x15cc47b818d032e 0x1de4361863d055a 0x1db43b786790cde) (w 0x230429b88bf0c1e 0x287646386171186 0x287e20383dd0791 0x1e4c3b64a21880a))) (q (q (w 0x288e1be84048f27 0xb860bf818505c1 0x1e24512c6170c95 0x1c0984a278cde) (w 0x28ae0e482669453 0x1eca516c37d0065 0x265c0448197133e 0x1ac28a8511111e)) (q (w 0x28c64bd833a945f 0x28d618e8a338c96 0x65c45a4a3789f6 0x65c4cf4a3990aa) (w 0x28f64bd864a9477 0x28fe3b7878b0d85 0x266a520c37d080d 0x1de4320499b8a22))))) (q (q (q (q (w 0x192c338878c9487 0x1444447477d8efa 0x3fc0084a458a2a 0x15342ee4a47820a) (w 0xa5c14f83028bbb 0x292e4e6877a9493 0xcea526c63d0c8e 0x25a41784a4f8db6)) (q (w 0x23d41564a518676 0x23d613a81e1045e 0xc0c18382190401 0x294e047809513ca) (w 0x224452ac519115d 0x296640e8a5314af 0x1a5c52dc7830cbd 0x78c52ec1770006))) (q (q (w 0x15cc31e4a5f83b6 0x23d452c886c94c3 0x2966135822300d6 0x12bc531c6190c7d) (w 0x78c2ce83b9069a 0x198c343800301d2 0x198433286670dd2 0xdb437a86f70df2)) (q (w 0x150c1a1838f003e 0x1cfc158855b0abe 0x19c43bc874d0d8a 0x1acc35a86790cde) (w 0x14dc28985150d62 0x219c04487aa8773 0x9ac0a383068ccb 0x1444435466783aa)))) (q (q (q (w 0xee411786670d0f 0x5a403588f504ee 0x294c43a43b994b2 0x20a428a82751132) (w 0x9ac11183b91186 0x199e25b863e8773 0x8b412185511439 0xab436286710d6a)) (q (w 0x180237cc06b0772 0x186c0bb4a1d87f2 0x116c38586610d2e 0xd1c2a3846b037e) (w 0x14dc309860f0ab6 0x5c414c8285016a 0x2544ee8307060a 0x19bc3b782a7111e))) (q (q (w 0x1b1c33987410d86 0x8b410281d502ce 0x1be428985150a22 0x1b1433886b5045e) (w 0x296603583b9055a 0x1a1a532c511116d 0x8bc53281e114b2 0xab436286710d6a)) (q (w 0xee637c806b0772 0x268a343c78b0edd 0x14544cb46b594aa 0xee435ac6b50a22) (w 0x183c51f82ae8773 0xee40cb86b48df3 0x2304316894a8773 0x18b445a476f8772))))))) (q (q (q (q (q (q (w 0xee43b7894d0a22 0x1dbe30b88ac8773 0xee44a5c63110a9 0x253251fc94d0a22) (w 0xee451f88570c62 0x28fe1418a528773 0x273a529c2cd0fa9 0xee44a68a558c62)) (q (w 0xee616483b894b3 0x24ae115892b0679 0x2532533c26b057d 0x14441dc894b9296) (w 0x197c00143b994b2 0xe741c3465f8cc2 0x1d864e687608cc3 0x184252cc02f0809))) (q (q (w 0x9d41774a698c2e 0x101c330840294d7 0x29b629b859c8cc3 0x80a537c6730ea2) (w 0x29c6120823f042e 0x1b04539c275055d 0x29d619d86db0cf2 0xc0c36d83090675)) (q (w 0x42436080c30cf2 0x37c0c6802d0562 0x5b40b7824094ef 0xbca538ca7114f3) (w 0x29ee19d896992d2 0x5b40d84a7d8622 0x28b41d4804494ff 0xb2441943a994fe)))) (q (q (q (w 0x2a061648a3694ff 0xc1a522ca4514ad 0x101c4c1826b00c2 0x126408280ff0df2) (w 0x2154093814b01be 0x1b3c1784a578c62 0x1dc40a58671022a 0xc4437c860f01be)) (q (w 0x1fcc52b886b04ea 0x14dc30b82c9146e 0x144445b8855116a 0xbc252bc62d0c62) (w 0x1b3c188864b099e 0x1dc433c86710f0e 0x133e13a860f0eda 0xc1c07f82990509))) (q (q (w 0x49c0ea814b060a 0x20742668a0f0b3a 0x14dc30b84cf10da 0x22bc31688c11186) (w 0x291452b863110ae 0x13361dc894d135e 0x52c06f82c90df1 0xf22541c63110ae)) (q (w 0xdf420384050856 0x231454189e5025e 0x1d3c26686470b66 0x1dc433c86710f0e) (w 0x21b440e860f0eda 0x230c29b8617099e 0x215c457862d1182 0x26bc5228a570c62))))) (q (q (q (q (w 0x2882266c3b9129a 0x1d3e4f2812f06fa 0x3fc20380611315 0x52c1838499020a) (w 0x21b4266826b0e9e 0x22bc29b8617099e 0x207446188571182 0xee44d78a4514ae)) (q (w 0xee64a6862d0c62 0x127425e8a530c7d 0x133e218835a899b 0x8ba3a7c27505e9) (w 0x19dc36a4a53832e 0x13ec189864a8cef 0x1f4c166863e8dab 0xdf424d814d093a))) (q (q (w 0x1fcc0918983020a 0x185c308844f0daa 0x14444a689af148a 0x19e43c3877904ea) (w 0x1b3c33887710d96 0xb343e946cf80ba 0xabc4a680f50dab 0x1444367814b01be)) (q (w 0x1b3433786c304ea 0x265c52988b48d9f 0x1444316877180d6 0x19bc35981d50a2a) (w 0x199a359c6cf0d9a 0x1acc4a64667859a 0xbbc18889ae8d67 0x1ace0ea82750d66)))) (q (q (q (w 0x185c0938a810fe5 0xb2451746cf8a22 0x18b445a80f50296 0x37c0a54a538a22) (w 0x1b043b882b114af 0x199c3bc86790d62 0x1b3c52987d3059a 0x185c0fb883d032e)) (q (w 0x18b44d788b510d6 0x14441dc86b3129a 0x14444a581d50a2a 0x5cc2a4853a8d67) (w 0xbc448e87868ee3 0x1b2c18882f09503 0x9d408a87870cf2 0x2a0e28886cf10d6))) (q (q (w 0x2a0c542c3110c91 0x144430b86cf10d6 0x1f4c1668a2e8d9f 0x1b3c5298a838296) (w 0x16bc2d883c5148e 0x18b429d88b50b52 0x26bc52288191296 0x1444359894d135a)) (q (w 0x19cc36346b38772 0x9d4183886c8d9f 0xb2451d49af84d6 0x2244d187b5150f) (w 0xfa4544c14b00d6 0x23043188857148a 0x2a2e359894d0c5a 0x291c4d083c5080d)))))) (q (q (q (q (q (w 0x207424c810501fe 0x17c2d74a8d87d2 0x2a043254a8f80ba 0x48c50787f50626) (w 0x279443682751316 0x2a0608a88c7103a 0x283c13a812710d9 0x126c22784df0c22)) (q (w 0x1c743b6877b099a 0x1e1c3c486790cde 0xdf408a88af117e 0x18b43b88a8f1502) (w 0x231c30b8a8d1516 0x2534359863110ae 0xee452283c30762 0x7542d885a8899b))) (q (q (w 0x273c1888a7d0c92 0x133408a812710da 0x2a3c540837d080e 0x2a34545862d0ee2) (w 0x215c46386170772 0x29144a686b30c62 0x1fd418e864a8e3b 0x101c266871d141e)) (q (w 0x1dc45478a8106fa 0xee45468a8b0c5a 0x18c442b88c70c2e 0x2544a68a450d66) (w 0x2a345458a8f1502 0x18b442b87710c2e 0xee44a68a450c62 0xbca1dcc6b3118e)))) (q (q (q (w 0x19e412086cb03aa 0x18c44d78856899b 0x16402d85ae8d67 0x1db6164833e8e3b) (w 0x1dee212824d0be1 0x16a24d7c5750c81 0x19cc3704a7d8b96 0x23045468a888ce7)) (q (w 0x2534316863110ae 0x22e2540ca4507d2 0x291c5414a898c02 0x252c40c88b514a6) (w 0x29141e28a810a22 0x1942540c94d0c5a 0x7541204a838c2a 0x2a4617a8a8b831a))) (q (q (w 0x1b2e36086cb055a 0x1432528c30f14a1 0x2312549c65708fa 0x195c3da85cb04ae) (w 0x1fd41848141029e 0xee4528833f0676 0x2a5636d8a81022a 0x20fc54bc1f70479)) (q (w 0x2a6619f82430492 0x28b60e181cb1459 0x1b6c0a38a990f69 0x2a5c49c4a999502) (w 0x2a6421c80b1118a 0x25344f2837d080a 0x2a040a38a45103a 0x9d454a49398db6))))) (q (q (q (q (w 0x18c442b893910da 0x65c41f4939929a 0x1b0413a86cb055a 0x65c498883e952b) (w 0xc8c0c54a99831a 0x16a41808a2d0ba6 0x1d9254dc1f7152e 0x1d9619f86738ce6)) (q (w 0x172c462824b0bde 0x2a761dc85a90b62 0xbec549ca930ca5 0x2a6c41f8a9d0b46) (w 0x102454c82ad04d6 0x2794093837d080a 0x19e43608a9510da 0x1dc41dc81471272))) (q (q (w 0x18c442b88bf022a 0x2074523862d1182 0xf0c4a68a8100be 0x18c442b82c9148a) (w 0xc2432a4939929a 0x199c1788a958c2a 0x19e433787790d9a 0xcfa366c6c10d86)) (q (w 0x1b2c33c8a998db6 0x90c0fb886b04ea 0x65c41e823f0482 0x17c2365c511031a) (w 0x15cc5444907920e 0x14ac3208409084a 0x19e4271872b0ef2 0x9d415686c10d9a)))) (q (q (q (w 0x29f2366c4b70a22 0x2c4219844d03aa 0x20f420281b10452 0x277454d837d145a) (w 0xab4135827510d6 0x1b6c33c86b10d82 0x1dc43188243067e 0x22d436589ad0786)) (q (w 0x252c08a81470c5a 0x2a0402f8819148e 0x24e428883b9129a 0x172c32841b1948a) (w 0x11cc23a8a130867 0x101425e849b08c2 0x4b4093837d02c2 0x1fca25ec14713ba))) (q (q (w 0x1b3452887d3029a 0x1ecc25e886b04ea 0x22d436589ad0786 0x252c08a81470c5a) (w 0x2a0402f8819148e 0x24e428883b9129a 0x294225ec1b1148a 0x92c48346b184ea)) (q (w 0x102421c88b90aea 0x2a5c1be883d080a 0x12dc358886b13ba 0x54c0a787d30fe6) (w 0x252c45a81b1097a 0x144408a862d148a 0x2a040a3894d1272 0x12f6164894a8363)))))))) (q (q (q (q (q (q (q (w 0x6c649c85110362 0x14ea365c2750c25 0x144425e46cd8c5e 0x14ea483c94d14aa) (w 0x1ac4435493982e6 0x53c08a89dd0fe6 0xdcc24c844d0296 0x28bc203840306fa)) (q (w 0x241c288894b116a 0x169c2e885cb148a 0x26b44a6862d1272 0x1fd2516c3b90362) (w 0x2794091886d0d62 0x174203837d1316 0x29144838115028e 0x18b449c85af02de))) (q (q (w 0x18c442b81b1135a 0x1ed20d8ca2d129a 0x1ac4d180891476 0xfa448381b10296) (w 0x18c442b8a45151a 0x28b44a6862d1182 0x61431589668363 0x24e623d862a920f)) (q (w 0x268e19d89b5055d 0x2a0a47ac19711e9 0xc8c1424a2d8b62 0x138c30a8654945f) (w 0x27a64f482ee948f 0x1b443a8c7670ea1 0x195c15186508da3 0x86c10f823c94ab)))) (q (q (q (w 0x86410e823c9503 0x2a260e1823c9507 0x9040e1802d0369 0xa743154a8d847a) (w 0x207428888189537 0x207635887f29033 0x252c08a89830246 0x207254ec51110d6)) (q (w 0x12f44358a9d024a 0x279408a85111296 0x207624c814b1032 0x2a76538805d0481) (w 0x157c15686cf0e81 0x65c54e883e8d9f 0xb2413a86cf031a 0x215c460886d0a6e))) (q (q (w 0x20644f2881d1186 0x18b431881b106fa 0x291424c814b06ba 0x1944151862a8d9f) (w 0xd541ef83e10cae 0x6c41dc89ad0792 0x14444a5481980be 0x252e318881d90ae)) (q (w 0x199c2cb84e31459 0x1cac3bc874d0a56 0x1b0436186790cde 0x12dc0cb84090562) (w 0x1f4c41e84050a6e 0x291445b88b5097a 0x1b3c31681b10772 0x3d406f83b10a22))))) (q (q (q (q (w 0x440308a8d1296 0x20640a5810501fe 0xc1a25ec6310c5a 0x784329886d145e) (w 0x1d342cb859d0b62 0x1be436186150cde 0xb2441f8537055e 0x12f446188c10d66)) (q (w 0xee40088061151a 0xec431686310362 0x52c08280ff01be 0x1d3225ec8191296) (w 0x1674361852b8f16 0x20340cb81e1138e 0x29e41838537100a 0x5bc0b88829104a))) (q (q (w 0x4144a584bd001a 0x20640a580df01fe 0x12f631681b10762 0x1b3c25e84071489) (w 0x199e29b855e897b 0x19be17986d10b31 0x176a33cc4310809 0x16c432b46c18bee)) (q (w 0x2532367c3090d87 0x19dc17744bd897a 0x1be62c085fa8da3 0xab23a6c18d0ae1) (w 0x22d2338c6710d8a 0x18b4406c8c10a22 0x22452981609033 0xca4522894d097a)))) (q (q (q (w 0x144443583b9060a 0x252c4ee886a9297 0xcea4a5c0070a22 0xc2415686c51242) (w 0x279418286b30592 0x1c0cb894b10da 0x20744a68819001e 0x2682359c94d0c62)) (q (w 0x29141f480951336 0x1ace35984bd0d8b 0x230a40cc5b10b2d 0x16c42fd492194ca) (w 0x266e12186009297 0x12f403582c911e9 0x6c4406881d1242 0x1acc4a6862d0c62))) (q (q (w 0x203623e86568d67 0x8644b3821b120e 0x3c3598201030e 0x88c0d883b90016) (w 0x1c2a0d8c4bd0d8a 0x1ace37483b98f06 0x1ad2362c34d08b6 0x22720d8c4bd0362)) (q (w 0x10d429944bd8c2e 0x25404c88048d6b 0xe8c1d081d28e17 0x212412487bc903b) (w 0x241e255864091eb 0x2486111824b11e9 0x193247ac8e711e9 0x754183494d8b66)))))) (q (q (q (q (q (w 0x254016814a9343 0x27962d985ee935b 0x101a39fc77f0e7d 0x2642014a2f86f6) (w 0x294e0c28268948b 0x17ec2ff81cd0b19 0x29e602f83c894cb 0x2a3625d84bf06b5)) (q (w 0xd6a54ec4350bfd 0x12ac31f4a9f88e6 0xfec0a54aa18c2e 0x2a964d8875e9547) (w 0x902553c47308c1 0x1d442cd4aa983f2 0x269e21789a69557 0x25c2556c099080d))) (q (q (w 0x42557c9830a2e 0x146445947c58f8a 0x296c3744ab1912a 0xd4374c34d0006) (w 0x3540678a5b8072 0x4206ac10f0222 0x1464408417982f2 0x11041ad4ab39306)) (q (w 0x215428c8850956b 0x1f3c28c87d2956f 0x223c28b888c9573 0x263c0bb4abb9332) (w 0x2af623d8650931f 0x2afe434851710d5 0x2b0644f811d0fe1 0x2b0e45385171169)))) (q (q (q (w 0x2b1641d85171079 0x2b1e3e885170fa5 0x22e240ec81d070d 0x1492564c8ab0a2e) (w 0x1ccc3b449d993b2 0xabc4da833e8ed3 0x2b2e32a884a936b 0x18fa2b6c56d0ee1)) (q (w 0x185c48bc65d122e 0x2b3e48c8524959b 0x1364568c71f0f29 0x14442748ad38cba) (w 0xdc16d811095ab 0x14ee316853a806f 0xece1d983bd0dd1 0xcea1dec31d0675))) (q (q (w 0xbb430949b39366 0x125424142ed8b3a 0x185431d4497892e 0x16cc2cb4ad78ae6) (w 0x131c262835a95b3 0x2b762b9860095b7 0xb6419f86410486 0x2ad621d8ab495bf)) (q (w 0x2b8614e82a30601 0x100a544ca890481 0x1492571c05f00ae 0x1902572c4db1302) (w 0x2ba63e38ae785b2 0xc12398c7690e61 0x243429247698612 0x104c2f547178e2e))))) (q (q (q (q (w 0x2bae2078528921b 0x1e6e32e879b0e31 0x2b3a576c7950cb9 0xca43f34aef89f6) (w 0x2bc627484eb1096 0x2b3a565c4e91596 0x138c5654af389d2 0x1e243c587949597)) (q (w 0x1e5632387898cba 0x1922379c6f30699 0x27043a04af58f0e 0x21242ba85590cba) (w 0x270604784068e83 0x112a38cc7330e31 0x554084444b82ae 0x19dc3ce4af78296))) (q (q (w 0xbd632e82f515f3 0x1e74364c6e70d91 0xb3457dc65d055e 0xac1ff4afd81ca) (w 0xc4c1784aff8806 0x2c0e21a8afe9603 0xe1a582c1550f8d 0x244a583c3ff15fe)) (q (w 0xf942994b09924e 0x24b432e4b0b87ce 0x2c360af87c6925b 0x17b432088e705b2) (w 0x1562587c75f0ef2 0x1bb41a64b118aea 0x2c4e1e18b068ddb 0x272e24789cb0a45)))) (q (q (q (w 0x1f1a378c6f10699 0xb6419d4b1585b2 0x171e10785c6962f 0xd3258cc90f0c75) (w 0x1ccc39146b38d66 0x2be657c865c8e47 0x211258dcb091091 0x2c6c42247418e82)) (q (w 0x169c03083c69637 0x2be41784b1d8b52 0x197456884da95f3 0x336066848295a3) (w 0x14a258fc36507dd 0xb644d94b218812 0x2c96163833e9647 0x2c9e204843711e5))) (q (q (w 0x189a143c171050d 0x153c31546278a9e 0x14f60b9853c8c57 0x7f2142c1710509) (w 0x5bc0ff41fd82de 0x80e0b7820283ff 0x6d2100c16f0401 0x153c31441b582da)) (q (w 0x176e2a685da8c53 0x16222c5c54b0b15 0x152c2c745898a96 0x177e2a685de8b1f) (w 0x281a2c6c54b0b19 0x23c3854a0782e2 0x24e62a789388e17 0x2a6a366c1730d99))))))) (q (q (q (q (q (q (w 0x5cc29d4a9b8a9e 0x7a60b381e88a77 0xdc22bfc5430afd 0x5a413d43718686) (w 0x6760b2819c84f7 0x17122e4c5450b91 0xd1c22d45c58a8a 0x79e0b381e688b7)) (q (w 0x67a0d0c1650341 0xd0c1b7419f82ca 0xdb61a1836c86df 0x1b0229cc16b0a71) (w 0x23455446c18a9a 0x25264a489529553 0xeca4a9c16714bd 0x144457943b3868a))) (q (q (w 0x272e28989ca94bf 0x28fa572c51115c9 0x26e44df4a3f801e 0x29de15e8a76937f) (w 0xa334c6690005 0x198c001466b8cd6 0x198e34b81768007 0x5da34bc69902ed)) (q (w 0x1a740bb46998d36 0x5de34f81768d37 0xa5210ac6af0429 0x1bac1a642958d7e) (w 0xd36377834c8d3b 0x14721cdc6fd0735 0x1e7432e451d8e4e 0x19763cc865c8d3f)))) (q (q (q (w 0x852348c78b0d21 0x1e2c14a42158f16 0x1a2e3bf868a852b 0x1a021cdc77f0735) (w 0x1ccc34946818ece 0x1a0e37386828d27 0x1a52346c6e70d19 0x1e0c39b46958dce)) (q (w 0x1afe3c186f48d5f 0x1a8a342c7830d09 0x1e0c35446a38f06 0xe3c280028d53) (w 0x1a7234bc7850d2d 0x1ddc34c469d8f0a 0x1b9e3bb86ec8d33 0xd3234dc75d0d35))) (q (q (w 0x1ca433e434d8eba 0x1a2639486888cfb 0x19a2375c7290e1d 0x1ca437846698e52) (w 0x19ee36c867a8ddb 0x19aa35ec6d90d79 0x5b4008466b8db2 0x5f60be801082db)) (q (w 0x420b9c1730021 0x5bc008416382c6 0x5c60b8801082df 0x420bdc17b0021) (w 0x209400846d99042 0x1bc641680108ddf 0x4237ac7e50021 0x1e9400846fd9052))))) (q (q (q (q (w 0x26004818a8023 0x62a006c00d0315 0xd2429c400f801e 0x152429e418b8a82) (w 0x14f623a8a9a8a73 0x28fa360c3e50d81 0x276c4a8470f8132 0x12742608ae88e4f)) (q (w 0x1cce1ae83fe8e53 0x2c7a39bc4ab1609 0x1c7c380475d8776 0x5fc2c686008ecf) (w 0x29943bbc5dd043e 0x1e0e08e8b008eff 0x17b432483370c79 0x245450589cd0ef2))) (q (q (w 0x5c23c2c65d15da 0x29423c5c00d0012 0xc3c19d4799823a 0x1e9616c83bc8f3b) (w 0xcfa3f2c391131d 0x15e44c7482185b2 0x17410048258aee 0xc0c10c82009053)) (q (w 0x245436d482d860e 0x192c47f84da92a3 0x245457687870e3e 0x276e372833c91ff) (w 0x299251fc1550991 0x16c1e44ae98baa 0x2c0620283ff15e7 0x17ec300821f0bb9)))) (q (q (q (w 0x195411085da963f 0x2cae09383029653 0x102421b88e70bdd 0xc6e18d866c965b) (w 0x2cbe47389f90679 0x28aa598c951067d 0x1641004b33843e 0x2cde36d833c966b)) (q (w 0x2ce619f89030c81 0x17fc2fd82430ae6 0x3c00488049677 0xda41f94b3d801a) (w 0x11641d9407180e2 0x55458a863c967f 0x27e4325878d1202 0x212c30b850109c6))) (q (q (w 0x15d4421835b09fe 0x136a3c6c8451092 0x25ec1de4985930a 0x1f1c2d882d90c8e) (w 0x14bc3c6815514ca 0x185c28087e709c6 0x210c1ad84ff1096 0x27e451e83bc8f1b)) (q (w 0x1f9c271862f14fe 0x13fc42586170a02 0x1e363c6884306b6 0xc14180812d0509) (w 0x28f64a8833a92f7 0xc4c08e89850c95 0x18342c98646930b 0xd022c9c9cd09b2)))))) (q (q (q (q (q (w 0x10125a0c78f0dca 0xf2402d8005070e 0x1e0c30484da9687 0x9ac30847838c96) (w 0x23fe57688ff0d0e 0x13c418e897d0c95 0x86c2ef497d8c2e 0x1b943d287c6968b)) (q (w 0x192c473878f02be 0x185c278831d12fa 0xcf43678b2c8f1f 0x239c48a86db0ebe) (w 0x112c3c7884b086e 0x21243c681510fce 0x5b2225c78d0a66 0xb6456646cf8052))) (q (q (w 0xc743be863e8f4b 0x28f23bec61709e2 0xb6451ec6550612 0x5443f3878f1096) (w 0x112c262847b0f8e 0x1e34421835b1092 0x15fc33587488897 0x28f651e884a965b)) (q (w 0x18fa5a3c5cb1639 0x1b943bc833b152a 0x21125a4c71b0e26 0x3941b288330c5e) (w 0x212c5a4848b0912 0x5543e382d90f4a 0x1ad441c84570e6e 0x171437687588e6f)))) (q (q (q (w 0x5443f34b498422 0xb6448a86db077a 0x165a5a5c1550f8e 0x172c31e88470aa6) (w 0x195c1f786150b62 0x1c418483b30caa 0x1de429587050676 0x2454576893d0db6)) (q (w 0x2d2c425862d108a 0xb6422c88031082 0x111c3d381550f8e 0x1cdc41d85330812) (w 0x1e3435a883908ca 0x1e5a038c84306b6 0x21142bb83610736 0x1c401c84b90c5a))) (q (q (w 0x1e9c20481550f8e 0x1cdc41d8533088e 0xe63c686b51072 0x1c634b87450afd) (w 0xe6e321815113f1 0x172c3068537108d 0x212c32a86570c2a 0x1a1c19d83090736)) (q (w 0xe6e48a8aed0db6 0xe6c2a9c62d1089 0xe40aa87c705b2 0xe63c687371076) (w 0xe6e16c87a51479 0x131423d87378f8e 0xd6c2258039093a 0x2b6201cc78d1086))))) (q (q (q (q (w 0x185c29b8913142a 0xe601c883c8897 0x2c9c47382d90ec9 0x14cc0aa81570f8e) (w 0x146441c86b51092 0x131641e8ac50aa6 0xe426284bb1589 0xe63c6884306b6)) (q (w 0x263a262c4f11309 0x2cc22a9c5c10b7e 0xc444d9478d85b2 0x2ccc2fd47a585b2) (w 0x285637d836e930b 0x17f251ecb290ca1 0xc443c84b278b9e 0x13c408e87829653))) (q (q (w 0xcfc33985f08f07 0x20e428c883c9667 0x239c41087c69697 0x195a5a6c15b1043) (w 0x29544df4b4f8546 0x2d343f3878f1096 0x10ec424869f0dca 0xe41aa843d07ca)) (q (w 0xa8e151862a887b 0x1b944dfc15d1699 0x2d363c7869f0fce 0x1f9c5a8c24312f9) (w 0x14cc1f385050bfe 0xe45a688490876 0x140c21e8532969b 0x20f401c8b4d1096)))) (q (q (q (w 0x15cc493863a887b 0x249e30b85cd0bf6 0x195a5a6c3bb15a5 0x169a151c6510546) (w 0x8242e44b5387be 0x2cf25aac59d0b2e 0x2bc432b4b3d9086 0x6c1b84b5789c6)) (q (w 0x2d660e0857e86e3 0x1426284850b06b5 0x19b43ad450b8cae 0x2d76365883496b7) (w 0xa8c55ec4791579 0x2d8617684e096bf 0x1f1c0ac88e712ad 0x14a427584b70fce))) (q (q (w 0x6e40bb4b638a4e 0x24544ba8b6296cb 0x17125b1c413127a 0x2d9e323864b0422) (w 0x149c20a81530f4d 0x17163ab85c496d3 0x1f1a5b5c62d14c9 0x24f44ba84b716d2)) (q (w 0x5343f34b69959e 0x12dc3e38b6d89d6 0x2b7c3e34b6f96d2 0x102420a87a702b2) (w 0x240449e89750a52 0x1f9c34f87970dca 0x2d8c4248b6909d6 0xe742fd4b6396de))))))))) (q (q (q (q (q (q (q (q (w 0xe9c2fe4b698742 0xdc41f74b6f8bfe 0x5c1fa437187e2 0xfba00bc367091e) (w 0x18fa1b3c3d5079e 0x1d145acc63b16b2 0x2f422d47458d3a 0x20f25b8c60f0c1a)) (q (w 0xf6c2e34b6396c6 0x171e2ba85eb0be2 0x2dce1ed83cf0b2d 0x14924b7c96f0a49) (w 0x2d9a5bac33b12ee 0x2dc25b3c6ed0eb2 0xc9c10046b38d66 0x10242fd4b77860e))) (q (q (w 0x2dee14c828496f3 0x2dfe1838b7d860a 0x2e061d283ab12d5 0x2e0e0fd812b0609) (w 0x3be07c80ef1009 0x10ec21e849d124d 0x3e65b1883f0072 0x1f9c5b18151107d)) (q (w 0x115c4258617098a 0x249e41a883b107a 0x1924301c5b10c05 0x1f9c47d83370486) (w 0x18ec48b815b0ae6 0x185c299849d0992 0x240401c843b06aa 0x2e1657689cd0f2e)))) (q (q (q (w 0x138c41e84571699 0x20fc07c8847170a 0x1cda07cc83b16c6 0x1104299849d098e) (w 0x23fa39bcb63107e 0x20f422b873709c6 0xd4431386171076 0x3e6425892701f2)) (q (w 0x2b32313c3650911 0x27e458b4737962a 0x5da47fcb2f161a 0x7cc2ef492784a2) (w 0x23fe4df88fe961b 0x26fe424869f0dca 0x3e65b1883f01f2 0x2c362d78b0d0b4d))) (q (q (w 0x1cde24e84c10e6d 0x14cc220843b0071 0x2c5447f8848962b 0x3e434f86e50e6e) (w 0x3e64258b63107e 0x191c12185730c05 0x24044e6833f0c7a 0x1a7c3cb8aed0dca)) (q (w 0x143c0ad87c705b2 0x14bc21e834f06a2 0x185c5b1883f0a5a 0x3e44df84e31096) (w 0x249a07ccb63107e 0x245c19f86ed0c36 0xb642be857b14c6 0x200c41b8841161e))))) (q (q (q (q (w 0x1b943cb8901122a 0xd5451f46038d3e 0x1cde5b1883f0072 0x15cc3cb89010e51) (w 0x14c407c85d50bf6 0xcfa47fcb63107e 0x180c16c87290bca 0x240426087c7093a)) (q (w 0x180e34f86e50f2e 0x10f439b88ff1092 0x2d8c41f80390796 0xb6430a8916887b) (w 0x127426387c70736 0xe6e5b1883f162a 0x1ca60aa81571041 0x212439bc69f0dca))) (q (q (w 0x10f45b1883f0736 0x2c742c087708737 0xcea21ec5cb12d6 0x167416c81d50ed2) (w 0x20d40aa85370f8e 0x18b408a811d108a 0x14ac372883b09ba 0x2bb434f84570e46)) (q (w 0x138c1dd8b4d127a 0xe6c41e85070fce 0x1da607c8b63107e 0x208619f82d91609) (w 0x1b945b18729107d 0x211c21e88490d3e 0x2654281852f0ed2 0x3e41f488430736)))) (q (q (q (w 0xcea07ccb63107e 0x1ca648b839b952a 0x169c2d783e71689 0x1a6435581e88ed3) (w 0x23fe48c85268d57 0x23be23c83e311dd 0xcf2493c3110675 0xc9c32b49bf8622)) (q (w 0x1aa40f34a3f8ba6 0x286c30641e78cc6 0x104c29346a98f2e 0x174c1968656952b) (w 0x2c3e10b8266960b 0x2c561a883550071 0x2cf2597cab512d5 0x19aa195c32b065a))) (q (q (w 0x20d45b081e508b2 0x139c2728b570de6 0x167440188371082 0x2cfa196c5970b62) (w 0xc444ec4b3d88a6 0x13ac58287e6967f 0x104c2944b0589c6 0x189e22b8626968b)) (q (w 0x24543958525107d 0x2e163cd862696c7 0x2e1e08d84ed0dd1 0x13ac32a832b0fcd) (w 0x88432a4b8989c6 0x2e362eb86529717 0x1e0a5c7c3b10e65 0x53c3f347838626)))))) (q (q (q (q (q (w 0x2e3c26c4b91823a 0x2e3e389897f0912 0x1aea5c9c5370ab1 0x201212cc2590d2e) (w 0xdba03fc08500fe 0xdbe2458489003e 0xa8a35dca0d159d 0x100a506c35b0ba2)) (q (w 0x243c2924b9580b2 0x1bdc20c869c921f 0x17b41028598972f 0x1bb40dd81770b6e) (w 0x186430d86410ab6 0x2c6c2ba841f0832 0x200c41b88411092 0x24543bc875f0a6e))) (q (q (w 0x2bb429587970e7e 0x1a7437b4b99908a 0x149c5cb836c9737 0x94412a866c972f) (w 0x1064379833f173b 0x200c41b88410a4e 0x1de453f863d0c36 0x18c448a86db0e56)) (q (w 0x21242ba84ad0966 0x149a5cfc62d108a 0x1e1c3238b6707ae 0x178441b88410e56) (w 0x212c2c88617122a 0xdcc1fb8b6a96cf 0x126c2278ad296d7 0xec41e280ef16d6)))) (q (q (q (w 0x2d9c2e585a7107a 0x1f1c25684b3093a 0x20fc5b18b9f096e 0x3e441c88430a76) (w 0x156c0108b9681df 0x210442487410aea 0x14dc24280f9106e 0x1e5c39f89150e56)) (q (w 0x211456784ad0966 0x64c2ad4ad38c5a 0xaa431e4b638af2 0x90c19f42a98ab6) (w 0x18e429384090c02 0x1b6c30782a90ae6 0x1cfc56987790e56 0x24543cb8a1b159e))) (q (q (w 0x20cc31688450a6e 0x2943d342a98c62 0xffc203843900d6 0xec41e683d3040a) (w 0x16f401d85970b32 0x1bec34e86970cf6 0xd74010836d0dee 0x186c31a85590ab6)) (q (w 0x12dc5698b630552 0x14ac56784b3095a 0x1e5c576867f0e7e 0x3bc4238537122a) (w 0x18c43168833108a 0x200c41b8841090a 0x29641f80f91072 0x1aea077c457171d))))) (q (q (q (q (w 0x100a052c83f014a 0x1fc40282a9878a 0x16f61f085fa87a7 0x2c4a267c42b099d) (w 0x2af41ad46bb869e 0x101237bc5cb1702 0x20161bd899315e6 0x2c7a3bbc3e10eed)) (q (w 0x1ddc53245bd8b7a 0x2a7e1ef8a9e8eef 0x1d1255ec4a50a51 0x1de4294863b0726) (w 0x7942ce47458e56 0x212c274883c95a7 0x20ea579c83f014a 0x1fc5114b138c5a))) (q (q (w 0x124c241407f87a6 0x117406c8b1b0c2a 0x10141e1837306b6 0x210c03f80890806) (w 0x29427587e709c6 0x14a420480f91072 0x245439589450f4e 0x20fa03fc83f1092)) (q (w 0x1fc42343d39732 0x2454395852907a6 0x7f203fc83b107e 0x2d5c2d385a9078a) (w 0x19aa1e9c5cb160a 0x15643ad84590042 0x17245b081e50ab6 0x17ec10488350ae6)))) (q (q (q (w 0x17542cb859d16ae 0x20dc1ff8b010762 0x20f427386431006 0x82642385370bc2) (w 0x9ac24b81230195 0x184c22e80d90c2a 0x1344201870b0c1a 0x17542cb835b0762)) (q (w 0x15642b985fb0b62 0x1024104835d06e6 0x14ac343873f0a52 0x2bb43cb872b0e46) (w 0x211c29b8915127a 0x21143b8807f07a6 0x1f9c41d88431626 0x2bcc41f883d09d6))) (q (q (w 0x3e441c80a509c6 0x148425985c680ff 0xf4c42489150ebe 0x164431688450ee2) (w 0x139432188371082 0x20e4052883f107a 0x14dc3a040d981f2 0x15d42ad4497908a)) (q (w 0x274c35f836d0042 0x21044248497071a 0x29427284e7106e 0x1cfc29b80f9107e) (w 0x20ca24bc8450f2e 0x113c23a8acb16ba 0x1f1c07a849b0c62 0x10ac218835b096e))))))) (q (q (q (q (q (q (w 0x127441e88430412 0x2d52104c8470a6e 0x1d6431a860d09a2 0xd742ac83950dda) (w 0x1cfc24b85e10412 0x1e5c391852b0d0e 0x211429b893d15da 0x1fc06c88470c5a)) (q (w 0x20e441b88411076 0x139c579864301f2 0x20fc052883d09ca 0x13845c888e680ff) (w 0x1cac372897f067a 0x1de431d40d98e6a 0x1afc3cd836e8413 0x3e441b884113a6))) (q (q (w 0x107c294449788ae 0xc2441a80d9092e 0x139c27186551596 0x115c41f80a509ca) (w 0x2c6429440d995e6 0x185424b841f0af6 0x139c1ff83b101b2 0x1fc41f80a509ca)) (q (w 0x154407c8839107a 0x1afc1b740d99092 0x18bc53f449793a6 0x125c2bd84d18c82) (w 0x139c27285510e26 0x210441b80f9014a 0x1fc22b872b1092 0x14a43978901107a)))) (q (q (q (w 0x36641f80d90812 0x1222385c3090679 0x3643a0c35d0f36 0x36641e807f08ae) (w 0x1c2a3b9c7190ee5 0x1dd42fe86e50486 0x1854195860d0b06 0x172c21985350cae)) (q (w 0x1f9c27180d907a6 0x115c41f80a509d6 0x3e441c883d00fe 0x22420240d995e6) (w 0x10243d3835d0657 0x1c6429489450912 0x212448a893d0e56 0x20e406c877107a6))) (q (q (w 0x20fc0528af301f2 0x36641e807f08ae 0x1c64294841f092d 0x212448a893d0e56) (w 0xf4e07c88371082 0x20ce1aa85d50545 0x2e2438585831335 0x1b943a286150caa)) (q (w 0xd74244871b0e26 0x20dc42088331602 0x15441e985e109c6 0x36405284e709ca) (w 0x2bcc03f883d08ae 0xf4e07c8839107e 0x122424b838f09a1 0x1cac39787131202))))) (q (q (q (q (w 0x20dc42084090a52 0x139c07c83d30aa2 0x115c41f80a509ca 0x19aa1e9c83d00fe) (w 0x2e4379832d0782 0x1224309801f06c6 0x1c8c29586870916 0x14dc49e8aed0e32)) (q (w 0x36442383d3108a 0x2bcc40188371082 0x20fc05284e509ce 0x36641e807f08ae) (w 0x1f1c0528b6d107d 0x20f403f80d9094e 0x102448d407f907e 0x366168866c814b))) (q (q (w 0xcfa196c3550bb5 0x1b6c29486410bd2 0x1e5c48a89751202 0x1cc42f843d3927a) (w 0x122a24bc425128a 0x115c3a044d188ae 0x115c24445e9880a 0x1cc630b8b1a8e17)) (q (w 0x1fa3a0c6171365 0x1e343e3474582a2 0x1cc2263c07f098e 0x2c544d3837b14ca) (w 0x210c07c883900fe 0x18b458d4731893a 0xf0c31687768f1b 0x16c43ca480387fe)))) (q (q (q (w 0x185c3c688030e62 0x2c544d384bf151a 0x210c07c883900fe 0x1f9c425883d09e2) (w 0x17a2398c49d0e8a 0x16c42ff88f50112 0x27e419e864d0486 0x115c5c786db0f0e)) (q (w 0x269c24e87311076 0x3e441c807f162a 0x212c41e84f11086 0xbca2f4c7450fce) (w 0x1e3c42446758cea 0x1fc3f3884b107a 0x2d442ff47318e8a 0x14cc2878b0b0e62))) (q (q (w 0x2c544d3883d0bd2 0x210c07c883900fe 0x17a642587450fce 0x131a398c9951419) (w 0x1fc424815711ce 0x17a44218b150e62 0x180c26444c780fe 0x2c5401c83cb02aa)) (q (w 0x2c02301c84900fe 0x131c301834f073e 0x20e403f8b15134e 0x2cea263c84301f2) (w 0x127426087c705b2 0x180e4218b15134e 0x61410e862b0cb5 0x180c264815f04ce)))))) (q (q (q (q (q (w 0x17542ff85fb039a 0x2c544d38039132a 0x20e403f85e91086 0x2e04580460381f2) (w 0x180c3a2c34f073e 0x1fc58a89a7098e 0x17a442180f91072 0x9ec35e86f2898f)) (q (w 0x1a7c372882084f7 0x1cdc03f460380fe 0x2b458746bd9092 0x17fc3b884050b52) (w 0x172c2c085870742 0x131c2998995165e 0x210c2f48b15134e 0x3e441c86bd00fe))) (q (q (w 0x180412186028e6f 0x1af439b8b010742 0x131c29989950a06 0x3e441c8b15134e) (w 0x1fe03f85e91086 0x1cb207cc67705e5 0x154a263c525144e 0x2cfa2f4c6210c3e)) (q (w 0x7d4182460389d2 0xf6423782908c3f 0x4f409d81bd041a 0xa460918808841b) (w 0xf6618e84fb13b1 0x5da237c45715c9 0x188610882d7051e 0x154a35ec1f7060d)))) (q (q (q (w 0xa42396c57b0afa 0x7ec1834291824a 0x13ac0a787e88e6f 0x129c429478d8f52) (w 0x1e3e07580ff0f92 0x2152401c4b7159d 0xb645ba48218776 0xc5c19d4835896e)) (q (w 0x91c331483f85a2 0x25a44df4841848a 0x14041ad49458622 0xf5c2e445018a0a) (w 0xc2c167833a8a0b 0x9141238176859f 0xc1414c83069337 0x24541878b3693b3))) (q (q (w 0x3c0068808941b 0x185c3064a2390b6 0x29fe16b866c944f 0x288a565c4eb15c9) (w 0xca41824a238012 0x2c16131823c95e7 0x8fa585c1f70609 0x97411e4b0f8bf2)) (q (w 0x2c3e2b38b0e9627 0x2c6654481b50481 0x215a58dc2990ca9 0x98c11f4b379292) (w 0x2d4604c8404967f 0x260426c4a1f943e 0x27bc2444b558a4a 0x4b440449ef89c2))))) (q (q (q (q (w 0xf841e34b57825e 0x288a5aec5af0b52 0x1c642684a2390b6 0x18b44e44b61927a) (w 0x2ce62ba8b3896cf 0x15bc0da4b6b8496 0xbc24c810896db 0x2e060e381b496eb)) (q (w 0xc025c4c1a70475 0x17fa5c7c305018a 0xf9c5324b91843a 0x2e6621883fe972f) (w 0x28125cfc5b10b31 0x231a5d0c17f04ba 0xf742244ba395b2 0x2e964b4833c8893))) (q (q (w 0xcd24d1c2c71345 0xc3c4d14ba78532 0x26d616389b49347 0x5c25d4c9b7067d) (w 0x5fc1014bab8186 0x1745388b19036a 0x26dc19d4bad9632 0x2dfa4dbc30f058e)) (q (w 0x9d44da4baf83ea 0x5bc0b682409763 0xdec0308b189767 0x2ea21bdc4050806) (w 0x9d41564bb5858e 0x2ee6187833c976f 0x92446284390f69 0x3944db4bbb8496)))) (q (q (q (w 0x2ef60cb822c936f 0x9ac13a830710cd 0x1f4407f87c4977f 0x2f0e1ae855e9783) (w 0x2f160cc819114b9 0x1eaa5e3c5370c19 0x9d43084bc9849a 0x16ae3b885aa9797)) (q (w 0x2e6e1a18b9b06d9 0x8a25e6c3e30899 0x92c5924bcf8d72 0xd242a08a5c964b) (w 0x15342fd88d297a3 0x26c41564bd38a96 0x8842ef4bd58db6 0x2f6630b863c97af))) (q (q (w 0x25c25edc249137d 0xc0a5eec10301fa 0x2c0844b7796ee 0x2f740a54bdf800a) (w 0x2ec60728bb097c3 0x2302525ca4b0c91 0xc743a04be3832e 0x2f9e12487b097cb)) (q (w 0x101233cc3770cf1 0x2fa62188b1f0742 0xe1a5f5c18d0451 0x102456e4bed8862) (w 0x2fbe0728bb495bb 0x5543d98ac70492 0x2fc628b81b102ae 0x1d025f9c095142d)))))))) (q (q (q (q (q (q (q (w 0x176432b4bf58956 0x261c4b583c88bb3 0x2cec30b857307c2 0x10d4581863f0c82) (w 0x2dac36f8ac91202 0x2b0c16c84ab067e 0x5545638abb0c5e 0x6c40ab87b30492)) (q (w 0x18540664bf78a2e 0x14c4255863f021e 0x1a2c23189a70a5e 0x2b0c36f8bf31202) (w 0x3941638197067e 0x1c5fb89a917e2 0x5545638abb1356 0x6c40ab87b30492))) (q (q (w 0x285424640cd8a2e 0x1b430483990cd6 0x8ac4d986410222 0x1a2c0ea83090956) (w 0xc0c48587131202 0x9ac36d86df060e 0x65c0ca89b5067e 0x26645f880e5058e)) (q (w 0x554563887f102e 0x6c40ab87b30492 0x6344cf43998a2e 0x52c15f82d900d6) (w 0xe6442a80fd0506 0x145c0ab87b313ba 0x2d40d88155158e 0x78429b85988733)))) (q (q (q (w 0x25ac2d888b708c7 0x261c2b984351676 0x2dac3a086411592 0x18bc56182d90956) (w 0x123628b8abb0362 0x24042468bb11351 0x2ee436d86df0e96 0x2abc1cc8abf061e)) (q (w 0x1ecc5638249019a 0x5440ab81550fe6 0x2aba066c5170362 0x22ea1ccc10301fa) (w 0x9d44d1448d8c2e 0x10d44c286009347 0x2b0c31782e2930b 0x15cc4c28ac916d6))) (q (q (w 0x1b7c48084ab0c82 0x1ecc5638249067e 0x334160815702aa 0x88c28b8abb0362) (w 0x197c2e18662819b 0xd406980cf0bde 0x354088810f083a 0x101c21783868b87)) (q (w 0xf144c2c1b10806 0x16dc10a49b5800a 0x85618c81db00ca 0xcfc36f8901120d) (w 0x1ecc1248155158e 0x15cc0d8851702ae 0x2ec61d08386942b 0x55456382d91429))))) (q (q (q (q (w 0xd45964a158362 0x4442e1834b019e 0x295c01b80d5021e 0x205c458855115c6) (w 0x23c023851710fe 0x76c5e840378956 0xd44a5859b0b2e 0x43c08880d3019e)) (q (w 0x261457183b114ae 0x15d42bc88b71592 0x205c01b8ac3136a 0x3340478047000a) (w 0x28540a887f31576 0x1a2c36d874b0956 0x240448386e11416 0x1ecc124833f0dbe))) (q (q (w 0x2b1c28b82d902ae 0x215201bc1b102aa 0x2b0c2e180e50c5e 0x10d45648b6b0afa) (w 0x1a2c5058907006e 0xcfc36f86e11202 0x2b1c12484ab05b2 0x55c0aa87f30f66)) (q (w 0x205c45881b102a2 0x334023851710fe 0xe7c1c340379576 0xb1c18e8bf4819b) (w 0x1fcc0aa8ac71352 0xe6428b81b102a2 0x140c1f082a28223 0xc1c0fb83c906aa)))) (q (q (q (w 0x51420189a3157e 0x26a406f8111130e 0x10140178bab0732 0x5545638999132e) (w 0x145c0d881510fe6 0x44655d8037158a 0xcec0c684cd0db5 0x76e163830f136e)) (q (w 0xcfc36d874b14d9 0x7540fb8243116e 0xc45618241047e 0x76c55f89dd17e6) (w 0x2b1c0a887f3058e 0xec420281b102aa 0x52c08a8abb0806 0x266428b89970222))) (q (q (w 0x1dda0edc037158a 0xf7c1f082690cae 0x7ac15f83c90392 0x8fc17e82fb03ee) (w 0x2fcc1bb80310482 0x52c202840313ba 0x55458b8ac68697 0xd2c3f98abf061e)) (q (w 0x2aec0ab81db10aa 0x4440d881511356 0x2b144cc8517132e 0x2a042d44399806e) (w 0x14cc287896b04d2 0x14d41e4823d0362 0x157c1a78351073e 0x6b456183871762)))))) (q (q (q (q (q (w 0x7541208a89031a 0x1b6c48e873d05e6 0x4c418780070732 0x76c42a834b157e) (w 0x26ac088814b022a 0x6c40a887f302ae 0x2b14202835d0806 0x145c01b89971576)) (q (w 0xaf45ef41119332 0x17c030814b0482 0x26644cb84030222 0x145c55d8037158a) (w 0x2ce2088c1b102aa 0x6b456182d90956 0x2b140c68bef10aa 0x95c0aa8ac7006e))) (q (q (w 0x2aec08884351592 0x6c428b81570f66 0xd2e328898683b7 0x15ec30a85b10bd2) (w 0x282c483863f0bde 0xcfc36f86e11202 0x9a40db82d90956 0x76c120823f042e)) (q (w 0x10d42978ac904ae 0x1ecc56381110812 0x2b144cb815702aa 0x22c440b887f006e) (w 0x2aec4cc81b10a2e 0x18c0328a5c806f 0x44629b860e80c7 0x76e2d483e10b5d)))) (q (q (q (w 0xca1ccc36507e5 0x105c2f843818702 0x170e5f18856899b 0x16a2483c31d0fe9) (w 0x504287494b8b9e 0x2f5c18249858a66 0x1a7a4cbc1db0b52 0x26d618886d18da2)) (q (w 0x21c400680091319 0x340048982936f 0x1d9e3b383f0942b 0x240b7816d0475) (w 0x15c3674a5d801a 0x26da367c23d0476 0xa1417f49b7801e 0x13c432b8862957f))) (q (q (w 0x7d40b74b2d89c6 0x2f4609783049673 0x29725ebcb8f0d9d 0x2f5c1824a5d801e) (w 0x25325f1c1eb17af 0x2d0618e84f11682 0x2fbe329847d0c55 0x292c31e4bf18cae)) (q (w 0x18041f285dc9497 0x4b40a545dd8bfa 0xa0c1814bf581d6 0x243e487863e97ef) (w 0xc025fcc6cd16b9 0x71411d4bfb853e 0x2fbc51f4bfd8392 0xc025f7c3270ba6))))) (q (q (q (q (w 0xc9c4bd42b5856a 0x2036406862a97ff 0x300612081ef14e1 0x16a2601c5d71741) (w 0x2fea602c1ef0ba6 0x71411c4297852e 0x203431441c58392 0x1054212889a901b)) (q (w 0x13a4275880097f7 0x4bc096898a980f 0x173c5024c0990da 0x12dc3e04c0b830e) (w 0x303e25b87d2981b 0x1faa608cab50c01 0x2cb2609c86d09d6 0x172c2fe4c158b62))) (q (q (w 0x35607180d4982f 0xfc260cc3bb07dd 0x24c0a54c1b8776 0x13a45724c1d820a) (w 0x414015814a95cb 0x1fcc27d88ba983f 0x209446e4c21980e 0x150c30b861b105e)) (q (w 0x309630b87be9847 0x2afe17f80c3157d 0x217238bc71709a1 0xf9c2ed4c278a6e) (w 0x30a619183008bb7 0x16ba615c1f716b9 0x14e42b84c2d83ee 0xd3c1a8850e985f)))) (q (q (q (w 0x283e6108a0e9863 0x176e32985db0ca9 0xce2619c1af047d 0xb411f4bd597aa) (w 0x26542864c35804e 0x30de23e850907c6 0x1dc461cc1ef1295 0x1f9261dc27f001e)) (q (w 0x82c0de828f07aa 0x17b432486470bd6 0xb4c25c85528fcb 0x16410142d385b6) (w 0x15d42f642db847e 0xea61fc24b187b 0x14a41f98397002a 0x10ca00ac4150152))) (q (q (w 0x143201dc5cb169e 0x30dc32b40a987c6 0x1c141f843978ca6 0x143628c83bb127a) (w 0x194a5a7cab50a65 0xeec26e4c378b96 0x310e222835a9883 0x180e28f81b10c05)) (q (w 0x100a622c1e10b31 0xcca623c4370116 0x2cc2198c331030a 0x249432e4333858e) (w 0x12ac3e549258a6e 0x1f2431887d09893 0x313625587c89897 0x1f122c7c3a70b1d))))))) (q (q (q (q (q (q (w 0x6ac0194c4f8956 0x1f52628c0930206 0x1f42629c4a50956 0x315662988a1096e) (w 0x25c262bc3bb11c1 0x16411d4c598c62 0xdee048837a98b7 0x8fa4b2c1f912c9)) (q (w 0x1dcc3094c5b98b6 0x8fa3b9c45709a2 0x316262ec1cd038e 0x2fa262fc12f025a) (w 0xf244784be9869e 0x8dc1834c61869e 0x318e07e82830296 0x27ca500c08d1401))) (q (q (w 0x3196245848f06ca 0xc0c18281f51755 0x138c36185ee98cf 0x3ac07888088d87) (w 0x1b362a486cc98d3 0xda29dc5490a75 0x87c3604037890a 0x2a9e0638aa68d83)) (q (w 0x2db25eec10717b9 0x18bc5b34b6d8062 0x31a60798c6896cf 0x1e2a3c7c0fd0f1d) (w 0x145c268478b801e 0x300e0c38c0289a3 0x189a3aec5190eb9 0xe943a246278a32)))) (q (q (q (w 0x1d164ad8be0874b 0x2e125f0c18517dd 0x141bd4b858a32 0x2fbe0bf8c0a86f7) (w 0x154a00bc51b002d 0x145c4f745538a8a 0x1cb62a1872c93df 0x2f122f4c5450bd1)) (q (w 0x150c4124bc582ca 0x302e30c8c22904b 0x525a2c5151689 0x145c38540158a2a) (w 0x2a5628a8a948e17 0x2eba5d0c1871741 0x14645a64baf8016 0x10f61a7843c969b))) (q (q (w 0x2d02611c099143d 0x145c0774b4184ae 0x31ae2b5877081df 0x21e24dbc871136d) (w 0x1ac52b4c6d946a 0x31be108898e94af 0x28a2638c5370ab5 0x840ce4a29800a)) (q (w 0x227420a87be98e7 0x1e8420a87ee98eb 0x31e610d820298ef 0x31e263dc5a300c2) (w 0x52a63cc23b18b6 0x2fb45564c7d857a 0x153458e4bed948a 0x17f263fc54906ae))))) (q (q (q (q (w 0x2372640c54b0a9a 0x6ca641c89d06ca 0x2e820d9c1810c5e 0x130e11082190986) (w 0x32160d681a31409 0x321e6118c61070d 0x27ba644c0610cc1 0x322e201835d0762)) (q (w 0x5ba646c05d0d9d 0x15d446e4c8f81fa 0x324e31888a69923 0x32562d3806103f9) (w 0x25433c4c978b52 0x3f40818bb29933 0x1844eb89e69937 0x275e522809915c6))) (q (q (w 0x32763da84171121 0xafa64fc45713dd 0x25c52c4ca1850e 0x1cac38984d09947) (w 0x284c0548654994b 0x16a40ed85de8153 0x329e0078bb28bbf 0x32a60d58103057d)) (q (w 0x32ae00283c50cc1 0x2282656c0fd0295 0x1672657c8af09a2 0x17dc2d34cb18776) (w 0x32d60fb8bd69967 0xafa65bc1ef0475 0xfe42d34cb98346 0x3041814cbb8bfe)))) (q (q (q (w 0x32fe2eb8656997b 0x2e32660c4570c19 0x2e6a5c6c5d7101a 0x12c41694cc38962) (w 0x331630b88d685a7 0x3400786171311 0x5ca663ccc50012 0x1524004800d001e)) (q (w 0x332e13e878a9993 0x238a666c00f02d9 0x81c0f34ccf8c2e 0x1a6e34d86d699a3) (w 0x1b5e23b84750549 0x2c42626cc4d10a5 0x15d431e4cd38a6e 0x33c069806299ab))) (q (q (w 0x2792067c13d0276 0x279209dc94d0ec2 0x9f417f47619416 0x20c1204cd78642) (w 0x336e5ce86f299b3 0x14f629e8aa70ca9 0x14ca553c4ab09a1 0xa5c4bd4cdd8992)) (q (w 0x2fc4196862a99bf 0x176c150832d8bb6 0x335e0958cd699c3 0x338e196821f17e1) (w 0x33962ef821f0b51 0x2892673c27d0659 0xc8c18147898f12 0x24f438283f499d3)))))) (q (q (q (q (q (w 0x33b63168ac699d7 0x1f02677c24912f9 0x54430b82c9146a 0x138c01b81b11896) (w 0x1f1c5438c4a99e3 0x1e7c2028b5100d6 0x1f844ca837302ae 0x1f6401b8ac719e2)) (q (w 0x14bc67687db0362 0x2f02543cab90362 0x1f125e0c485020a 0x1f12676c0fd0206) (w 0x243ec800d001e 0x2437e4cf18fb2 0x33ce467800f001a 0x5ba67ac1eb171d))) (q (q (w 0x204267bc00f0012 0x2254007800d0012 0x225c0cb885099f3 0x33f629b88b499f7) (w 0x33fe44883bb115d 0x340642681e110bd 0x6c443688030f95 0x262c27589829007)) (q (w 0x244c54d038dea 0x2eda682c00d001e 0x306c428493f927e 0x340084c1b90be) (w 0x341645f8d049a0f 0x3400780090ddd 0x65c5db4d099196 0x2f3e5e7869e9a17)))) (q (q (q (w 0x1d961258765187d 0xcf2686c0930481 0x13c0f44d0f8496 0x5da0f4c2ef05e2) (w 0x34462a381bb0526 0x2f2a689c719195d 0xeec46c4bcb88ae 0x34561f983f106ca)) (q (w 0x2c12598c2c91661 0x19d426e4d17810e 0x34660d2823e8ceb 0x192268dc4f30dd9) (w 0xc5c18d4d1d8c2e 0x17b420c8c6e8637 0x8845eb4d1f8be2 0x13dc27986f29a43))) (q (q (w 0x2bae2598aea9a47 0x68268dc4f71a35 0x66114822b0032 0x18ea0d0c01d033d) (w 0x347e68f84ad0c32 0x24dc186830b14fd 0x25c253fc24b067a 0x1a8c00c4d258252)) (q (w 0x11c44894d278cc6 0x12b43518acf0032 0x1a7c37986630d72 0xcf40f08a7f061a) (w 0x6649b82d705a2 0x34a619383231029 0x1b1626584690d89 0x156a695c2d70aa5))))) (q (q (q (w 0x31ce2ba8b1118e6 0x1662696c1f90479 0x2444b84d2f8ea2 0x25c0d5823e9a63) (w 0x171634c85c49a67 0x1a662d98d2f0cb9 0x205207cc0f90d3d 0x101269ac26104ba)) (q (w 0x227a69bca6516d2 0x116c3094d3989d2 0x34f60a88ac09a77 0x6c269fc2570999) (w 0x10543d84d4182aa 0x19342ca84dc9a87 0x6c462a891a9a8b 0x2b0457c4d479142))) (q (q (w 0x352e278889e9a93 0x305a6a6c39d0c01 0x193c5b74d4f8b06 0x336e20c8cda9aa3) (w 0x198a6a9c0291701 0x9d44344d558d46 0x5440d84d5790a6 0x356e372869f1ab3)) (w 0x5343e882c70676 0x356c19f4d5d90a6 0x356e3e882c70486 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,479173073410974450647488144720672986374158),(11,103375480398456633684475911),(12,2305112756213605677751761233267622422596047890674899869730),(27,778327),(28,1013422079767593006),(29,1139543212648267957),(49,16616688715103144019930474951534026758),(56,2271889873848535090615370251567138),(63,11677712430),(82,114905475432536),(84,626471413208844988087312547984),(102,1035947225669755014),(103,3166841946425577600608726120151796729356886022),(106,25577393810342749760629556947743772732714110763015),(108,15089887043596184780834),(119,124829265653040831970082903),(124,423371354281426970),(136,1666395640982986802),(157,37783101309053563100954672),(177,80273610948643),(182,91819019944070),(183,94018043199622),(184,98416089710726),(185,124804368777350),(187,14905419600110310195234),(188,92918531571846),(189,95117554827398),(190,99515601338502),(197,194620672491619),(206,10846928735012546469894),(207,10847144907794660253702),(208,10847144907794660253719),(216,1835103),(217,824258249289425030),(218,1035927981128999046),(226,833262149740863630),(237,129207784546474),(243,2028384577127457100133599765872650),(244,777516413555760094553181634604),(254,837765199746654346),(255,1053944579064430763),(256,1053937981860438154),(257,1053944578930204810),(260,226507180802136),(262,25942769225122153660684405521167855167062856146970),(266,1032476148866230692937556271121),(300,2271877479334687806636249575604240),(317,16617053857906804222975521130776256530),(322,100067639189650),(323,102266662445202),(328,819741454247182390),(330,126034796609696959604080660),(331,102816753819818),(337,139104060408020),(340,1058460275534053515),(346,846779546699489450),(359,175925820301337),(361,2535581007852255633105575079067673),(365,70729023428980979902275750),(368,12416630957),(369,12416630936),(370,175925618925585),(374,916185040805901156987932467227),(378,423370803921633306),(397,15089999657227509891106),(405,114363102445713),(406,9335133493863080427692),(408,138551150198940),(409,51680737886233),(421,9003074078442961993823),(422,14794739153262386675778),(435,12322848430735546228806),(438,12027664488512367419398),(439,6937391252185562137352696987500616),(440,6775131975356348764950071230414920),(445,7933036814229268979851),(448,4665484109443757495728421985124487),(459,9335115476167445512380),(460,100949106390486919353589774),(461,1441290983744380984),(466,1139543211440201929),(468,2564878375396853967686837950728964239877324935),(473,2028466290842674116885172300431366),(476,3187027),(478,175930249510941),(489,508960090515767352),(492,4612122919274195320861),(534,1026937277300465809),(537,1139544862318485724),(542,9335137998013806002377),(548,8265082710607321956496),(549,4612194984016065790026),(557,12470404365078758055954),(561,13355929156956256165935),(567,3579082731499056455706),(582,16912392282),(587,34155991763781452579602449),(606,138552290484302),(609,8892181924474703437997),(610,37783211930970660580843549),(611,4612122919274464084028),(614,13577312602188029493265),(615,1085492868750647503),(616,1540281106246066198),(640,1026944424931295389),(642,13429788193594314203180),(644,1139536064882999453),(645,9335115476166841434269),(646,481935193277063182),(654,14462679751585358856270),(661,3416427),(668,1917155),(669,1859799),(670,1139526716819398811),(681,2535581007851665260734022372622370),(694,15235342503),(703,13282160193960348811304),(708,131957033582792),(709,131957033582760),(710,128108541313192),(711,131957033410728),(713,69293514628534381390640472835958202450),(725,1062978720112394410),(734,9298244509318241714379),(737,8486511180284925698087),(738,2271899778577775211286597128749090),(739,500916249433730844048614312445708524388418),(740,13429788193594314162220),(748,1139531665762648237),(749,9335151511563211866284),(750,9298244509318241452204),(751,9298240006267967209642),(756,309520375071023889232731373602),(769,4612122917624927969328),(783,846779546028163211),(784,14905460158896376586274),(787,12618036867212637823055),(788,16913440948),(789,16443408564),(814,3473502),(815,14351864145614343323654),(816,8486466158039661658246),(817,14315123789751604543522),(818,837748151007264784),(819,1612347497383510054),(820,14942159955973048975366),(821,15089733908562725388294),(822,15089887040847405711394),(823,32644945174212514352021530),(824,1896046233139953702),(825,3023169),(826,232760536037143348928926007322),(827,3547451),(828,1085481323139809415),(829,3350793),(830,3318031),(832,3481873),(833,3547409),(834,3186967),(835,3416435),(836,3318039),(837,3449113),(838,3547417),(840,3416349),(841,3514653),(842,3547421),(843,14499591230488700059682),(844,4612194984015730294826),(845,11695686131284848214050),(846,14499591248083033849922),(847,3539038),(848,229255959691314),(849,3186983),(852,63778251849810),(853,2150183021712667094620374800023562),(855,3187043),(856,265743168031662106),(857,61479147812184012576028156833982644290),(858,1085491220020134095),(859,2482270),(860,3547439),(861,8671005660219488985293),(862,1058448728716075162),(863,3187015),(864,130307833077937),(865,111230510303786039700488240),(866,2028476197083329784508317662986258),(868,3547447),(869,1666385743700254775),(870,1859767),(871,792729753094414482),(872,423371354281492522),(873,3416379),(874,83568923975735),(875,7859263338288086687922),(876,80273610948709),(882,3547457),(883,14647165200672710262850),(884,2028448957264014187361744988487686),(885,3318099),(886,14942313105852063088706),(887,1035908187906162790),(888,1080944184179867760),(889,15052993570294320398402),(890,702641815480746012),(891,9335137998015148269772),(892,1085497268072218825),(894,1053922586415644778),(895,3383631),(897,3481935),(898,3514703),(901,1540281106246066246),(903,8634008574435555172495),(905,3383639),(907,29319919527921814285770774),(908,3514711),(910,129207784038539),(911,3416411),(913,3514715),(915,1008923976758067258),(916,11807055738832425779256),(918,309519165997612314212440637474),(920,9335110972568891982024),(921,114363102478407),(923,1058448728715903115),(926,3383655),(927,3449191),(928,68725382807608),(930,824243403734728790),(933,3383659),(934,1044962122311188519),(935,1414162722278686746),(936,3481963),(942,100949254004974105169363023),(944,15680295474736128458800),(946,508966138433437743),(947,12802463769505168965646),(948,9298240006267967611082),(950,21475287088),(951,138552827355222),(952,1884387),(953,29622150978320222617223190),(955,623994626214575619725585899720),(957,13577312602189237444625),(958,562999987106414621),(959,623994626214575619725585907912),(961,940939013525403954273120116765),(962,4612208498113818460254),(964,68725785722940),(965,1026919683100868776),(966,6715051743127529766928),(967,680124364347875382),(968,6308724784),(969,3383667),(970,563013732344250460),(971,3440734),(972,409860005442240541),(973,2809950),(974,175925820325917),(978,563013731001786393),(994,684627416971264024),(1010,34714767393885933500583382057903757640672481845282),(1025,1008908581313675322),(1026,8634116676221453066444),(1028,819735405792378934),(1030,134706013634740),(1032,927821796849270862),(1034,963869287847886934),(1036,1630433364417462346),(1038,569517102945257209550647640198),(1040,819713961355730998),(1042,259998541189180248672323338274),(1044,1053937981860438171),(1046,8633918497494601515146),(1048,1135006073687965820),(1049,139104395952333),(1050,436900847075950617),(1055,21475860533),(1056,14315123789751940145186),(1138,13429788191944845393964),(1139,95667176218673),(1140,12322934001327489499206),(1141,196819561537603),(1142,196819561537571),(1143,125359158403281),(1144,113813011112078),(1145,13577587343757813801040),(1146,131953073455153),(1147,1035951067181686880),(1148,1035951069798907993),(1149,68725785362461),(1150,1080987066072694873),(1151,53332622934096),(1152,3449209),(1153,3088705),(1154,63778654191664),(1155,1008892086827352125),(1156,175929444204561),(1157,3383599),(1158,13577312604388730871887),(1159,4280081525947692154936),(1160,4280081525947423653944),(1161,1693417239149863000),(1162,3383390),(1163,63777983365176),(1164,2891870),(1165,53332622901328),(1166,3383611),(1167,8855473062466563088465),(1168,131951059410991),(1169,3481959),(1170,481941791286280230),(1171,175930249535544),(1172,226507180802104),(1173,270242369075757070),(1174,3022942),(1175,508963938806399024),(1176,1058448728514674830),(1177,2515288693821595256373964144181282),(1178,11142297321521979711530),(1179,175929444204591),(1180,16443449524),(1181,1080949679992873053),(1182,3506270),(1183,423370804324392998),(1184,1080949679992578107),(1185,114363101986887),(1186,562982392235900954),(1187,113811266068646),(1188,193528408580176),(1189,1085496717980573866),(1190,14020088508102268911676),(1191,11142315338119512449038),(1192,2629726),(1193,2170465435547780508135207559380998),(1194,13577312593941759467568),(1195,15200626076827186233392),(1196,1013423728900579470),(1197,118209782169742),(1198,170427993702438),(1199,1441220604195176496),(1200,4169450606598625361968),(1201,596757225119620152176533700742),(1202,1062978716488294539),(1203,139104596893867),(1204,1445688469694529562),(1205,1139543212648366288),(1206,1139543212648317130),(1207,1715924790651093080),(1208,963850593868234838),(1209,9297816617319285096494),(1210,3514721),(1211,2892097),(1212,3449143),(1213,846779546498138282),(1214,68725584035869),(1215,3383643),(1216,2892123),(1217,80273610948698),(1218,76170628643448889009602715),(1219,138552827412575),(1220,1134987379708313724),(1221,1008886590141939808),(1222,837749804301860922),(1223,2028448957264014187371642338213922),(1224,9335079445721964486863),(1225,1040449725382910154),(1226,1139536065151606984),(1227,76171182131347188388020378),(1228,14362075215),(1229,14905419600110645796898),(1230,3481903),(1231,252227420206276622),(1232,102816283836459),(1233,265742616530984982),(1234,968387732895359118),(1235,1026944424327389391),(1236,117659958763574),(1237,15369683039),(1238,113810661916807),(1239,1693415589211209784),(1240,3383607),(1241,63777580482616),(1242,563001634427650090),(1243,837768498281513018),(1244,16980418780),(1245,3449175),(1246,3088727),(1247,175930249535536),(1248,113813011087499),(1249,423364756406321166),(1250,117659958689849),(1251,1396148323769171990),(1252,1008923976489705526),(1253,29319845722928921377816598),(1254,3416445),(1255,123157516910649),(1256,113811266068650),(1257,14315123807345938333762),(1258,16980418748),(1259,936862534228893835),(1260,102816485294234),(1261,29058629680),(1262,102814740168794),(1263,1058448728581857446),(1264,96217603424395),(1265,102816082477195),(1266,13577366650333239574576),(1267,113811198787734),(1268,1400652473420890154),(1269,1414163272303042586),(1270,270242369075724302),(1271,27506309415048039130251290),(1272,1040432130981970062),(1273,126450683011155),(1274,138548934582331),(1275,1035930179346415677),(1276,1135002774078464046),(1277,1135035759427665981),(1278,1612350795918393382),(1279,1053965465020031072),(1280,102816149790859),(1281,932347939015483531),(1282,8892393619499202773160),(1283,134702658117778),(1284,132505715417264),(1285,3481969),(1286,51681006321693),(1287,138553498763357),(1288,1135039063399211180),(1289,1080987070167130256),(1290,8412526040113757700186),(1291,1040445877024571527),(1292,1860019635412615194),(1293,3449203),(1294,8892375592454631850127),(1295,8634008580482332213386),(1296,1053956125546889354),(1297,819754099772031030),(1298,208915598639164),(1299,203418040549458),(1300,102265051635847),(1301,833263249520951440),(1302,139102985822317),(1303,1040449725315760270),(1304,25568968760),(1305,563013731270230072),(1306,563013731270197277),(1307,563013731605741597),(1308,1035927975893524519),(1309,3800281511003024400398),(1310,9335151511563212128460),(1311,1139539913106481325),(1312,968387732895285383),(1313,226506375364664),(1314,114363102478511),(1315,139100838338653),(1316,102816753819802),(1317,4612208495364770594872),(1318,4612208495364770857016),(1319,27649343544),(1320,265743167696117786),(1321,1080963428250878096),(1322,139104060407989),(1323,10334953487),(1324,936862532081139847),(1325,16617053857904989653505839888341221385),(1326,8412526042313250930856),(1327,68725987041368),(1328,206723823337528),(1329,206714092298296),(1330,8892393619499203035336),(1331,828762947891413043),(1332,203418040418354),(1333,1414163272303042602),(1334,1630361895893024810),(1335,1914088672417366058),(1336,8633913992245169733770),(1337,1396148323836420118),(1338,270248416993796118),(1339,529894860258115900105365585975),(1340,128656552321179),(1341,270248416993689626),(1342,1139543212648317098),(1343,123624471480764744660803618),(1344,130303873360014),(1345,103915594293390),(1346,1711436585663037499),(1347,121506236194840),(1348,96218677321870),(1349,96216797241383),(1350,1026944424662982860),(1351,129207784136843),(1352,94907133839717774592892954),(1353,9335115473968086614172),(1354,1585329197751697487),(1355,1058448728581857422),(1356,27649310768),(1357,16443408563),(1358,1085497267669557424),(1359,1026942225236975816),(1360,1693422185206972441),(1361,941366134929834134),(1362,3023159),(1363,1540281106178449430),(1364,129204361674891),(1365,1914089222441615402),(1366,113813011087535),(1367,963850593868234847),(1368,15369617503),(1369,927821796849270879),(1370,1085492869623087313),(1371,113261912252470),(1372,113259898986520),(1373,14362984543),(1374,1585320401457307728),(1375,56826413423925238221193367),(1376,963856087936098331),(1377,126458199326815),(1378,117659421892654),(1379,117657945497624),(1380,131955757547615),(1381,3579078226249758515226),(1382,68725785690168),(1383,53332622934104),(1384,423388948615282714),(1385,13355924648406880313355),(1386,563003285842837578),(1387,206724629602392),(1388,13356005721448725102666),(1389,1026944424662892697),(1390,132502963167313),(1391,13873392827815451885593),(1392,134702725243050),(1393,114363102093451),(1394,4612122917624928157722),(1395,206715166064665),(1396,76473450457222095885148360),(1397,1585320401457242185),(1398,3407966),(1399,563003286044213277),(1400,57128644842754463595454510),(1401,1139513521471725722),(1402,1855551773738893372),(1403,68009973379526243141140614),(1404,423371354281492506),(1405,423369154989801494),(1406,423386197420032025),(1407,114363102478471),(1408,1053956675907190982),(1409,1085491219147604103),(1410,1085463728873414798),(1411,8486466158589753508040),(1412,522479686094930008),(1413,1058449279075868826),(1414,76171182131347189529133243),(1415,8892380109248801398926),(1416,1612350795918622790),(1417,1085463729074946190),(1418,123709353738286),(1419,21475328025),(1420,8486322025257252274310),(1421,1139544860908757171),(1422,1062978719843991756),(1423,9298244509318241714380),(1424,1585381974309847128),(1425,63777580482585),(1426,1441214006856900633),(1427,1085496718383251629),(1428,68725785452592),(1429,103366643826845),(1430,71333560152741101678542877),(1431,76473450479742294387597524),(1432,6308683824),(1433,508963937866678320),(1434,1053937981860438159),(1435,12987516751868013969462),(1436,842269349062525062),(1437,1085497266527731768),(1438,247615513981987629636415406086),(1439,1085463728604979342),(1440,37783101309053011734274065),(1441,579425459516329135913662243016),(1442,1585329197751664719),(1443,9335137998015013961932),(1444,2271899778577775247328590166507581),(1445,113261375381550),(1446,481935743771099215),(1447,8892357587952868196564),(1448,114363102445743),(1449,1062978719844114637),(1450,29319919527921814285729866),(1451,842273196279382070),(1452,113652309221987349571502152),(1453,13466573562360965169186),(1454,1058470171071824010),(1455,139104060408025),(1456,423388398658183190),(1457,1612345298024587305),(1458,122105197364106410166902818),(1459,127008626122806),(1460,132506990485703),(1461,508963388647735343),(1462,109413622153383),(1463,132506990485680),(1464,111838108835818465202454612),(1465,1630361895557636173),(1466,896316391606640786),(1467,76473192009122789901680778),(1468,132506990739537),(1469,103916064104594),(1470,6899902037117254189202),(1471,842273197286178962),(1472,1049465169229701254),(1473,1058449279075721355),(1474,463920795304517711),(1475,136128400889713847613745612530154444308486),(1476,1040428282691272873),(1477,1139544862049927341),(1478,1139543209493823661),(1479,103366643761299),(1480,1085497266528559277),(1481,1612347497450889286),(1482,936862535503929483),(1483,72846267160997539205456072),(1484,1085481323207401670),(1485,247614002861602096447494873094),(1486,15089945614031377539106),(1487,1630433364417462314),(1488,1085497268004839597),(1489,896344759033901351275193958474),(1490,270248416456818714),(1491,1135011021960085660),(1492,252231818924048406),(1493,98416425255046),(1494,579425458483194356600140841094),(1495,842273197621723275),(1496,1049465171377447046),(1497,788210208669253766),(1498,247724370334785558),(1499,1396148323836420134),(1500,175925820260381),(1501,8265082711149895884847),(1502,11142297321521979711502),(1503,7600824254972618530867),(1504,968357492902936600),(1505,1612398074918617126),(1506,2089335797133173826439968242941962),(1507,1666395640982986834),(1508,6862837375892594237487),(1509,13651113082135461191735),(1510,8855446083207178027152),(1511,423364756406353958),(1512,103366643761291),(1513,15369633904),(1514,2213861520664204541990),(1515,846779546095444138),(1516,206716575481912),(1517,1441220604195102737),(1518,100615448510550),(1519,963870386017198219),(1520,139103993028781),(1521,846779546095444141),(1522,68725382774813),(1523,963849490866249775),(1524,9298244509316563935374),(1525,1360178899908419626),(1526,72846267097939447437975686),(1527,1085496718249033901),(1528,139104060145844),(1529,127007553347719),(1530,102814606057614),(1531,846779546565034131),(1532,8670996648620509708426),(1533,1080977166776803345),(1534,101716571013289),(1535,9334894774494990540970),(1536,6862977020473640075402),(1537,1139543212312354989),(1538,1139539913509036205),(1539,1134992874514653275),(1540,1008891537675518010),(1541,76170812664974430263853100),(1542,702645111263797276),(1543,83569394008153),(1544,8892375604000980631728),(1545,8264979100320718872634),(1546,56826228627673894269403165),(1547,1139543212648366256),(1548,100949253964441708053258310),(1549,6774904225824438227951665614864398),(1550,118209245298823),(1551,118210855911559),(1552,138548934877277),(1553,1053956125547159690),(1554,138548129734672),(1555,1035927977034801206),(1556,1139513522210095274),(1557,8670987641421523443850),(1558,1058470170803527855),(1559,1053969871657287846),(1560,138553297805468),(1561,1040428282691043463),(1562,96768768532615),(1563,1139544862318485692),(1564,1085496717980590253),(1565,4888642615820163868296429094371475),(1566,1657386792527913008),(1567,1657386792527913007),(1568,104576031423286146071388186),(1569,8892357580805304320145),(1570,13355929156955920621615),(1571,1013423729169260689),(1572,837753099548024890),(1573,83568655515672),(1574,963870386016690230),(1575,5608467799828595417175),(1576,891813343278465159),(1577,123155503587415),(1578,123159664853081),(1579,9298212923638247186507),(1580,824239005419749462),(1581,96768768655499),(1582,128104850071694),(1583,842273746035195990),(1584,1053956125748215946),(1585,6899906538517656977555),(1586,103371643502711450154688534),(1587,6936818041062713122950),(1588,84122774093878),(1589,1859751),(1590,76169189346985196162318365),(1591,18112759891526742782501747786997104674),(1592,1612347497450889254),(1593,886453928345502037371785691176),(1594,9298086833846011830353),(1595,7600761199081552486428),(1596,8744810635517526139046),(1597,130305752514731),(1598,100616522383502),(1599,15772459214),(1600,16175112368),(1601,9298194954321929101383),(1602,72846488521905530851418279),(1603,579425459516324614717687545990),(1604,69521130766643865874161798),(1605,4219253764885110406635521900691482),(1606,792729752087707787),(1607,824252750187544710),(1608,1135033558256984169),(1609,126456118952022),(1610,71335294344893546842390699),(1611,8707921672960638042284),(1612,132505044328583),(1613,824254949210833034),(1614,8265069165717538734161),(1615,3357703786016069435418),(1616,56221839838157080735432850),(1617,936862533691826311),(1618,1589820702147141654),(1619,564555066033151200969620537478),(1620,828762948696924295),(1621,8671005660219421343883),(1622,100615649910926),(1623,12618581870388051640342),(1624,13355924648408021327914),(1625,8892389113699277291697),(1626,1058449279075877039),(1627,1058442681200779430),(1628,6789226075725204103318),(1629,72846488553454369823391887),(1630,846779546229465235),(1631,1139543211641372845),(1632,1666395640378908759),(1633,2028461339686942996186841982640134),(1634,16913309813),(1635,1135006073687965813),(1636,124806650757288),(1637,8412557571359201657000),(1638,68915413320611904489603206),(1639,138554572185712),(1640,2028392006581302911773276692037642),(1641,1612350796187099206),(1642,1693417239149862968),(1643,6899906541816393212043),(1644,788223404419457159),(1645,18777373921608059924081185396179214370),(1646,68010194884602205730046104),(1647,846779546699481258),(1648,9335133493863080468652),(1649,9335133493863080427697),(1650,9298240006267967250602),(1651,626470204061502302892074623148),(1652,1139513522210095258),(1653,423381800648753166),(1654,824242304827080728),(1655,562999984354730001),(1656,810742502202212376),(1657,1053941280395296874),(1658,846779546028318867),(1659,8412526040113959207050),(1660,927840490828922958),(1661,8486430115490425069607),(1662,126451018653786),(1663,1008919573410086987),(1664,8633913996085943459883),(1665,8264843986837359870045),(1666,1008905284121591904),(1667,564555065922452710034360025104),(1668,1035926881885814886),(1669,11437445228900892729391),(1670,96218677297287),(1671,175929444237359),(1672,14905496164052754554914),(1673,15828315339213513621526),(1674,6774904233074746505169469876854798),(1675,132502896590993),(1676,792729753027199111),(1677,122408351372412926619615298),(1678,208915598770236),(1679,34349391968217660053135168028676294508652548915234),(1680,8744598960837414461610),(1681,123315045737123898500644930),(1682,64684431138816591129526358),(1683,411078048925814595148352666896638757109794),(1684,9335016375533689962582),(1685,2535581007851665260734022708264994),(1686,1058442681200525451),(1687,1914089222441812010),(1688,64685169089639385337479254),(1689,932345739992227975),(1690,8892294512816187367510),(1691,72846488530937471265529998),(1692,963839046244343894),(1693,916177786918906049288787607570),(1694,1013427569674379291),(1695,1657386792259280913),(1696,1253471),(1697,7895855035226115416143),(1698,63145347823023719496319548222385512474),(1699,1008923974476415056),(1700,64683287156919306226720818),(1701,963839045975851037),(1702,1085495067035623600),(1703,9335137998015349260457),(1704,9335137990316754706608),(1705,1049465169229701263),(1706,10884029392041627942946),(1707,963872587053187123),(1708,1286239),(1709,7896003687003596701751),(1710,963870386352209980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521674,get4 s2521674 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521674 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc26afc6150865 0x223417a841500a2 0x8ec035809903aa 0x198c0c6865f047e) (w 0x3840718253176e 0x2bec19986c90e0a 0x22843d8869f127a 0x21f40a8814f0362)) (q (w 0x9d416388131146 0x358e09082f49ac3 0x5343e88d5b1ac1 0x3574185830d10a6) (w 0x2b044f54d5b90d2 0x35226aec6db123a 0x214c0aa81b104ea 0x21a46ad87f1061e))) (q (q (w 0xb1c6ae833a9a93 0xc3c4298d490fa2 0x35264348d5b0fe2 0x2be26adc219065d) (w 0x53c3d84af984ea 0x23c45e684029abb 0x358627588fe979b 0x1f426b2c24b1651)) (q (w 0xcec3d882c702a6 0x1a7c372831117b6 0x214c43481b1115a 0x2f526b3cd491076) (w 0x35a60cb831104ea 0x9246b5c1570f61 0x28241f3835a9adb 0x24745354a098bfe)))) (q (q (q (w 0x784188895f0db6 0x35c60aa87d09adf 0x22b46b48d73858e 0x29ac4294d699ada) (w 0x257c36d891d0622 0x62c30e860e94d7 0x19ac334873b02ee 0x29cc0ca818f016e)) (q (w 0x75c4f58275176e 0x24743c98a6b03be 0x21f44af86db1362 0xc4442988131146) (w 0x35b46b48d730b22 0x35ba30ec8ad10a6 0x18744548d6d1ae6 0x352441d88531ace))) (q (q (w 0xab230ec869115a 0x2404530495f93d2 0xb2c0c782ac93d3 0x29860f088a893d7) (w 0x16c42d98a9d1155 0x2a7669c878894d7 0x1b4269cc4e90c95 0x2b0443446d183c2)) (q (w 0x1a7c3648d0a9acf 0x214c49f88689a17 0x89419c493f8362 0x1a7c36986e505de) (w 0x21a449f827515da 0x6c46a4883b10a6 0x77c6b1493f938a 0x186405d845b0cd2))))) (q (q (q (q (w 0x2bb4343860f0c26 0x14142cd46eb8dd6 0x42c0288d47164a 0xbd405b80e90cd2) (w 0x1d6c375818b03c2 0x198c33686890d5e 0x2edc4f5819502ee 0x2bec29586e50d92)) (q (w 0x342c13a8aed0d3e 0x214c40988a310fa 0x18743218d491076 0x24fc185830d0362) (w 0x2572028c9c510d2 0x3a60cb8c3f154a 0x5dc0c5861b0c1d 0x75c11446898e72))) (q (q (w 0x1bae2e585fe8d5f 0x92445587b1088e 0x29843adc2430496 0x9d449fcbd512be) (w 0x3a4455495f832e 0x3a632b85b10b96 0x22a40f08d6d0451 0x2574363899d01d2)) (q (w 0xc3c3f8850704ea 0x3a60cb895f0612 0x77c0eb86690d11 0xabc17882ef016e) (w 0x1b6c4d8891d0f26 0x21f4454875b0672 0x65407488131146 0x293a074c93f031e)))) (q (q (q (w 0x3a40f082ef123a 0x187402889c51aae 0x21a44298d491076 0x75e0ae87b081d3) (w 0xc3c0efc1510fe1 0x14443480e90c3b 0x3a623c8a0880a3 0x228418881b11539)) (q (w 0x310a23cc869115a 0x26422446c7887e 0x2e3412e84c28893 0x130e16e82df102a) (w 0x1d6e150829f0ca5 0x1f4462a80a515bd 0x228448a87790db6 0x14dc30940a58362))) (q (q (w 0x17fc5b78396927f 0x14426180a492bf 0x30ec0a081308987 0x8cc01d82bf0296) (w 0x22941308d350462 0x1440fc8bdd0c5e 0x317404384489413 0x1bac60b8a0516de)) (q (w 0x172c53e85a71412 0x144366862f114a 0x22341f5891a8893 0x24942ad8bed0c72) (w 0x165c0c681ab0762 0x14dc02885b118f2 0x1e5c39f8aed0a56 0xe5a1f5c8a71152)))))) (q (q (q (q (q (w 0x17fc5b78181065e 0xcec12183eb140a 0x5343f8830f141a 0x112448a80a50db6) (w 0x2294261862f1806 0x22840d8805110d2 0x227a1f5c8ab08f2 0x24544ab444989d6)) (q (w 0x282607689708987 0x9441858d5518e5 0xcfc19d853704aa 0x24543cb86db0e7e) (w 0xa9c40988a3114e 0x24ca530c86900a2 0xcfc61e841905ae 0x1d7c4ab830d0616))) (q (q (w 0x2a7648a87910db6 0x164443488131146 0x1f4462a8ae6954b 0x95c3bc87b102a6) (w 0x229c2ba8aa5122a 0x190c45081b10c5e 0x107c68f4aa580a2 0x31ca592c79112ae)) (q (w 0x94434b86a50a6e 0x14415388131146 0x1e5c39f82d105ae 0x1d7c3bc8b250362) (w 0x15d448a82d705a2 0x228c43e88a714c2 0x18bc45081b11026 0x11e40288aa51152)))) (q (q (q (w 0x24da1f5c83b07d6 0x325453e4a6192a2 0x172c11181850ee2 0x2e32552c3eb08f2) (w 0x169c03081fd0432 0x88c552877114fa 0x2a9623c85cb07d6 0x2a92222c4450df1)) (q (w 0x2a7237cc0510c5e 0x204c32185910496 0x22ac45388691146 0x228423c83eb0df2) (w 0x11a42924a9d8362 0x62c30c84ad0d52 0x106420f873b0de6 0x1b6c395895714fe))) (q (q (w 0x92c54e8551122a 0x21f42c886f91156 0x6c443488131146 0x172237cc3eb1142) (w 0xc2c16b8a7f96b6 0x1b6c3c8833f061a 0xd843734a9d922a 0x1d5c2ac888d08ca)) (q (w 0x15cc21c843f06b6 0x17fc5b787b10b92 0x90c12482450bfa 0x16742d883d1153a) (w 0x21f42f08537188a 0x190c40988a51146 0x2bb429588a703c2 0x21a40d887970e7e))))) (q (q (q (q (w 0x106420f8018887f 0x22ac125801992ae 0x245436d8779087e 0xa9c40988a310fa) (w 0x21a445081b100a2 0xb5c693443f9152 0x1ae4186830b067e 0x245434f87910db6)) (q (w 0x14415388131146 0x154443481e10362 0xbcc0ac8d66953b 0x1fc2552c86903c2) (w 0x19dc552830f02b2 0x9243d8869f014a 0x21a445481b1153a 0x1de400c40a5887e))) (q (q (w 0x6612589150db6 0x22aa21fc3b10801 0x1be445480a50032 0x21a440988a310fa) (w 0x22840d88051054e 0x24ba00cc3eb08f2 0x111428540a58aea 0x2bb4295859c87d7)) (q (w 0x56c3e844458a6e 0x2ca412b81d688f3 0x17120ebc8690032 0x1e2432483db041e) (w 0x20fc19d82d70ede 0x2ca448a86db0f0e 0xc4440988a30bc2 0x142e2c88869115a)))) (q (q (q (w 0x1ec416c815f0fa1 0x1fc412b86db077a 0x22ac0eb8b29122a 0x21a445680190a16) (w 0x1bb41b0855883af 0x11a44468177104a 0x2dcc3068a6b0b76 0x1dbc3c485370c92)) (q (w 0x1cfc41f833b05ae 0x1b6c3c3852b0d0e 0x245457687970486 0x229c0eb88a91652) (w 0x6440988a310fa 0x18bc43488ad0622 0x25f40ef41d780a2 0x18f20efc019113e))) (q (q (w 0x6dc2b985c505a2 0x90c1078a050bfa 0x19242d883db03be 0x1b7c4e68901144a) (w 0x204c45288a30dba 0x17842c888690622 0xcec16c8d7083bf 0xc4400c81df0a17)) (q (w 0xb4c6b841df90d2 0x240432489130c7a 0x21f436e86df139a 0xb4e2ba88131146) (w 0x26fc37cc2571ad5 0x1dbc0ef88ab05a6 0x21a445683110032 0xe3431d41df914e))))))) (q (q (q (q (q (q (w 0x16ec41286c50ab2 0x11a405e827116e6 0x2f1c0888a250c92 0x1d2c3c989cd1202) (w 0x1b6c36e86df0e7a 0x21f43b7850b0a6e 0xc4400c88131146 0x229c0eb8869115a)) (q (w 0x14431781df1152 0x16a410b8bee83af 0x34f443441df992e 0xb4e21a8d3684e3) (w 0xc3c16c84790fe1 0xf1a23cc33d067e 0x169c4b284350876 0x22aa285c5cb0bfe))) (q (q (w 0x11e4121850b0df2 0x21a400c89150db6 0x142e02881d70d9a 0x1fc42ddc14d0fa1) (w 0x1b1619f8a0d05b2 0x63444683691249 0x8f411d865f0132 0x7940ee82790cc6)) (q (w 0xbc416b82d103aa 0x90c30e833b05e6 0x21f457686d30d8a 0x229a0f2c8131146) (w 0x1b6c0f286c58c5e 0x21a400c8271122a 0x796028850b1152 0x35b400c847910d1)))) (q (q (q (w 0x20ec00c89150db6 0x26416941e583ca 0x6431788a51576 0x2a2c2ad42d380a2) (w 0x1b6c48e873d05e6 0xbc431e86070676 0x1b6c36f891d1202 0x1f4430e82d90676)) (q (w 0x2aec0aa82710132 0x229c2ba801910d2 0xb4c45580510c5e 0x34f450c427183ca) (w 0xb4e0f0833d0db6 0x22a431786cd03bd 0x10d42ff824305a6 0x14455d82711076))) (q (q (w 0x21a400c81e50c3a 0x864406896683bf 0x1b3464b85a9030a 0x22ac12582d31152) (w 0x144434861d03be 0x9c441d81d70032 0x29144eb83c883bf 0x9c62e585d5086a)) (q (w 0x95c48486731879 0x229c13888ab1ad6 0x77c2d880510c5e 0x5543e882d91576) (w 0x9c600c81d703ca 0x29444d986070cdd 0x1fc4560849d061e 0x11e655d81510d6a))))) (q (q (q (q (w 0xc3c4b1824305a5 0x1fc464c83750742 0x11e4283899509fe 0x10d44548b0103c2) (w 0x16c445285cb0baa 0x5543e882d91576 0x22ac3b286c485a7 0xb64138883b05a6)) (q (w 0x14443481550fa2 0x16c40f281d70032 0x1d84370401983be 0x77e30b880083af) (w 0x1fa20f2c0730455 0x115c53442718592 0x11e652f885485a7 0x276a285c2490ed9))) (q (q (w 0x14a418287350612 0x19be25285248c3b 0xc0c18382190669 0x246450785248ce7) (w 0x1be630b8a328d8b 0x1d861a183470921 0x1bca48cc0971865 0x127e251849f0836)) (q (w 0xb14251c253067d 0xc7e34d831e925f 0x336234dc31d0fdd 0x25c120496583ee) (w 0x275e2528ace92cf 0x2af24edcc771579 0x19bc4ed84fb18ea 0x1ebc20987bc9433)))) (q (q (q (w 0x10543dc4a6997f6 0x2a2e121879094d7 0x2a7648a86db05c9 0x13a4552c415111d) (w 0x8f255ec5250a52 0x1f2212dc1eb04b6 0x1f4a560c2c905b2 0xb643be4b2594be)) (q (w 0x2c9659287e096b7 0x8fa5eac4150f65 0x1e4212fc25f0346 0x3467b4bed8496) (w 0x270e0cb89c297df 0x2fee18e876f1465 0x24aa60bc4131235 0x32fa619c24900e6))) (q (q (w 0x13ac4ed4c3b864e 0xb243d4466f8cde 0xcf419d824913b7 0x1efc27487b29887) (w 0x1ffc18e88e298e7 0x3256376899a98f3 0x13d627c84f50de5 0xd1c43f8b4d110d)) (q (w 0x32fe18a866c89f3 0x1ff264ac2d11929 0x18ea66cc7ff0dd6 0x5da67bc5470a86) (w 0x1bb416882d7061a 0x342e21082e50f22 0x36627a80d90675 0x2d2224fc66d093d)))))) (q (q (q (q (q (w 0x2d26323864b07ae 0x23fc38f83cd09b9 0x349268fc4e715da 0x3c683412b8256) (w 0x1c242134d078012 0x1adc11744278dce 0x1c2618787a08d6f 0x1922692c24b1661)) (q (w 0x2cf426d4d278526 0x3c40be4d3789ba 0xb2425286409a7b 0x2b5622b8ad49a8f) (w 0x20526a4c3650abd 0xb244284d578642 0x359e1648a229ac7 0x34004800f0de9))) (q (q (w 0x35b60a988f49ad3 0x1bc26b7c1e11961 0x35c60068009001e 0x22c440b887f131d) (w 0x2344444898e9ae7 0x13a445b4d759056 0x4843344d7791c2 0x85c5f7411f823e)) (q (w 0x31c26bcc1cd0243 0x20842ce4d7b832e 0x335443b48218a6e 0x78446f4d7d90e6) (w 0x2f2443b4d7f90ee 0x118e23187fa9793 0x35c250ac00f1429 0x12dc3e74d7191a6)))) (q (q (q (w 0x28564598a149b03 0x360420a84b70f3d 0x341a6c1c5250a4e 0x1c642684d078f6e) (w 0x361e25b87e09b0b 0x1f2a362c51f0d89 0x13a463a4d89896e 0x361a6c5c5290a4a)) (q (w 0x22b26c6cd8309d2 0x362a6c7c7e1094e 0x104c47e4d8d9b1a 0x147c29285271b02) (w 0x22b43b7864a9b03 0x364e2e58c969b23 0x31cc45d8c0f1579 0x238a55ecd831b1a))) (q (q (w 0x7844704c0f959a 0x12bc3794d8390f2 0x244a6c6c419083e 0x244e48f87bd184a) (w 0x33326cac1fb0b5d 0x290a666c00d0012 0x13ac3f74a43922a 0x15d45214d97911e)) (q (w 0x304e609886a9b33 0x1336126892d0999 0x4423bdc5750ef5 0x2792496c8df199e) (w 0x93424b49e5884a 0x366e2d98794892f 0x22aa6b4c7f91ad1 0x29a26cec7df094e))))) (q (q (q (q (w 0x52a6cfc409080a 0xf7c53c4da1811e 0x2f0607a8bc094f3 0x3442676c0f319d9) (w 0x146c1cc4d1182ca 0x146e28c8c188733 0x2baa60cc0c31979 0x320450245158a2a)) (q (w 0x2bae0c28b8c940b 0x33420f3c16703cd 0x4b46314b8d82ce 0x17162a285c498c7) (w 0x258a53fc54514fd 0x145c68a49639902 0x14462888716997b 0x286238bc51919d5))) (q (q (w 0x146462045138a26 0x145e28b87729433 0x34da074cc8101d1 0x10541f847738a32) (w 0x323e0818c8e9883 0x244a496c92d11b5 0x1c2c43e4913884a 0x5c41834cd18686)) (q (w 0x345661e88b899d7 0x25c269bc21b17dd 0x147c4ee8d0308de 0x2b2a237c12f022a) (w 0x118c3fe4acb823a 0x368e0c682be88c7 0x22e224bc575092d 0x1dee45a87b30ef6)))) (q (q (q (w 0x164a6d2c5b31185 0x1eea2c9c71f0d0e 0x9360f08d7f049a 0x21a26bfc26b05fd) (w 0x1e6c5534c499892 0x21ac27887ea8f37 0xa640d982be9b4f 0x290c5668c908367)) (q (w 0x231c50787889b53 0x1d863b0887c9b57 0x22d26d6c2210bbd 0x5c26d7c7fb023a) (w 0x36a46074db18506 0x21a4252886c9b53 0x229c25587da90d3 0x36d630b87e09b67))) (q (q (w 0x238446e8c831249 0x2446554db7915a 0x36ee21186ec9b73 0x36f646384a51159) (w 0x36fe2ad80211735 0x31ca0f3c05303cd 0x10746dd4dc1884a 0x303660687f49b77)) (q (w 0x1f926e1c2330805 0x297c45c47e58aa6 0x371e35c894e9b8b 0x8ea68acd151169) (w 0x37260d182db85b6 0x372e40a84a51a09 0x373645584a51189 0xa526e7c61b1049)))))))) (q (q (q (q (q (q (q (w 0x244c48d40d381a6 0x316a489c7971202 0x1f46964c5b8346 0x1de42ba8bd89a5b) (w 0x245447c8d8711fa 0xb645b548f99b52 0x1bbc37887c517b3 0x3f463182be9b53)) (q (w 0xb645924c638506 0x18c428f8c5511f2 0x100c10f8a1091f3 0xf14048823d0b56) (w 0xb646cc4b2583f2 0x1bc26e8c8b50fa6 0x244a6e9cc6313c6 0x238a47cc8f902a6))) (q (q (w 0x1e4247cc8f91b8a 0x348c68d831b1336 0x3732489c577159e 0x34ac31e4dc58c62) (w 0x1dbc41f85750f0a 0x36f4409887d114e 0x245436d87790c62 0x12cc25684a50a3e)) (q (w 0x1e1628f88f91b8a 0x129447cc6310031 0x13a44b78d389a57 0xc1c15b824092df) (w 0x30fc2d886589bab 0x1d7c30a84e30612 0x24545848acf0f22 0xb6453046598496)))) (q (q (q (w 0x1e1403f86590fb6 0x16457981608cb3 0x3152530c14b00f6 0x196628f86590c62) (w 0x23c02c8a690c39 0x754184892a8c3b 0x42579c3070606 0x2bcc14186ef092e)) (q (w 0x52c0a9806b0c3a 0x125e03f824b01e6 0x18763d88b610f65 0xc0c0fd81f119cd) (w 0x2d863c281f1860a 0x1fc5b0830917d9 0xc0c141816e96c3 0x125c32c4ce7860a))) (q (q (w 0x49c318846e892f 0x125e24b812d08df 0x2faa07dc0fb1411 0xb7c36d82bf1216) (w 0xc9c0ea8bef067a 0xc1c67488a50612 0x3164141863119ce 0x92c3c28b6101f6)) (q (w 0x125c252865900fe 0x125e24b84a518be 0x4bc09681270de9 0x22ac3cd88b88cb3) (w 0x1f7c53080df020e 0x1e6e24b87850a3e 0x35b40f883090f21 0x20d20f8c79b0f0a))))) (q (q (q (q (w 0x24844f6479b9276 0x6340a5815300d6 0x1f7c16f80ed057e 0xca41938bef0f36) (w 0x339c1838ce90612 0x1fc0f886f10506 0x7c624b88d30f0a 0x1e6e097812d0de1)) (q (w 0x37420f8c49703e2 0x2fb224bc93d1b0a 0x151463749ed93ee 0x23ac47682d705a2) (w 0x1cfc49b8c3f0832 0x2fb436d875f12ae 0x15d412589150f2e 0x12b430c8b089413))) (q (q (w 0x92c052841f1412 0x247c2614a0980fe 0x28244f6824b029e 0x342a261c07f03e2) (w 0x13940a787bd1242 0x246c56783d51276 0x1b6c46888891056 0x1ffa4f6c8b9122a)) (q (w 0x23f46b6814d141a 0x21dc03f89ed0a3e 0x24ea0f8c4c303e2 0x130e6958acf0246) (w 0xc2415b8a8b0471 0x8e60fa8c67060e 0x315411c84970031 0x52c4ad80df01e6)))) (q (q (q (w 0x8e60f8851f011a 0x125e60b8d97159d 0x90c4fe8a0d0ff5 0xd74120823d031a) (w 0x244201840500c2 0x1cfc28f84971826 0x246c2048acf0f2e 0x1e441088c3c892f)) (q (w 0x11c43798b9d0cda 0x366458482d705a2 0x1d7c2ba88eb11da 0x1de467b87970e7e) (w 0x34ac24b49ed922a 0x27b224bc12f024a 0x246c5678419083e 0x8e424b81f093db))) (q (q (w 0x3c1608cb88473 0x33a418483270676 0x22941418ce701f6 0x18c407dc9710fa2) (w 0x1b6c4f684a5096e 0x107c06c4497922a 0x246c56786db04a2 0x324a06cc9150f22)) (q (w 0x1fec0db80d9094a 0xc24194832717de 0xa0c673830719d2 0x221446488cb0dde) (w 0x27b206cc4971046 0x37c4f344979a56 0x22c202835d091e 0x1c64204891f112e)))))) (q (q (q (q (q (w 0x6449e891b182e 0x305c4f388969413 0x1bbc6958a090202 0x7c43c280d9092e) (w 0xa0c18340d98472 0x1cac590410183ee 0x13841ae897f080a 0x1e1633083b113de)) (q (w 0x1bbc4f684a518b1 0x8e606c8239025a 0x225c04589f30f09 0x22d448d8c17123e) (w 0x229c06c8d2b022a 0x18c40f88239092e 0x8e61948ce681b3 0xd942048b511135))) (q (q (w 0x3734247891b06ba 0x256c38c80df1156 0x147c046893d0296 0x371448d449791b6) (w 0x52c4f3808714d2 0x147c24b86f101fa 0x4f20f8c0d903e2 0x28346b0868f013e)) (q (w 0x54c3de830f122a 0x24ec18788350fbe 0x49443b87ff1172 0x130a04fc115025e) (w 0x7c404f86f1025a 0x349c19d409f81b2 0x7c6046895a81b3 0x1f4224bc0fd13cd)))) (q (q (q (w 0x24041ae848f15be 0x1cbc20286e50e26 0x149421c87350e56 0x37c0798c5502c2) (w 0x130e28f808f0296 0x315444681531a85 0x130c47f8acf094a 0x23c4a144c38a3e)) (q (w 0x1c6420487ef0e16 0x129449e891b170a 0x1cbe27587fb0fe2 0x2b7c0a580f30fa5) (w 0x54c5304735811e 0x319420a80df0f66 0x1c642048735111e 0x24f448d86db0ef2))) (q (q (w 0x1cbc44f8915094a 0x130e28f84c31842 0x144428b8af11afd 0x2114423883b0a6e) (w 0xd7438587d08a23 0x1024172840505b2 0x246c30e86e51376 0x3154288869f0f2e)) (q (w 0x52c030814d01be 0x53c28f808f0cc2 0x15424081428a23 0xc14181829d0c56) (w 0x362c27183290caa 0x120648a872b159e 0x14440a580611ba9 0x27c261808f0cc2))))) (q (q (q (q (w 0x53462a814f0902 0x120628f809f0986 0x1c7418382bb0295 0x12063b8848103f6) (w 0x2a2466b825d1429 0x14460fa808d1402 0xb642888a9d1079 0x53424087d30f66)) (q (w 0x18c404f84c3029e 0x11641eb827a8903 0xc5c2c987950c1e 0x2bb46c88dbd0ede) (w 0x24543c387971436 0x2e5218bc8a310fa 0x1f458244c380c2 0x6ce52481b280fb))) (q (q (w 0x229c4548537062d 0x23fc25284ad0966 0x144628f8a0f159e 0x147c68189d712e1) (w 0xa0c5bb85108a2f 0x164e17482a70a2e 0x184c1c5861b04f5 0x115c24480b50d52)) (q (w 0x22b446e89890a6e 0x33dc27284e71aee 0x2b3c48d8a5f19a2 0x286c480893d0e32) (w 0xc5c47f461d8f2e 0x229c45484e90a6e 0x129425684b31b7a 0x147c15383178c3a)))) (q (q (q (w 0x1cd622b893e8c3b 0xba42c982390c39 0xcea2c9c4810c62 0xc241c58791192a) (w 0x20bc67384570912 0x33dc27284e7115a 0x2b3c48d8a5f19a2 0x1e5c480893d0e32)) (q (w 0x23fa30ec9150db6 0x1dbc3c2c4e91692 0x12cc6de887d1146 0x147c30e84a5095a) (w 0x187648a878700fe 0x10243c8824319b1 0x20d6567891b09d6 0x31543c8815317cd))) (q (q (w 0x339c1848835094a 0x164c2c8861d0472 0x18c403f809f0bc2 0x33aa2c9c51f0902) (w 0xc5a080c10103ee 0xb0440e43178a3e 0xcec13081a31602 0x35a437284090fde)) (q (w 0x1a7c48d8b850612 0x1fc43fd8ce719d2 0x340c27588330506 0x300c28f8acf09c6) (w 0x40415382e9062e 0x8e42c98481013e 0xba42408101062e 0x3ea11cc593054e))))))) (q (q (q (q (q (q (w 0x8e425284b712a2 0x40417482a7062e 0xcea07dc4810b26 0x222c605833f0416) (w 0x290c48b86db09ce 0x8e648a8acf14be 0x244a07dc63101f5 0x2b3441f863b05ae)) (q (w 0x1b6c3cb89010c2e 0xd445324317922a 0x22ec5bb85cb0546 0x246c2718409062e) (w 0x18c444f84a5159e 0x22c443f809f107a 0x22d414188b3102e 0xa8e07d84811306))) (q (q (w 0x18ec307857704f5 0x9ee30b883f09e6 0x68c16f80ed057d 0x33a456f800f0fa6) (w 0x102413d88bb1806 0xa9c567891b16e6 0x22cc458887f05d2 0x240429b8283016a)) (q (w 0x245436d87971436 0x9ee45a8aed0a56 0x9ec2528631113d 0x27c1518101116e) (w 0x3ee07d84811306 0xd7464183b11381 0x35dc46e870b088a 0x40649e87191b06)))) (q (q (q (w 0x189c3f7814d0f9d 0xa8e0a687da84f7 0x20cc580827b0ff6 0x1b6c56f870b06ba) (w 0x13ac2718719122a 0x40449e891b0812 0x297c56787971202 0x3ec03f8019094a)) (q (w 0x134c07c4101813e 0x31142ce8a7f0422 0x237416882d70a6e 0x360c11c8d77105e) (w 0x297c576852b10f2 0x40211ccacf09ce 0x1c740a541018c62 0x1c6426880df0ee2))) (q (q (w 0x18c400c84a5127a 0x2782080c0fb0202 0x24f438c84d101be 0x128a13dc019094a) (w 0x7c413d448185ae 0x202a080c10101f6 0x9ee0b3816905ea 0xd6a251c249129d)) (q (w 0x2b5c4b544d395d2 0x240427184090866 0x164e3cb8acf1236 0x39a30ec26118b5) (w 0xe2c4e9868515be 0x39e268870b003e 0x189e668840919ee 0x128e3ee84a30f3d))))) (q (q (q (q (w 0x364c53e821915d5 0x185c188896e8d0b 0x2b7c0a687c4903b 0x24543bc86db0a2e) (w 0x145e252891b0812 0xd3c1ab83e114c9 0x39a41acb0107fe 0x2d467b8409054e)) (q (w 0x13942738cd10a2e 0x246c36d87790e32 0x27c48a893d159e 0x3ec0808019094a) (w 0x263440e898881cf 0x68c65d823e8203 0x3c1e3851784c2 0x169c01d89b91066))) (q (q (w 0x10ac269481d8b96 0x1e1c3c2483d86aa 0x18c40734785922a 0xa7414c865a81cf) (w 0xd944474287850e 0x15cc5d8855907fe 0xec42d888b50bf6 0x78429b84450b32)) (q (w 0x22dc39f852b0812 0x164c3cb8aed1236 0x22c443f83171176 0x129443588b5102e) (w 0x192410788248533 0xc44594883f0c76 0x1de436d84f30c2e 0x2b3c1ea89150f0e)))) (q (q (q (w 0x1bb4688465b9236 0x1ecc521855b0842 0x7540ee807d104a 0x183c2d884510b32) (w 0x21fc13582870c26 0x1cfc25288171162 0x2bb429587971436 0x223a03ec53710d6)) (q (w 0x24941ae8365106a 0x1f407982bf031a 0x22dc3e9828905ba 0x300c2c98adf142a) (w 0xf54204865b1176 0x246c36d877909c6 0x205c43f8915159e 0x1874252886b116a))) (q (q (w 0x6414c807f1306 0x68c11d407d813e 0x2c1c447428784c2 0x24941a883c906ca) (w 0x32c0c6845f1066 0x9fc16e80d7057e 0x1f4c0768287001e 0x164c56f8203116e)) (q (w 0x138c20488bb1806 0x246c32d86db0ef2 0x205c43f8915159e 0x129443588b51166) (w 0x1fc03e800b0032 0x39c04f80190532 0x1ca2065c63101f6 0x339a06bc9150db6)))))) (q (q (q (q (q (w 0x5c45bb40e78c3e 0x3ee14e8b1a81db 0x9fe1cf83a30225 0x260c210ca5f1311) (w 0x144444f445f825a 0x18c422f84a50256 0x4bc17480cb054e 0xc5c45d412b8196)) (q (w 0x8e467b887f116a 0x9ec69589150ef2 0x27c2f0812b00fe 0x36da11cc0cb022a) (w 0x4ac03e866114be 0x9040c6805f0016 0x32c02e823900ae 0x8e60958d2b0c62))) (q (q (w 0x1b12080c1011305 0x8e4080c1010246 0x4ac69580cb0256 0x25c422b8ae48257) (w 0x1b1211cc9831312 0x2a3c08a82390252 0x228c3c241298ee2 0x12cc44f876f10fa)) (q (w 0x4a46de84a5095a 0x16442f0851f0c62 0x4a6065812b013e 0x4ac3b88a8f0195) (w 0x34ac06581290202 0x11bc06541018252 0x3162094c0cb025a 0x4a425280cb025e)))) (q (q (q (w 0x2f0a094c0cb025a 0x1cbc03e412b8e7a 0x18c406581290262 0xd7441a407d959e) (w 0x204438c84090912 0x2e1449e891b08ae 0x4944c186ef18b2 0x34ac04f80cb00fa)) (q (w 0x118c03f407d8252 0x90c2d88099141a 0xe1c30085fb18c2 0x189a11cc8351762) (w 0xf5400c829909ca 0xa6655287b284f7 0x300c1018d170cde 0x102411c827b00fe))) (q (q (w 0x1de438c852b1826 0x2b3c48d86db0e56 0x6448a893d15da 0xa9c09186310a3e) (w 0x2d40058101013e 0x4a4065807d1a56 0x28543ad82be80fb 0x25fc50284dd0462)) (q (w 0x149458e872b0a2e 0x207425284e307be 0x5bc00c80c50182 0x169c5d083b10c62) (w 0x172c53e8685151e 0x1dc4065811500fa 0x1f6094809f0202 0x30602f80570cc1))))) (q (q (q (q (w 0x32c2065c3f9078d 0xb046d141018a6e 0x8e60a881308253 0x6c213dc1570361) (w 0xc5e00380050472 0x9a222fc9691771 0x25c53844638392 0x27e43a0446f8356)) (q (w 0x330c32045119096 0x1b7c39e89010ab2 0x242420e84230db6 0xb642ba82571666) (w 0xf2441e87768a2f 0x145c5648b03086a 0x6c44548c610a6e 0x26644d58013000a))) (q (q (w 0x2aec04a80371146 0x265451645939586 0x282c1bb863d0bda 0x1b8445684051202) (w 0x24244be84090dbe 0x6c42ba82571666 0x261c677883a8c3b 0x299401885cb1262)) (q (w 0x2b2464c8435080a 0x18bc56185930c3a 0x2b1c18b87f105b2 0x1ec40aa874502a2) (w 0x2aec44f827b012a 0xdc00281b11356 0x22d428c8896862f 0x22e428c889a8b27)))) (q (q (q (w 0x187e28c87b28c3b 0x123625e85190919 0x1faa18bc631062d 0x2645d944bd98da) (w 0x196e0fa83068c4f 0x12f625e89f51465 0x19be2ba82d91665 0x1b160d889950a65)) (q (w 0xcec48487090f55 0x1ca61418b768e13 0xeba397c2d90ec9 0x12f2020c58b0082) (w 0xc1c00c44bd85b2 0x19840a580610576 0x23c01b83170182 0x641418af28e83))) (q (q (w 0x1ac0448ac511ce 0x1d1601b814b092e 0x2b243a2812d0031 0xdc5ee831712e2) (w 0x2aea3a0c6310e82 0x134a3a0c7410c62 0x16f2269c4bb097e 0x1dfa2dec7770a96)) (q (w 0x134a3a2cb1f0a96 0xf9c3a24765886a 0x1d1641a837314ca 0x20d225ec6170979) (w 0xe94066883d0dee 0xc140a38660874b 0x16642cb81d50762 0x90c19f86db0e96))))))))) (q (q (q (q (q (q (q (q (w 0x14dc60885b10c9e 0x20d44548bb116d2 0x1ad427f86c51586 0x26ac1d282d90032) (w 0x350456381b1086a 0x7dc1334777806e 0x29f45f081cd0eff 0x643bb86eb165e)) (q (w 0xe9435a815709fe 0x1d040d88435062e 0xe963b880371356 0x2ec41c3834f163d) (w 0x2d6c3f84777906a 0x2b1c01b889f1ab2 0x26ac0d8849d15b6 0xb6451a4785930e))) (q (q (w 0x54456384e30fe2 0x1aec3c281550d6a 0x10d418b876f0eee 0x261c01b87410362) (w 0x15342fd4317874a 0x1d9436243a58a96 0x1aee0d88435074a 0xc1a18bc631062d)) (q (w 0xc5c55d47418576 0x1d961d08384862f 0x219c3bbc51910d5 0x22ec28c889c8f0b) (w 0x1fbc3cc8866903b 0x18c418b4799911e 0xaa604782a8862f 0x212e28c84170f65)))) (q (q (q (w 0x1fca30fc61f0f5d 0x26ca473c7ef0a32 0xc5a489c31d091a 0xf945af43178c5e) (w 0x28c432443e5951a 0x24041cd863c923f 0xe6e3b587630dca 0x16a43b1c2fb0cad)) (q (w 0xb240cb8ba88ed7 0x1f24337885c927f 0x2cca4a1c31710c2 0xf0c546495184ae) (w 0x29942e68a8c92b7 0x1ad425f895b1326 0x264c1ef880492df 0x264c53247458e8a))) (q (q (w 0x23721f3c3df07ce 0x26ca4ccc7fb17ca 0x6c40a88ccf18f2 0x26bc48187089383) (w 0x6c40ab81511382 0x1ffc358887693af 0x21ca4f0c1b102a2 0x6c40a887fb0d62)) (q (w 0x244e489881c93db 0x25724f7c5d51675 0x406a49f9832e 0x15d412b89608003) (w 0x27bc5af861d0b62 0x239c30f8a8d1226 0x55c5608ab10b26 0x127418b862d02a2))))) (q (q (q (q (w 0x22da06ac1b10982 0x13e443d49618a32 0x25864b0889889f3 0x3560d8852d01a9) (w 0x6c44f7c1551581 0x14cc0d84a09862e 0x9b40694a2d81aa 0x21fc40b855301a7)) (q (w 0x12c425c84f10afa 0x1234489864b0c7a 0x240436e89cd063a 0x2adc16483bd0dbe) (w 0x28ca325c81d062e 0x1404473831d091a 0x1b1440e8a2d09c6 0x35455b8ab10592))) (q (q (w 0x1f3a06ac3170362 0x35455d45018956 0x55456083bc81ab 0x236a516c3170362) (w 0x2f4a4fcc86113f2 0x235c3fc87b71682 0x2932518c8b3119e 0x1ff43fd85b30aea)) (q (w 0x185c519831d18f2 0x1cf40cd855a949b 0x324429b86db0a2e 0x1efc47188dd1212) (w 0x293446a886311c2 0x138c3a28a870c5a 0x55c0a8848507d2 0xc5c0d881551582)))) (q (q (q (w 0x35424988348e8b 0x1eec22587be94c3 0x1b9452289090762 0x26bc5b587810a22) (w 0x18b44cc8a611382 0x2b043a28533093a 0x6c40a8815502ae 0x28c2225c0d5062e)) (q (w 0x6c40a881570592 0x112e225831710b6 0x1ac36d812b0801 0x21240cb8a3b05ca) (w 0x4ae18b8861148a 0x14dc09583e116bd 0x55c46f87bd11b6 0x8540bb412b8362))) (q (q (w 0x15f4531861b0dda 0x208c3dc88450af6 0x33dc32087fb110a 0x1b7c480863f135e) (w 0x85647a833f0dba 0x2ecc4f3812d1759 0x2d441bd837d092a 0x211a200c3170132)) (q (w 0x8543ee88d917b2 0x1aec560812b0802 0x5440ab862d0796 0x1b1424e84c1151a) (w 0x35418b81b1132a 0x38c5da412b8896 0x1edc12b85170336 0x6c40aa81570fb2)))))) (q (q (q (q (q (w 0x14dc18b885b0a7e 0x201435d88cb11a6 0x112c0958357119e 0x4ae06a848507d2) (w 0x238c45c84f11499 0x168c58c42158ffe 0x2645a88a4506fa 0xc7468e4401862e)) (q (w 0x52c09688788897 0x28ec07f8bb700d6 0x125646e8989032e 0x1254323844b03bd) (w 0x1b6c36e89b1139a 0x28d43d0444b8a16 0x126a288cc250f7e 0x1aee1be8517820a))) (q (q (w 0x112c43186170c8d 0xb9436e89cd0d76 0x16c423984010072 0xaa41f38a6506b6) (w 0x35436285110c5a 0x55c18b81551582 0x6c429984e302a2 0x27d443c43e78256)) (q (w 0x66c0ef85e9019e 0x23ac31e8c3d0a82 0x282c58889fd11da 0x1b8439e86911202) (w 0x12e436d86dd0dbe 0x275c384857504ae 0x55c28889ed13c2 0x218a0efc1b102a2)))) (q (q (q (w 0x2fbc0db81df097a 0xcc408a80c5054a 0x12640f781f70296 0x2d4458c8bb306ba) (w 0xb8c0a882a90132 0xc5c0d881551582 0x77e4be87fa818b 0x7541148197116a)) (q (w 0x112c24a85b10b52 0x1b6c4d8890b0ee2 0x25f43f441ef867e 0xe40f7886310aa) (w 0x11fc23e80c511ea 0x2a7c1ef86bb06b6 0xaa428883e70ed2 0x2b040ab815109c6))) (q (q (w 0x14cc0aa8a87062e 0x4ac31687710362 0x210a062c0d50d8a 0x242c0ea81f7126a) (w 0x194c36d85a9065e 0x35c4287890904ae 0x216c1d288cb0f6e 0x61c1ab83590a9a)) (q (w 0x3140c481830a9e 0x55c560862d0ee2 0x6c4299815102aa 0xffa062c12b062e) (w 0x6c406a895b0926 0x9ec48487b683df 0x232c4d787810dca 0x1f646b8862d059a))))) (q (q (q (q (w 0x60c0c3885b074a 0x127426081ef0312 0x4ac18b81b1018a 0x1b145fd88ac818b) (w 0x31401b89ab0fe2 0xc5c560815109c6 0x4ae0d8853302aa 0x544164877d0fe1)) (q (w 0x23c4b841ef8362 0x7ba13dc40315fe 0x227c4d4812b093a 0xcbe0628037062e) (w 0x6542d789531151 0x924495899f03aa 0x2b1405a806b0ad2 0x291413d840307fe))) (q (q (w 0x228c43e83171352 0x2f7c0a5427b806e 0xf241fe8ae30663 0x24aa1f3c3171602) (w 0x67c32f806b03b2 0x1a9c0bb895d0296 0x9ac061800113a6 0x17bc183841d1b76)) (q (w 0x2d4096857b04ae 0x1bdc2d18aaf1592 0x2fcc13d83e70552 0x204c06a86330aa2) (w 0xd5456388a310fa 0x1fc45af85b108ca 0x186c0ab87b102a2 0xc8c40a81b71366)))) (q (q (q (w 0x1a2c36d89b1064e 0x240432086e11416 0x1954184833b0dbe 0x1446a084c908f6) (w 0xcbc4c389950592 0xc5c4d481b11356 0x4ac24e80c5006e 0x30e0a384028003)) (q (w 0x118455983790a2d 0x6c455d84bf06a2 0x3560cb8666818b 0x29c0ee83ed10cd) (w 0x1ac144806302ee 0x9043348b8f001e 0x66c02981d504c2 0x2d2c2a1818d02ca))) (q (q (w 0x157c5b185970b32 0x1d2c34080d50ab2 0xcfc36d86e10e7a 0x90c10f85b10c9e) (w 0xd741d0896316d2 0xc5c55b835306a2 0x1c2c985370c3e 0x9d43bb400f816a)) (q (w 0x14e18b8ab7177e 0x1dd443586e50f39 0x14c3cc86130a32 0x3542029c8e70406) (w 0x14c18383030466 0x3240a5809b1806 0x3c24d844f018e 0x12fc062800701fe))))))) (q (q (q (q (q (q (w 0x239c61881b11576 0x164c29b84e309f2 0x234120400f92c2 0x16645a5818d03aa) (w 0x1cf43a580d50abe 0x90c2d8833f0db6 0xd741d0896316d2 0x14dc18b8ab706a2)) (q (w 0x24fa029c0050b26 0x1e145d78b4b0492 0x126c06f81451346 0x3c005846100a6) (w 0x2adc1a8843d12c2 0x164c30f88e7062e 0x55c0a88c310c5a 0x28240aa8ab90a66))) (q (q (w 0x2aec0d88001097e 0x16dc5b18176801f 0x36ec58e89610a6e 0x224c258861b0b62) (w 0x23ac4d7863d187a 0x2404505884b11da 0x1b7c370866f0e7a 0x242412b85750db6)) (q (w 0x164c29d800f0c3a 0x2ae40ab861f0c5a 0xc5c55b834f02aa 0x6c40008abb1412) (w 0x33a41938bee801f 0x1a1453e85870606 0x21ca029c35312d6 0x211426f8af31b5e)))) (q (q (q (w 0x28ec42440a7916a 0x197a062c31710c2 0x84c08d80a1006a 0x2bcc47284df0fce) (w 0x274c64b87590a3a 0x16c42a28dbb0d3a 0x23b4475841d0962 0x15d433789af187a)) (q (w 0x16440d8851f018a 0x240436d873d12fe 0x1b843408a0b0dbe 0x2ef43d34035867e) (w 0x29c01a83170f52 0x5fc36d890b12fe 0x14c47a8041067e 0x113c23080c9016a))) (q (q (w 0x30c424d86430a76 0x2540a481471582 0x55c31683b100d6 0x10142718a8702a2) (w 0x14cc5a88b0107fe 0xd3c18b84bf06e6 0xfa401b838906a2 0x40d88155001e)) (q (w 0x184c26b80ce806b 0x15c45c785350612 0x1e2c115858503aa 0x1e4c348826b0502) (w 0x6340c781951216 0x2abc36d86dd15e6 0x51c1728249133e 0x2b141548be100d6))))) (q (q (q (q (w 0x2fcc5a88b01080a 0x3c1a9834f06ea 0x228c43e8813113e 0x26a40aa8ac7059a) (w 0x30c40ab87b10fe2 0x138c00081b102a2 0xc5c01b803500a2 0x10601a83170c66)) (q (w 0x15c40f7859f0695 0x2bcc0c688a71536 0x51c124899f1476 0xffc2028ac500d6) (w 0xeac1cf8b511602 0x1ec40208533093a 0x3c1a8834f02ae 0x2b1c1668051113e))) (q (q (w 0x26a400081b102aa 0x601b8035062e 0x1be2007c2570275 0x95c3374035863a) (w 0x14e18e894c8083 0x2122050c31d123d 0x34fc3dd40a793f2 0x1ea469f8860818b)) (q (w 0x85c3bf412b90a2 0x17fc2d485fb039a 0x80c0bf8b6c8277 0x14c456418f94e2) (w 0x14e3f888a91156 0x766000852f0361 0x10600084090081 0x102412b81d71211)))) (q (q (q (w 0x21fc35941d78002 0x15142dc84f10f26 0x28d436d84b90962 0x239c51689130142) (w 0x207401b81b102a2 0xc5c55b82cd091a 0x1e4c69d41ef8a6e 0x205c33586db0e22)) (q (w 0x47408c833b10fe 0x1ac418780e101c6 0x84e01b82751346 0x2aec07f81051565) (w 0xaa622e849a84f7 0x9ec55d83851566 0x9043608762865f 0xc406a8b4b047e))) (q (q (w 0x41ae8c1f0056 0xc5c55b89611576 0x1b3c5a540d583b2 0x7541a2830712a6) (w 0x16c42fb85990b2e 0x151c30d826b04ee 0x11d430686130ca2 0x2d8c06a849b089e)) (q (w 0x1e1439e874b0f26 0x187455a84650426 0x239c0ab861f0082 0x455883e502a2) (w 0x350455c82cd0362 0x258429b8abb03b2 0x4c0038317156e 0x34643128a5c81ab)))))) (q (q (q (q (q (w 0x90c0498c030caa 0xcec19f8b4b0612 0xcbc06a86db05ca 0x10430e8ab504f6) (w 0x7bc1f281570c3e 0xb340d880011562 0x164c0ec8d411572 0x2adc55d89610c5a)) (q (w 0x295c49f40d5862e 0x2ebc5a582491476 0x84c3c280d5025e 0x10430e8ab508ca) (w 0x5440ab88e70c3e 0x14dc6a08ab9059a 0x40d8862d0b26 0x2adc55889611576))) (q (q (w 0x10455c40d5862e 0x2aec3168d410b26 0x110c30f84410c3a 0x3560d8800101aa) (w 0x8520f7c04111b1 0x40d880d5086a 0x2ccc5268c90842b 0x2b0410a851104ae)) (q (w 0x10dc21a8409062e 0x42c00081b101aa 0x32440eb81ee84f7 0x420482571666) (w 0x75e18b810b1582 0x1ecc3df84f10f41 0x54410a827b03ae 0x40d880d5086e)))) (q (q (q (w 0x18b418b810b1582 0x1f7c1648b408217 0x1f4c3ee87c90f3e 0x5440aa87c10fc2) (w 0x35421b8435062e 0x42e08580010362 0x21dc0ebc5370425 0x218446f88db0ffe)) (q (w 0x406a8435062e 0x27b20f7c1b102a2 0x22d43fd8873023a 0x7ba109c1b102a2) (w 0x1eaa10ac2130aea 0x95c3dd87a103ae 0x102410982151666 0x54400080d5086e))) (q (q (w 0x1ea20ebc1ef0362 0x7bc0eb885d0082 0x6c406a8437062e 0x47435841d78002) (w 0x9ac4d0859c83df 0x1e4c5e3811109aa 0x279a10ac5370e96 0xcec58a830918ce)) (q (w 0x1e6c10a86db05ca 0x119423a81d70d76 0xc5c5608531134e 0x42c51e86151372) (w 0x1ef446f84290a5e 0x18b446d88b9086e 0x35421a81550fbe 0x5da13dc0010362))))) (q (q (q (q (w 0x34e376830901a6 0x16c42db85b50cae 0x15ec2be8a0b0bde 0x232446c88851046) (w 0x2ccc36e86e10ff6 0x95c48480411286 0xcbe31680010812 0x26411e87630429)) (q (w 0x90c47a87790b62 0x19bc1cd863d0bd6 0x1eec3d987b90aea 0x18b421b8409065e) (w 0x10a421a8a3d0c2a 0x75c0d8800101aa 0x55456081510c5a 0x269c232827b062e))) (q (q (w 0x4297810b1372 0x2542085c0d50362 0x42c3ed879f0aea 0xc5c0aa8ac104f6) (w 0x6c406a84370812 0x1fc2085c62d0002 0x26a40a882c90142 0x2b244c385b3062e)) (q (w 0x40d880d5086a 0x1dbc01b810b1152 0x24220ebc10b006e 0x34c1cb42158592) (w 0x17bc2d885b70b6a 0x2ccc505857b0afa 0x95c3f886dd0dc2 0x18541668151042a)))) (q (q (q (w 0x26546a08a3d158e 0x1ec44d3846503ae 0x21f445188a91592 0x42c4d589a91026) (w 0x10a401b8409062e 0x3542178437086a 0x3a069c0010362 0x464335400f863a)) (q (w 0x3840718a510de6 0x1fe425884b907b6 0x1e94519891f14ea 0x207c29f81b102a2) (w 0x216c13a83111106 0x14d45b840d5862e 0x1e4c21d870d163a 0x1b6c30e887f069a))) (q (q (w 0x151432584f107b6 0xef425884b90b62 0x239c48980a1146a 0x34c00081b102a2) (w 0x2adc166881d006e 0x28655c848d062e 0x2dec18381fb02dd 0x2182085c0d3062e)) (q (w 0x1b8450585ef13c2 0x16ac47a85b1067e 0x1741e28a2f1632 0x102408a8131028e) (w 0x421b843501a6 0x54418b803700a2 0x13c425e41198362 0x75e4c189890dea)))))))) (q (q (q (q (q (w 0x37c4a1893f0425 0x2c940a5803911ea 0x10a40698409011e 0x2842178437086a) (w 0xc5c0d88ac10002 0x84c0eb87c48427 0x2b040a880a10232 0x1f6208cc3170362)) (q (w 0x235c662887101aa 0x169c0c28a1081ab 0x126c24183f70c52 0x4c40a280bf018e) (w 0xdc028843501a6 0x14c40a8852f062e 0x52a063c1b10002 0x84e08281d7812a))) (q (q (w 0x3fc22e8aa30935 0x2841098119042b 0x14c418b803700a2 0x31a08cc1b10002) (w 0x34c0508119151e 0x31c06a835a818f 0x10a4560862d0a76 0x40d880a1085e)) (q (w 0x31e18b803700a2 0x1bd43e282c703dd 0xc5c4c1898d1012 0x46607f82a881ab) (w 0x9ee0fb8ce5152d 0x65c45a81df11b9 0x18b40a884091286 0x9ec47a842f0072)))) (q (q (q (w 0x14ec2148b0d07f2 0x10dc21a80d3018e 0x77e0d880010142 0x5140bf83a902f5) (w 0x7544cb85df025a 0x1b6c48581df0452 0x9ec01c88f5067e 0x2c3456083f9078a)) (q (w 0x10a418b853b0c5a 0x6c421a842f086e 0x31c06980a10002 0x1fc412b897c818f) (w 0x227c4c38ac90f62 0x10dc21a8151018e 0xdc00081b10142 0x10ec5a340a19a82))) (q (q (w 0x18b42c980410c3a 0x34c05080010a76 0x6c40ab861f1576 0x35f2063cd411572) (w 0x1b7c48e89010e9e 0x10d44f087090db6 0x54400080c7086e 0x1043e441df8362)) (q (w 0xc5c3d4886110ba 0x6c40638437086a 0x7540ef40418002 0xfdc24185af0c2a) (w 0x4c422e8119017e 0x269c29d8115151e 0x10418b8ac102a2 0x34c4dc800107ca))))) (q (q (q (q (w 0x7646a0862d018e 0x356a05fc1b10142 0x194432b85a90c4a 0x3520efc0d30142) (w 0x35041fb83c50232 0xf940638151134e 0x28400080d31372 0x269206ac1d90362)) (q (w 0x7f213dc0c70292 0x9ec0a589e7011e 0x77c2e980d50b5e 0x269c29d80bf0426) (w 0x7644dc800102a2 0x6c406380a101a6 0x34c3b580a0817f 0x1e6c5d988f281ab))) (q (q (w 0x10dc21a84090dde 0x4b400081b1018e 0x4e408687de83bf 0x9dc13680630156) (w 0x1ffc46d80a7127e 0x20ac44488d10f7a 0x2a2401c88f50bde 0x77c0098009036e)) (q (w 0x26c43488a0b0d02 0xcec36d86dd0dc2 0x11d432a83090646 0x10242d783f70936) (w 0x269c2178437086a 0x10418b8ac102a2 0x28fc6a0862d07ca 0x5140a38a8f022a)))) (q (q (w 0x16c44dc80010852 0x31c050853b01aa 0x5ba020c0d30362 0x35402085a31482) (w 0x14ec5478147025a 0x462020c0c701a6 0xc142d7810b07ee 0x84c069853b0002)) (q (w 0x8540b74063818e 0x104109806303f6 0x41f289a7017e 0x34c0ec89b9018e) (w 0x20c1b10142 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1704031),(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,37783101309053563100700689),(8,657604719695413264),(10,479173073410974450647488144720672986374158),(11,103375480398456633684475911),(12,14362820694),(26,68725651210269),(27,778327),(28,1013422079767593006),(29,1139543212648267957),(32,1761375),(40,117660227911766),(41,940910601039015845912944279638),(56,2271889873848535090615370251567138),(62,1035928528602538078),(63,11677712430),(79,8855473083909187313758),(80,2064479),(82,508963389050585136),(83,93700606493217123155705906),(84,626471413208844988087312547984),(96,8486466158036507517062),(97,114363102478491),(98,111229809129352856005836879),(99,1687647),(101,941364485930737802),(102,1035947225669755014),(103,3166841946425577600608726120151796729356886022),(105,1917023),(106,8707881137265523777631),(107,1139531658312745016),(108,14020966716626742771765),(115,6936818045462168944774),(116,1085489020795486384),(118,626468388938715869480406302854),(119,124829265653040831970082903),(124,423371354281426970),(125,139102986346675),(128,13355924651156800397354),(136,1666395640982986802),(143,122407096840672632358789126),(144,1026919682966642856),(148,824256598410469415),(149,111230030769542853118722102),(157,72846488553454369890590864),(177,80273610948643),(182,91819019944070),(183,94018043199622),(184,98416089710726),(185,124804368777350),(187,14905419600110310195234),(188,92918531571846),(189,95117554827398),(190,99515601338502),(197,194620672491619),(199,579416089308092343225110610058),(206,10846928735012546469894),(207,10847144907794660253702),(208,10847144907794660253719),(216,1835103),(217,467997858884264306003884032134),(218,1035927981128999046),(226,833262149740863630),(235,113809789468807),(237,129207784546474),(242,11142189231282564972561),(243,247610677356250354299502420008),(244,777516413555760094553181634604),(247,409860005442281501),(248,968374536943911051),(255,1053944579064430763),(256,1053937981860438154),(257,1053944578930204810),(260,226507180802136),(262,25942769225122153660684405521167855167062856146970),(265,118211392782471),(284,1013412181142814858),(294,594281947880267333963476230187),(300,2271877479334687806636249575604240),(301,842269349196734606),(303,824254950418817166),(312,100066027577372),(319,7416487435122425118868),(322,100067639189650),(323,1085468127255675049),(328,819741454247182390),(330,126034796609696959604080660),(331,102816753819818),(332,927820694585819217),(337,126454374121496),(346,846779546699489450),(359,175925820301337),(361,1666400587711438898),(365,8633913992795529773222),(368,12416630957),(369,12416630936),(370,175925618925585),(374,916185040805901156987932467227),(378,423370803921633306),(395,1499231),(397,15089999657227509891106),(399,2515266397298923014271456770277404),(405,114363102445713),(406,9335133493863080427692),(408,7896026203352466571403),(409,51680737886233),(435,12322848430735546228806),(438,12027664488512367419398),(439,6937391252185562137352696987500616),(440,6775131975356348764950071230414920),(445,7933036814229268979851),(448,4665484109443757495728421985124487),(459,9335115476167445512380),(460,12322888959833724805134),(466,16175112400),(473,2028466290842674116885172300431366),(476,3187027),(478,175930249510941),(489,508960090515767352),(492,4612122919274195320861),(501,626470506366937860168507170961),(528,76167713706561583562055768),(531,2271877489007275099306782794203152),(534,1026937277300465809),(537,1139544862318485724),(542,9335137998013806002377),(543,936862535235256395),(546,481941791286313002),(548,963823652813062173),(557,12470404365078758055954),(559,2213875027614258929690),(561,1080965627274166416),(567,70729798237272470224715911),(572,819723858168447030),(576,21475172369),(587,932345739924947091),(591,136129065463174158265326177157794008154129),(593,747786511497275891038583717902),(609,114363102224523),(610,37783211930970660580843549),(611,4612122919274464084028),(614,4169432586701953687569),(615,1085492868750647503),(616,1540281106246066198),(617,626470506145563418837789630672),(634,123314123386407213708361757),(640,927825092095434830),(642,13429788193594314203180),(644,1139536064882999453),(645,175925551816721),(646,481935193277063182),(649,106394770212927811797917783),(650,193520556695625),(653,12322906976431257542726),(661,3416427),(668,1917155),(669,1859799),(670,1139526716819398811),(681,2535581007851665260734022372622370),(694,15235342503),(703,13282160193960348811304),(708,131957033582792),(709,131957033582760),(710,128108541313192),(711,131957033410728),(733,117658280968216),(734,76171219020333936612565192),(737,8486511180284925698087),(738,277331515939561726010775109666),(739,500916249433730844048614312445708524388418),(740,13429788193594314162220),(748,1139531665762648237),(749,9335151511563211866284),(750,9298244509318241452204),(769,4612122917624927969328),(784,14905460158896376586274),(787,932341339932147846),(789,16443408564),(812,102814740168732),(813,842270998598467723),(814,3473502),(815,14351864145614343323654),(816,8486466158039661658246),(817,14315123789751604543522),(818,837748151007264784),(820,14942159955973048975366),(822,15089887040847405711394),(824,1896046233139953702),(825,9298001285247925452954),(826,232760536037143348928926007322),(827,3547451),(828,1085481323139809415),(829,3350793),(830,3318031),(833,3547409),(834,9335137998015013798062),(835,3416435),(836,8195009587544643838644278230581282),(838,3547417),(840,3416349),(841,3514653),(842,3547421),(843,14499591230488700059682),(844,4612194984015730294826),(845,927827293534535741),(846,14499591248083033849922),(847,3539038),(848,229255959691314),(849,3186983),(852,63778251849810),(853,2150183021712667094620374800023562),(855,11142099159290017587238),(858,1085491220020134095),(859,423364206314962958),(860,3547439),(862,1058448728716075162),(863,3187015),(864,130307833077937),(865,111230510303786039700488240),(867,1085492868750647441),(868,3547447),(869,1666385743700254775),(870,1859767),(871,792729753094414482),(872,3948026603128125538351),(873,3416379),(874,83568923975735),(875,7859263338288086687922),(876,80273610948709),(882,3547457),(883,14647165200672710262850),(884,2028448957264014187361744988487686),(885,1139543212648169648),(886,14942313105852063088706),(887,1035908187906162790),(888,1080944184179867760),(889,15052993570294320398402),(894,1053922586415644778),(895,3383631),(897,3481935),(898,3514703),(901,1540281106246066246),(903,8634008574435555172495),(905,3383639),(907,409871001766641678),(908,3514711),(910,129207784038539),(911,3416411),(913,3514715),(915,1008923976758067258),(916,626468388938756412872705859722),(918,309519165997612314212440637474),(919,508966138433363993),(920,9335110972568891982024),(921,114363102478407),(922,13651072556336153288754),(923,1058448728715903115),(927,3449191),(928,842273747041992855),(933,3383659),(934,1044962122311188519),(936,3481963),(941,139104060121269),(942,100949254004974105169363023),(944,1540348726613663766),(946,1049465170840576134),(947,12802463769505168965646),(950,21475287088),(951,138552827355222),(952,1884387),(953,7017961338679986557122570189225990),(957,111230030877608350300454959),(961,940939013525403954273120116765),(964,68725785722940),(965,1026919683100868776),(966,6715051743127529766928),(967,680124364347875382),(968,6308724784),(969,3383667),(970,563013732344250460),(971,3440734),(973,1080966725309087856),(974,175925820325917),(994,684627416971264024),(1010,2329668603827925542803029412029136331589442111276283396130),(1025,1008908581313675322),(1028,819735405792378934),(1030,134706013634740),(1032,927821796849270862),(1034,963869287847886934),(1036,1630433364417462346),(1040,109414501771908560867213354),(1042,259998541189180248672323338274),(1044,1053937981860438171),(1046,8633918497494601515146),(1048,1135006073687965820),(1049,139104395952333),(1050,8892384612298606108870),(1054,76473450457222095818039496),(1055,21475860533),(1056,14315123789751940145186),(1076,1008923976758140986),(1140,12322934001327489499206),(1141,196819561537603),(1142,196819561537571),(1143,125359158403281),(1144,113813011112078),(1146,131953073455153),(1147,1035951067181686880),(1148,12483747926),(1149,68725785362461),(1150,1080987066072694873),(1151,53332622934096),(1152,3449209),(1153,3088705),(1154,63778654191664),(1155,1008892086827352125),(1156,175929444204561),(1158,13577312604388730871887),(1159,4280081525947692154936),(1160,4280081525947423653944),(1162,3383390),(1163,63777983365176),(1164,1040445325188653191),(1165,53332622901328),(1166,3383611),(1168,131951059410991),(1169,3481959),(1170,481941791286280230),(1171,175930249535544),(1172,226507180802104),(1174,111834936554358917139660850),(1175,175925551767569),(1176,1058448728514674830),(1177,2515288693821595256373964144181282),(1178,11142297321521979711530),(1179,175929444204591),(1180,16443449524),(1181,1080949679992873053),(1182,3506270),(1184,1080949679992578107),(1186,562982392235900954),(1187,113811266068646),(1188,193528408580176),(1189,1085496717980573866),(1191,11142315338119512449038),(1193,2170465435547780508135207559380998),(1194,13577312593941759467568),(1195,15200626076827186233392),(1196,1013423728900579470),(1198,170427993702438),(1199,9335137998564903846064),(1201,72846340956976084891861126),(1202,8670811983992216232071),(1203,932341341542989959),(1204,1445688469694529562),(1205,1139543212648366288),(1206,1139543212648317130),(1207,596758131740184380453814927567),(1208,963850593868234838),(1209,9297816617319285096494),(1210,3514721),(1211,2892097),(1212,3449143),(1213,846779546498138282),(1214,68725584035869),(1215,3383643),(1216,2892123),(1217,80273610948698),(1218,76170628643448889009602715),(1220,1134987379708313724),(1221,1008886590141939808),(1222,837749804301860922),(1223,2028448957264014187371642338213922),(1224,9335079445721964486863),(1225,1040449725382910154),(1226,1139536065151606984),(1229,14905419600110645796898),(1230,3481903),(1234,968387732895359118),(1235,1026944424327389391),(1238,113810661916807),(1240,3383607),(1242,563001634427650090),(1243,837768498281513018),(1244,16980418780),(1245,3449175),(1246,3088727),(1247,175930249535536),(1249,3800452647788931833870),(1250,117659958689849),(1251,1396148323769171990),(1252,1008923976489705526),(1253,29319845722928921377816598),(1254,3416445),(1255,123157516910649),(1256,113811266068650),(1257,14315123807345938333762),(1258,16980418748),(1260,102816485294234),(1261,100065222270992),(1262,102814740168794),(1263,1058448728581857446),(1265,102816082477195),(1266,111225787599529899735777297),(1267,113811198787734),(1268,231462834962488),(1269,1396146124410445865),(1271,15100985401),(1272,1040432130981970062),(1273,126450683011155),(1274,138548934582331),(1275,1035930179346415677),(1277,1135035759427665981),(1278,1612350795918393382),(1279,1053965465020031072),(1280,102816149790859),(1281,932347939015483531),(1282,1085497268004847784),(1283,134702658117778),(1285,3481969),(1286,51681006321693),(1287,138553498763357),(1289,1080987070167130256),(1290,98967590600794),(1291,1040445877024571527),(1292,12765628834750780792858),(1293,3449203),(1294,8892375592454631850127),(1295,8634008580482332213386),(1296,1053956125546889354),(1297,819754099772031030),(1298,208915598639164),(1299,203418040549458),(1300,102265051635847),(1301,833263249520951440),(1305,563013731270230072),(1307,563013731605741597),(1308,1035927975893524519),(1310,9335151511563212128460),(1311,1139539913106481325),(1313,57180913598520),(1314,114363102478511),(1315,139100838338653),(1316,102816753819802),(1317,4612208495364770594872),(1319,27649343544),(1321,1080963428250878096),(1322,139104060407989),(1324,936862532081139847),(1325,16617053857904989653505839888341221385),(1326,8412526042313250930856),(1327,68725987041368),(1329,206714092298296),(1330,8892393619499203035336),(1331,828762947891413043),(1332,1080977169931051089),(1333,8486150848334338334799),(1334,1630361895893024810),(1335,1914088672417366058),(1336,8633913992245169733770),(1337,1396148323836420118),(1339,529894860258115900105365585975),(1340,128657693171867),(1341,270248416993689626),(1342,1139543212648317098),(1343,307042983687456028022492430370),(1344,130303873360014),(1345,103915594293390),(1346,1711436585663037499),(1348,96218677321870),(1350,1026944424662982860),(1351,129207784136843),(1352,94907133839717774592892954),(1353,9335115473968086614172),(1354,1585329197751697487),(1355,1058448728581857422),(1356,27649310768),(1358,51680804986897),(1360,1693422185206972441),(1363,1540281106178449430),(1364,129204361674891),(1365,1914089222441615402),(1366,113813011087535),(1370,1085492869623087313),(1374,106394770212925612774662238),(1375,56826413423925238221193367),(1376,12215058489),(1380,131955757547615),(1381,3579078226249758760989),(1382,68725785690168),(1383,53332622934104),(1384,423388948615282714),(1385,13355924648406880313355),(1386,563003285842878538),(1388,13356005721448725102666),(1390,132502963167313),(1391,13873392827815451885593),(1392,134702725243050),(1393,114363102093451),(1395,206715166064665),(1397,139104395690157),(1398,3407966),(1399,563003286044213277),(1402,1855551773738893372),(1403,68009973379526243141140614),(1404,423371354281533466),(1405,423369154989801494),(1406,423386197420032025),(1407,114363102478471),(1411,8486466158589753508040),(1412,522479686094930008),(1413,1058449279075868826),(1415,8892380109248801398926),(1416,1612350795918622790),(1417,1085463729074946190),(1419,21475328025),(1420,8486322025257252274310),(1422,1062978719843991756),(1425,63777580482585),(1426,76171182131349388753494155),(1427,1085496718383251629),(1428,68725785452592),(1429,103366643826845),(1430,71333560152741101678542877),(1432,6308683824),(1433,508963937866678320),(1434,1053937981860438159),(1435,12987516751868013969462),(1436,842269349062525062),(1437,1085497266527731768),(1438,247615513981987629636415406086),(1439,1085463728604979342),(1441,579425459516329135913662243016),(1442,1585329197751664719),(1443,9335137998015013961932),(1444,517249969260297448407461202620828797698114),(1446,481935743771099215),(1447,8892357587952868196564),(1448,114363102445743),(1449,1062978719844114637),(1450,29319919527921814285729866),(1451,842273196279382070),(1452,113652309221987349571502152),(1454,1058470171071824010),(1455,139104060408025),(1457,1612345298024587305),(1458,122105197364106410166902818),(1459,127008626122806),(1460,132506990485703),(1461,508963388647735343),(1462,109413622153383),(1463,132506990485680),(1464,111838108835818465202454612),(1465,1630361895557636173),(1466,896316391606640786),(1467,76473192009122789901680778),(1468,132506990739537),(1470,6899902037117254189202),(1471,842273197286178962),(1472,1049465169229701254),(1473,1058449279075721355),(1474,463920795304517711),(1475,136128400889713847613745612530154444308486),(1476,1040428282691272873),(1477,1139544862049927341),(1478,247606446115881703097323814922),(1479,103366643761299),(1480,1085497266528559277),(1481,1612347497450889286),(1483,72846267160997539205456072),(1484,1085481323207401670),(1485,247614002861602096447494873094),(1486,15089945614031377539106),(1487,1630433364417462314),(1489,896344759033901351275193958474),(1490,270248416456818714),(1491,1135011021960085660),(1493,98416425255046),(1495,842273197621723275),(1496,1049465171377447046),(1499,1396148323836420134),(1500,175925820260381),(1501,8265082711149895884847),(1504,118207634554904),(1506,2089335797133173826439968242941962),(1508,8855274904080005603375),(1509,13651113082135461191735),(1510,72543814313632103021019278),(1511,423364756406353958),(1512,103366643761291),(1514,648571678695759951),(1515,846779546095444138),(1516,508963388647661593),(1517,1441220604195102737),(1518,100615448510550),(1519,963870386017198219),(1520,139103993028781),(1521,846779546095444141),(1524,9298244509316563935374),(1526,62128715694127),(1527,1026919682631098536),(1528,139104060145844),(1529,127007553347719),(1530,102814606057614),(1531,846779546565034131),(1532,8670996648620509708426),(1534,101716571013289),(1535,9334894774494990540970),(1536,6862977020473640075402),(1537,1139543212312354989),(1538,1139539913509036205),(1539,1134992874514653275),(1540,1008891537675518010),(1542,1008892088639234076),(1543,9298239938639143043128),(1544,8892375604000980631728),(1545,1008908581582118970),(1546,56826228627673894269403165),(1547,508960090515767375),(1548,103366643605651),(1549,6774904225824438227951665614864398),(1550,118209245298823),(1552,138548934877277),(1553,1053956125547159690),(1554,138548129734672),(1555,1035927977034801206),(1556,1139513522210095274),(1557,8670987641421523443850),(1558,1058470170803527855),(1559,1053969871657287846),(1560,138553297805468),(1561,355817359065563153),(1562,96768768532615),(1563,1139544862318485692),(1564,1085496717980590253),(1565,1139543211641364653),(1566,1657386792527913008),(1567,1657386792527913007),(1568,100948885029553636389298190),(1569,1441251945980854319),(1571,1013423729169260689),(1572,963872585039945786),(1573,83568655515672),(1574,963870386016690230),(1575,5608467799828595417175),(1576,891813343278465159),(1577,123155503587415),(1578,123159664853081),(1579,9298212923638247186507),(1580,824239005419749462),(1582,128104850071694),(1584,1053956125748215946),(1585,842274297670394003),(1586,103371643502711450154688534),(1587,6936818041062713122950),(1588,84122774093878),(1589,1859751),(1592,1612347497450889254),(1593,1134986277444886544),(1594,9298086833846011830353),(1595,7600761199081552486428),(1596,1135039057962598461),(1597,130305752514731),(1598,100616522383502),(1599,15772459214),(1600,16175112368),(1602,72846488521905530851418279),(1603,579425459516324614717687545990),(1604,69521130766643865874161798),(1605,4219253764885110406635521900691482),(1606,792729752087707787),(1607,100616790794378),(1612,132505044328583),(1613,824254949210833034),(1614,8265069165717538734161),(1615,3357703786016069435418),(1616,56221839838157080735432850),(1617,936862533691826311),(1618,1589820702147141654),(1619,564555066033151200969620537478),(1620,828762948696924295),(1621,8671005660219421343883),(1622,100615649910926),(1623,12618581870388051640342),(1624,13355924648408021327914),(1625,8892389113699277291697),(1626,1058449279075877039),(1627,1058442681200779430),(1630,827014676888993628745944915982),(1631,123616354679154344234074141),(1632,1666395640378908759),(1635,1135006073687965813),(1636,124806650757288),(1637,8412557571359201657000),(1638,1026919682631073959),(1641,1612350796187099206),(1642,1693417239149862968),(1645,18777373921608059924081185396179214370),(1646,68010194884602205730046104),(1647,846779546699481258),(1648,9335133493863080468652),(1649,9335133493863080427697),(1650,9298240006267967250602),(1651,6936818045460759527558),(1654,100615448510488),(1656,810742502202212376),(1657,1053941280395296874),(1658,846779546028318867),(1659,25233760344),(1660,927840490828922958),(1661,8486430115490425069607),(1662,126451018653786),(1663,1008919573410086987),(1664,8633913996085943459883),(1665,8264843986837359870045),(1666,1008905284121591904),(1667,810742502202146832),(1668,1035926881885814886),(1670,96218677297287),(1671,175929444237359),(1672,1819518574713471015),(1673,15828315339213513621526),(1674,13577884628611884597296),(1675,132502896590993),(1676,792729753027199111),(1677,122408351372412926619615298),(1679,436900847008981018),(1680,8744598960837414461610),(1681,123315045737123898500644930),(1682,62128715653167),(1684,9335016375533689962582),(1685,102266863099993),(1686,1058442681200550027),(1687,1914089222441812010),(1688,64685169089639385337479254),(1689,932345739992227975),(1690,8892294512816187367510),(1691,1067478468093370536),(1692,14020088509750865256508),(1694,815235655328219274),(1695,1657386792259280913),(1696,1253471),(1698,63145347823023719496319548222385512474),(1699,1693410641006223415),(1700,13208332681419566997542),(1701,963839045975851037),(1702,1085495067035623600),(1703,9335137998015349260457),(1705,1049465169229701263),(1706,10884029392041627942946),(1707,64684505060910222651138134),(1710,117658280968208),(1711,1139543212648267893),(1712,436900847009005597),(1713,113261912113209),(1714,563012082136997935),(1715,819754099772031033),(1717,123709420126224),(1719,109411734719758510718410799),(1720,1080962878159519856),(1721,27203930336646697224339496),(1722,594245071879327059109264850984),(1724,1049464069583937707),(1725,13208350699117684908079),(1726,113647882516860699668856888),(1728,106394327491067840591282268),(1729,9298212957725321977899),(1731,1134990677303369817),(1732,837753100084912186),(1734,1010193227901060130431339872281),(1735,9298122867041077305433),(1738,1058470170803527819),(1740,508963389050650680),(1741,4612208498113751269468),(1742,8855401009271242760281),(1743,8855328947281171587153),(1744,113809789468811),(1746,8634085101539662078048),(1747,837755300987248698),(1748,594280737700078172957720641583),(1749,9298167905234495193148),(1750,76171182140359338062487722),(1751,1035913683047768091),(1752,842273747645841542),(1753,1035945572240769113),(1754,138548666605592),(1756,8671005660219421614219),(1758,1135030265761988697),(1759,487301631484064890391735115939970007236679),(1760,9297807593624872656977),(1761,7674777890848593273003),(1763,15975362285431414972430),(1764,70729023460506727251017897),(1765,8265105214309727010905),(1766,1080987070233444441),(1767,289709707295951491680969261090),(1769,594267742928275589939755794544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521674 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c30684cb019d 0x4b406a81790a6a 0x21f44098115025e 0x1e4c0a887f11146) (w 0x185436e86910db6 0x189440a86570612 0x19442be8051147e 0x1b8450585ef0b62)) (q (w 0x2ccc4d380d31212 0x1f4418b8853058e 0x95c204889f1a82 0x10d456484370f62) (w 0xdc02088a5132a 0x4063842f0142 0x19c4c740638362 0x132c136813d00ca))) (q (q (w 0x204c306860f09ae 0x1fc423288a310fa 0x1a4436d879302a2 0x195c18486150dba) (w 0x16c4328857d0af6 0x24243708a0b0bde 0x214c1638b33134e 0x227c6a087d1062e)) (q (w 0x10dc3d882570812 0x22944ca84351592 0x10bc05080370082 0x1960d88001018e) (w 0xfdc0a58a770ae1 0x19429a85a707f2 0x17bc2d8863300c6 0x2ccc37085731416)))) (q (q (q (w 0x1024163890904ae 0x1ec421a8ac910a6 0x34c0638001086e 0x1f4418b80510362) (w 0x601b80411a82 0x286445d4037922a 0x19d2020c8e1113a 0x18e000811d0626)) (q (w 0x19600081970d6d 0x2312033c3e3172d 0x1c7c50c40a19b4a 0x223c20988b88157) (w 0x31e2ba8d3e817f 0x2dba069c2431901 0x456740d58b96 0x436560833e8217))) (q (q (w 0x1ea208cc69b1139 0x231a09cc7b9032e 0x49c60e40a18142 0x90c1848bd6827b) (w 0x65c43041b18676 0x6c419f41d991b6 0x77e0008ad08363 0x27542e5839714c9)) (q (w 0xeec3b384d883fb 0x448742158002 0xaa6000848884f7 0x149218bc0010a51) (w 0x426e432f8002 0xd3600084da8697 0x149a1bac00109b1 0x4291439b8002))))) (q (q (q (q (w 0xeae000848e8753 0x122a1f1c0010921 0x427043e58002 0xfb6000895687cf) (w 0xfca1f8c00107e1 0x41f743f38002 0xfd600083f487df 0x2b321fcc00111f5)) (q (w 0x457d43fd8002 0x10060008afc87ff 0x245a20ec0010989 0x434f44298002) (w 0x11060008796885f 0x24f2221c00115d9 0x432e444b8002 0xdc6000837088bb))) (q (q (w 0x1e0a17ac00105e9 0x41b344738002 0x1fe000807e86cf 0x2ca21b7c00106dd) (w 0x448d44758002 0x11fe00089b488f7 0x24921ecc00107b1 0x435444838002)) (q (w 0x122e00089108913 0x23fa199c0010665 0x4584448d8002 0x12460008c1a891f) (w 0x1e22249c0010f29 0x433a44958002 0x13060008b30897b 0x3512262c0010d31)))) (q (q (q (w 0x436844c98002 0x13560008d648997 0x358226bc0010f21 0x422244d98002) (w 0x136e0008bce888b 0x347a26ec0011385 0x407c44df8002 0x13860008d8081f3)) (q (w 0x349227cc0011419 0x45f6450f8002 0x145e0008af88a23 0x303a28cc0011b31) (w 0x46cd451d8002 0x133600084cc8a3f 0x3192291c0011b55 0x462045258002))) (q (q (w 0x14a60008abc8a4f 0x2bba298c0011485 0x43b045698002 0x131e00084c68b0b) (w 0x2a7203ec00100f9 0x404f45878002 0x164e0008c16813f 0x2921e9c00107a5)) (q (w 0x406b40a58002 0x60008b5481af 0xadc0b880270481 0x1c8c225459f8506) (w 0x2c1c1f08b428b57 0x1fa2dcc4350bfe 0x1c641d545d3847a 0x18e27880628bbf)))))) (q (q (q (q (q (w 0x2c7225ec11d0979 0x8f221dc43b0be6 0x22a22f4c23b1aa6 0x227a2f9c3bb197a) (w 0x1bca1ccc8b50732 0xe6a30ec4af096a 0x36230fc40b09ce 0x366691866d0636)) (q (w 0xea2314c5d71721 0x191e252844b12ea 0x110a325c12f0e6d 0x2c646464f939a) (w 0x199e372842e8cbb 0x135a335c1d505fd 0x78417a466f8486 0x1a0618e8d0e8ceb))) (q (q (w 0x19b2345c9810695 0x6e418d46918416 0x192a34cc33f0676 0x1b3461589e30576) (w 0x1a6e0d589308577 0x77a34fc031143d 0x115c1f346a988ae 0x1ace14f86548d63)) (q (w 0xf1a35bc2c70561 0x2db41d746bb87be 0x329a1d7c1b50046 0x802006c00d0012) (w 0x85c26183c91b86 0x140488c888d8b 0x1f7a048c1ff0406 0x8ec03f41ff82aa)))) (q (q (q (w 0x90c4e888f48da3 0x1bd63918a188dc3 0x20ca37bc45907cd 0x115c1f146f98a06) (w 0x1c36498807e8e13 0x10f2388c24f0cd9 0x2a6239bc9950a5e 0x115c1a6473d806e)) (q (w 0x1d3e5718da08e8b 0x1d86436879d0fe9 0x12323b1c037149d 0x172c1cb47678812) (w 0xc2416087628ed3 0x169c1ee8b1c8ed7 0x17c401b875e8eef 0x1dfe16c87ce8efb))) (q (q (w 0x15623c0c1f70361 0x115c1b7478386c6 0x1914329889c86df 0x191618485b10c2a) (w 0x25523c2c2570bdd 0x1e2622e873d1416 0x17623c8c71907c5 0x92c39e45d9864e)) (q (w 0x17ce2f983f08f2b 0x1172350c6a10885 0x10e42ff47978e06 0x1e9612b84d68f33) (w 0x1e9e172878100fd 0x2e242b18b271029 0x158e0fb8d350476 0xcba3f3caab08b9))))) (q (q (q (q (w 0xc946ab480589d2 0x210e2c18600903b 0xe0a422c1590fa1 0x1d4422e402b8056) (w 0x16cc01b8af48707 0x212601b872a908f 0x20ea425cd8d0735 0x2112465c8530a1e)) (q (w 0xfe439e87f1058e 0x10941cd484590a6 0x1104146867091af 0xcfc1058255063e) (w 0x4cc01b86db0676 0x190c17488131146 0x2396275834a8ce3 0x19a4450889f0782))) (q (q (w 0x204c3e880e302ae 0x239e08a885310fa 0xd3420f84530dd9 0x1c7c27584df0736) (w 0x182c1f3434d8886 0x228226fc3bb1962 0x239c44f834d02be 0x9ac13b8303022a)) (q (w 0x25e438f82ad0562 0x5dc3d884410886 0xc5412a82571152 0xcfc3c083090416) (w 0x228c36d872b0676 0x19c43f8887d1026 0x14442988cb138a 0x35743f8434d806e)))) (q (q (q (w 0x1b6c39e83bd04ae 0x27141a688ad006e 0x22b427d8052869b 0x271419d40538fe2) (w 0x1232305c6db0612 0x19b437684f50832 0x12b4259831502ee 0xf4c19d825504a2)) (q (w 0x204c45189c50982 0x42a20cc85310fa 0x12d418b46719096 0x1b6c20c4781883e) (w 0x10640a787f08833 0x109436188d68833 0x1cac20c87b104ae 0x279220cc60b0ebe))) (q (q (w 0x1e0406c460b84ae 0x1a6412a82510ce2 0x5643e882c70666 0x14c2d9860b0f62) (w 0x204c4518419115a 0xd342f0885310fa 0x1d7c39586db0b22 0x95c26040538f0e)) (q (w 0x14c4508d6b10a6 0xc2426b4053806e 0x7dc11d824301b3 0x22a41a6818d00a2) (w 0x9a220cc8cb00a6 0x25c40c0818512ca 0x2c2c5c7897b00ae 0x7dc11d89310bc2))))))) (q (q (q (q (q (q (w 0x22a41a6818d00a2 0x14e20c88cb00a6 0x8fc30083fb0ae1 0x205469a8583034e) (w 0x8fc2fb86c480af 0x9ac0fa8300869b 0x6340d7895d12e2 0x9044b38d3087f7)) (q (w 0xc8c57086528833 0x1a6626088528ce3 0x14c2361c1f714f9 0x31543c0c47b15ba) (w 0x15bc1a6484b9142 0x17543618099155a 0x2924150865514f2 0x15c191875b052e))) (q (q (w 0x14c45586c305c2 0x36c15242e180a2 0x15c19182810c4a 0x18042fe84cf0bae) (w 0x22940d7856712e2 0x22ac17089471406 0x1a64121805100a6 0x13fc2c08c1080af)) (q (w 0x18945a740db932a 0x36c06b8655093a 0xdc36d833b0612 0x1c60df8070854b) (w 0x181c3768b6512b9 0x16c424685990816 0x185432a865309c6 0x1c4298863d095a)))) (q (q (q (w 0xa2415288a10a2a 0x229443e88131146 0x1cac2a882431156 0x1d4421786c90ef2) (w 0xcec105830908ba 0xaa152c0370db6 0x210c11f8571073a 0x2052015c583034e)) (q (w 0x7540f5802b054a 0x223401b86db0362 0x1b0c454885300ae 0x90c02880531156) (w 0x257a02bc9c50d32 0xc240ea85990b62 0x1b6c3a8833b0362 0x229c29b803708ba))) (q (q (w 0x1a6412189c500ae 0x22ac36188a9114a 0x292a02bc05100a6 0x17d45eb8309138a) (w 0x14c45580510ae6 0x1c7406542a58b62 0x76c2d785f7152e 0x30aa065c1f70b52)) (q (w 0x2e3c54783fb0832 0x273432483091616 0xcfc36d86dd1362 0x16c44298243138a) (w 0xb8602881f70b52 0xb8415280cb0c01 0x22ac02881f70b52 0x34842ee40cb80a6))))) (q (q (q (q (w 0x90c26042a58bfa 0x6c21a6c85305c3 0x15cc4e2863d1206 0x22ac028834d054a) (w 0x4b436742a580a6 0x22b406582a4873b 0x271401b8928854b 0x177420cc57307f7)) (q (w 0x32c15281eb069a 0x14c45580510ede 0x15e3198057115a 0x27143f88d4b1465) (w 0xd345eb8309103a 0x158c0c088ad0ede 0x7dc02988ab0ee2 0x32e02880570a72))) (q (q (w 0x7dc06585cb0ce1 0x15c29c87710ac6 0x15e02988ab00a2 0x1bb408a84ef0695) (w 0x9dc233830708b6 0xee4307860d04d6 0xe542bf87430e8e 0x21f4451863f0c7a)) (q (w 0x14bc45040cb8762 0x185421984e30736 0x24044ba89c50196 0x1b7c371897f0f26) (w 0x1fc4204833d0db6 0xc24194896b0486 0x25ec0db85831a9e 0x214c3388bff102a)))) (q (q (q (w 0x16b43b885510a6a 0x22ac29c85cb00a2 0x99c06a40cb80a6 0x24120dbc3970d8e) (w 0x17fc2fd82430ae6 0x22944e281b7054b 0x194c32b847d0c2a 0x6de02988ab0b96)) (q (w 0x14e40c085cb17e1 0x2284224839a88b7 0x1b8c4468975086a 0xca419e8c330fe2) (w 0x1ec4204845b0612 0x14e42c1826512d6 0x6da224c2430ee2 0x6de02888150646))) (q (q (w 0x20ec0db84491a9d 0x1dc402988ab00ae 0x14406581f303aa 0xb3421440cb8a72) (w 0x116e16487628893 0x53462a44678612 0x214c16488a10916 0x122e3f880cb0ede)) (q (w 0x14be22385870f61 0x14bc4508a370915 0x20ec02988ab0812 0x214c16488ad00ae) (w 0x25ea245c0cb0ede 0x1dbc24582a50b42 0x32c23385390592 0x14442980531156)))))) (q (q (q (q (q (w 0x18044f486de8a5f 0x27143b7848b0a16 0x20ec42987b104ce 0x32c02988ab00ae) (w 0x14be29781850302 0x106430082431089 0x14c455876f0916 0x32e29780cb115a)) (q (w 0x5643f88cbf09e9 0x271462a85150676 0x204c4518247048a 0x111c450883b10fa) (w 0x214c26080531156 0x123401b872b0db6 0x22ac22388a108f6 0x56602b840900a6))) (q (q (w 0x194117874d114d 0x22a42d7843b03aa 0x1ec4039889f0776 0x5220cc3b1111a) (w 0x19ec124892f0666 0x11b41e7838d0de6 0x1064450848d08f6 0x1cc1f883f306ba)) (q (w 0x1ae438281590f62 0x112c36d867f0e56 0x228c4468037085e 0x14c455885310fa) (w 0x102406580571076 0x10e428587b0802b 0x20ec42980370db6 0x14c455801500ae)))) (q (q (q (w 0x7cc0e681b6802b 0x14453e86eb12d6 0x15c06580531156 0x5663b783fa8197) (w 0xb1c2dd41b78ae6 0x90c1fc873d0fe2 0x214c0dbc1b70c02 0x22ac00a80cb115a)) (q (w 0x18142cb40cb80a6 0x227c27183bb169a 0xfec19186250caa 0x210c2c0881506b6) (w 0x17542eb8d7b114e 0x18042ff85730b62 0x2294429805105c2 0x22a400a80531156))) (q (q (w 0x32c22e87511246 0x32e02b883b111a 0x214c06581b71159 0x32e00a80531156) (w 0x14c455834d0c01 0x34a432941b7802a 0xa9615286150ede 0x1ec406d81531095)) (q (w 0xc8c31285870caa 0x20ec45285d7102a 0x271415285f502b2 0x15cc00a805700a2) (w 0x14c45581b70b06 0xd3601b877881b7 0x271415285d502b1 0x160c2c080db06b6))))) (q (q (q (q (w 0x14c45588a500a2 0x1460db8573002a 0x214c26e806b0809 0xcac3d840539076) (w 0x15741ae80530492 0x15cc065845d1246 0x229c4298197036e 0x15c41d801500a2)) (q (w 0x1461dd87e6802b 0x14e18188290601 0x215c4e484fb098d 0x297202bc7e910c6) (w 0xf9a065c3250642 0x214442f84570776 0x193c32640db90aa 0x2c1c1ef8b4282b3))) (q (q (w 0x8bc1268bc8836f 0x1e5c3ae424d845a 0x1b6c3bc8ade854b 0x1af40168baa8643) (w 0x2ebc404402d9262 0x321c1fdc10501fe 0x279c04c8baf005a 0x90c1a0441996ae)) (q (w 0x1c6c11f843b8dca 0x215461184d10ade 0xc2420c8c4d1582 0x319c00a802d18d2) (w 0x279c06f83fb175e 0x9a21fdc09916ae 0x287a20cc5f918ba 0x11b604c89e7005a)))) (q (q (q (w 0x21844ba8435166d 0x2b0408685190dc6 0xc5a245c409189a 0x122a263c4a7194a) (w 0x15c442e448b8486 0x29c42d284190916 0x101c10b80b108da 0xbc61a8ca312ce)) (q (w 0x279c4d6810501e2 0x163a10bc0050132 0x10662b885f918ba 0x172c478844d1489) (w 0x218c32b85d10b46 0x215c3e484b70c06 0x5040a7813f029a 0x1442a813102a2))) (q (q (w 0x90c4b38217000e 0x264498884d047e 0x117e187845e889b 0x215c275868b0735) (w 0x215420483b1022a 0x85c09387e9080e 0x264226803116a2 0x614541897a88db)) (q (w 0x11b421a82690917 0x6940fb8a970162 0x264226803116a2 0x1f2425b847a88db) (w 0x4c40a8814d10ae 0xc45a8840908da 0x85c0038005089a 0x11b627d848c889b)))))))) (q (q (q (q (q (q (q (w 0x264002869f14e1 0x3c430452f889a 0x1d12007c409086a 0x215c1cd872b12fe) (w 0xe5c5968863001e 0x102405886c10f52 0x1fa4630811510b6 0xdf400a8855024e)) (q (w 0xbec42f8099047e 0x14611803112ce 0x3e10b852f089a 0x2cb41a58a6f0e41) (w 0x1b1420183e10762 0x8fc0ea82fb001e 0xdfc018885d12ce 0x49c42a8c230fd2))) (q (q (w 0x454226885f0a5e 0x3e04c8005042e 0x26458c856f0481 0x85c030818e842f) (w 0x113604c84050806 0x215c5b384eb1395 0x540a681550fd2 0x12645ba809110aa)) (q (w 0x1746d081ed01be 0xd7410b818f0016 0xfec22684090132 0x1841e4405d801e) (w 0x26402e840707ba 0x24600783fb089a 0x1fa442b8b671595 0x21540a6815508ae)))) (q (q (q (w 0xf2402f8da117be 0x24458c862d002a 0x113402e840707ba 0x3c1fd884d0132) (w 0x2a24058826880bb 0x15ac2d485f71502 0x27445a882411632 0x3c02e8099042e)) (q (w 0x1fa426c88548123 0x117a0c7c00f0522 0x10d43d4886104ae 0x1fa40c7885702ae) (w 0xfec42681150522 0x1024007809103aa 0x2ee408e8968831f 0x218442a8257061e))) (q (q (w 0x54421a87a90fd2 0x1f220f6c84d02ae 0xa4606f8855098e 0x3fc00a81ed10ae) (w 0x10240c789e718d2 0x7e440481d507f6 0x63e007805d0122 0x2ec20f6c11d11c9)) (q (w 0x2184431896b0aca 0x53c3d48425100a 0x1c7c39581ed0fd2 0xeac14887150e26) (w 0x31a407f878f002a 0xd74404884d01be 0xc2454941ed90aa 0x13ac03184bd10c6))))) (q (q (q (q (w 0x18e42b88550fd2 0x18c09181ed13cd 0x7541fd884d10ae 0x101400781f91012) (w 0x100c2d183c30762 0x1740488099031e 0x47418780f880bb 0x215402e81510fd2)) (q (w 0xfec426809103aa 0x16ac06d400f801e 0x18b42b5801516ba 0x3c1208a89036a) (w 0x554560879c80bb 0x1740ea80f880c7 0x2c426830f023a 0x4d41ba405d90aa))) (q (q (w 0x1a3438f810f01b6 0x115c553871b0e2a 0x543e48c4d1582 0x215442f88510776) (w 0x37c07f802d805a 0x1745ab81550296 0x2c6202ec00b001e 0x215408e80f903aa)) (q (w 0x1972048c84d061e 0x2443168af70cde 0x213402e8809061e 0x2445ab8bae8123) (w 0xb202ec05d1012 0x2132016c0df000a 0x30d4121802d09f2 0x3c0a58155020a)))) (q (q (q (w 0x1fa40a2802d80ba 0x43e1308d188123 0x1fa40168a2900b9 0x286460a859a826b) (w 0x63e1dd897f0e96 0x18f20f6cac10681 0x2b0430a8291904a 0x138c27684ef0caa)) (q (w 0xfee1448807109e 0x217c0ea83bb0889 0x113642e8a97047a 0x17d44ca852d075d) (w 0xc8c33886550d82 0x216c511826915c2 0x33a1d7c2310916 0x1a54067c34105aa))) (q (q (w 0xc7450c87250dca 0x217c1d7886309e2 0x1ea4403884f10b2 0x31ac61543418486) (w 0x6bc0d2844d0682 0x454009800510a2 0x1bd21a0c8550f92 0x29b418c875307f6)) (q (w 0x1de436d83bb03da 0xc7406741ed831e 0x15cc61740cf89e2 0x5464f864106ba) (w 0xebe3168ac1189a 0x16c43808b2d0155 0x105c2f7835d0a36 0x9840e588610066)))))) (q (q (q (q (q (w 0xebc42e81ed0242 0x1d7c3bc80cf10c6 0xeec0c786db0d1e 0x75417d824310be) (w 0xd04120823f1262 0x1ea43e4813510aa 0x454048815702aa 0x216c02e8013005a)) (q (w 0x2144403884f10b2 0x1072016c7e9001e 0x51c016405d8c2e 0x2ae2ef844a8123) (w 0x18a067c3130929 0x75441040638cce 0x1b6c3d381b110be 0x217422e80370ea2))) (q (q (w 0x213400788510c5a 0xb404387a900c6 0x4d60aa8ac10fd2 0x46c09b8a5b0145) (w 0x13bc341871f07ce 0x854383870109da 0x2d32051c3bb07e2 0x28c204853309c6)) (q (w 0x216442f885508ae 0x1ac4288807109e 0x540aa87c9016a 0x1fa404387a9026a) (w 0xb404680931012 0x10ec3ba40a3801e 0x31ac3098ac113be 0x9ac22b8c2b0a6a)))) (q (q (q (w 0x2c2c35e830910aa 0x540aa80a3026f 0x1fa4031884d026a 0x3c016808d0122) (w 0xd7c2068b868147 0x124406d8b4d002e 0x216422b83bb0e16 0x1c144288807109e)) (q (w 0x217c22587230e32 0x1ea4035800f10aa 0x23440480b5010e 0x4dc24e80150126) (w 0x213409a80150146 0x234048815500c6 0x54400787e9005a 0xcbc20a878c802f))) (q (q (w 0x1362016c849062e 0x54c3f487a9082a 0xb425b87c9029a 0x5c42b800f10a2) (w 0x16ac50c400f90aa 0xb620a847a802f 0x124a031c31102b1 0xa7c6e940918c2e)) (q (w 0x28e0d581a31ae2 0xc1a09ac1ab0f35 0x28c10c81350572 0x28c0d580e68147) (w 0x35c2051c1ab0f36 0xa7c11d8bfd043a 0x4d615a82be81cf 0xcb409bca1b1259))))) (q (q (q (q (w 0x277c11d82f70882 0x4dc220415984d6 0x24c498413799c6 0xbdc686418f826e) (w 0x9ac0bf8159031e 0x87c2d4813682b3 0x35c40f5823b043a 0x28c317877102b2)) (q (w 0xa0c378827d04d6 0x90c39e413793c6 0xafc073813482b3 0x1d8a073c0a3026e) (w 0x1dac15f418f8612 0x35c20d1c1370146 0x14720e5c2dd05be 0x72c3ef84ab19c2))) (q (q (w 0x39c0fb81eb0346 0xafc16086311156 0x196a051c0a3026e 0x3f408186f10f36) (w 0x2342cf40e78146 0x28c07382b70482 0x39c0fa8c8e81cf 0x13c43fe40a38146)) (q (w 0xe0c2ce40e791c2 0x68e1ed85c4826f 0x72e32581fb16f9 0x110a0f6c25d00fd) (w 0x175c50242158d0e 0x9d417a421982fe 0x8a61258228856b 0xb7e1e281f90b5d)))) (q (q (q (w 0xbd637581cd12d5 0x7dc11e81c31261 0xbde1948b2a847b 0x3a21a0c1fb17a1) (w 0x9743c540e991de 0xa1e13e82870476 0x226444b87351119 0x27fc460435f911e)) (q (w 0xebe1b287088707 0x17621edc5030791 0x44445b43fb8a06 0x10ee12483f88223) (w 0x442226cd9d1189 0x2312088c61108ae 0x1cf222fca69193a 0xc743d0448b9242))) (q (q (w 0x140e0fb85a8898f 0x28821f9c41707e5 0xd444c2451b8062 0x27c228ec0cd070e) (w 0x41c64d8db903f2 0x14060452d8132 0x14be2fb82688183 0x10122aecdc914b9)) (q (w 0xe921eec40707ba 0x1cd445c4563886a 0xa122b2c8df11b6 0x6145ff456f81f6) (w 0x160e252832e8b03 0x52a2cdc4a5062d 0x153469b459f9832 0x16ee0f9894a8b43))))))) (q (q (q (q (q (q (w 0x3a22e8c00b0e51 0xe9453240e99902 0xe5e4ea83968bb3 0x19a2efc43512dd) (w 0x59c3554067869e 0x1c62a180708c07 0xaa303c099190d 0x2c0e5402b84c2)) (q (w 0x19e1ab80668397 0x90c306c9d100fd 0x3322308c33f126e 0x9ea312c3270646) (w 0x4743fa427b859a 0x13bc27686ec8c9f 0xe662f983988cb7 0x21b22f9c2490f69))) (q (q (w 0x4444f9467188f6 0x1f4a33dc6a10d0e 0xe6c2538d8f09d2 0x8f233fc485062e) (w 0x3ec3c5423d8e3a 0x8f611e8c2a8d07 0x1ddc2ff8d790bf5 0x1f2a0edc1db0b9a)) (q (w 0x2e2c328468b85b2 0x1a3662b88ba8ca3 0x224446180a100a1 0x95c3c440a1915e) (w 0x1a56164884c8d1f 0x2d1a34cc2c910c1 0x212427041db83b6 0x1a7e164892689c3)))) (q (q (q (w 0x27d43f5831d10f1 0x169c2d085ae8d57 0x169e21a84c28b43 0x1b062ec84bf0a65) (w 0x2a5c4e88c7b0bf9 0x8c420c46c38132 0x15ac2d444198b4a 0x1b0c2fb84190482)) (q (w 0x2645a88b0f155a 0xfde1fb8cb28833 0x21da361c14f0f55 0x23d426b46c78826) (w 0xc5c2078d228deb 0x8143014701865e 0x81617882ef009e 0x211a106c3910419))) (q (q (w 0x87457546038c2e 0xbd43758b5104ce 0x1450f4707886a 0x1c4e3b6885e8e13) (w 0xfc238ac5750be1 0xd94669471d8776 0x61c1d282688e43 0x1fe44ca47258306)) (q (w 0xc3c3f747298a0e 0x22d41b28b108e87 0x1d3612484f88e97 0x1bba3a9c1e101f1) (w 0x9846a7475b8e42 0x1d2c67e88b68ebb 0x18ac51e474b913e 0x1e12315c34f06a2))))) (q (q (q (q (w 0x1594455476b882e 0x159412585ee8acb 0x110422e8a1b1416 0xfec5f1862f0072) (w 0xc04135821f0b62 0x175c51f862b0436 0x14cc20483270cae 0x18c40c286511272)) (q (w 0x17bc20480c28073 0x282c2b281570dc2 0x18c4220845d1436 0xc14180826b14f2) (w 0x18bc2d8821b064e 0xc9c0c28bf10072 0x6145f840c397c2 0xb643cf45d7864e))) (q (q (w 0x282c3b589370c57 0x10bc22e807f0dca 0x225c39788388ca3 0x5540ab86510f9e) (w 0x22ac35488b88ca3 0x18c415c823b0ca2 0xc1408a830109c6 0x175c2d8821f0436)) (q (w 0x18bc0618039064e 0x156201cc32715d6 0xa84359421b9b7e 0x31dc27582988543) (w 0x1f0214cc10b08f6 0x1abc33142b985b2 0xc9e16182c51082 0xf361e683d70b2d)))) (q (q (q (w 0x6ee0e081bb0ab5 0x175e43a853710e5 0x11ea328cc2710bd 0xc438446af894a) (w 0x1ace04c82411632 0xfd2370c1e11269 0xbd413343f58e0a 0x2d4c5a342f58dd6)) (q (w 0x10d4490472f8b96 0x321411f476d886e 0x1dd608181d68edf 0x11ea34dc0970d35) (w 0x2e8a3c2c8c51b9a 0x1e3646288c30706 0x1e3e46e831d0ff5 0xa5a341c9b90d05))) (q (q (w 0x16ec09d80090b46 0xddc2188b990792 0x1dc42c68005069e 0x162c31781cf0a96) (w 0x101209dc62f039e 0x16241bb83a7012a 0x22c466088a2839f 0x184a14bc5470a82)) (q (w 0x1c2a1bbc55913e6 0xaa21d3c8b5094a 0xe9c0888605094a 0x22a2088c3770706) (w 0x9ac08888a71726 0x40c01982bf06ba 0x110c38c89230d0e 0x7442dc844b08ba)))))) (q (q (q (q (q (w 0x31842c681cd038e 0x1431781cf0ae6 0x1efa088c0950276 0xca169c7b305a6) (w 0x32642c681c703a2 0x18bc0e780950206 0x1fc421d88ac838f 0xfe43f941d18f62)) (q (w 0x9241bbc6b11176 0x110c391868705a6 0x16bc1d881d10896 0x45409382fd14fa) (w 0x1fc31787710eea 0xafc1d3c26b0d36 0x71c018802f0877 0x4ec31781cf0222))) (q (q (w 0x4ee160848a8223 0x259c11f81eb08c5 0x4ec03f80970356 0x71e33d84428277) (w 0xbc15f82fd0ee9 0x6ac4b3869b143e 0x73e09d8005012e 0x7444a98b9f0ca5)) (q (w 0x1dd4093861508b2 0xc24147860f0c26 0x161c28885370376 0x229c43e889f1152) (w 0x248c03f80130f62 0x159414b845d0ea2 0x18bc0e784430d0e 0x30c0548afe83a3)))) (q (q (q (w 0xc2432a85db14f2 0x2a63ba81270a22 0x30e3dc87350f75 0xec457f84090149) (w 0x45428883770f1e 0x18540548775024e 0x23d403f81d1038e 0x1a1c2b2844b0e46)) (q (w 0x2a631781cf0886 0x63418081d509b5 0xbc51041d1857e 0x146a1bbc005004e) (w 0x9ac1bb82bf0052 0x2a609d80050152 0x23d403f80d903a1 0xbe617c877486ef))) (q (q (w 0x11661d881150d61 0x22aa231c5af060a 0x345423188a7187e 0x1dd417e85a90b62) (w 0x23d403f877105f2 0xdc3af844b0e46 0x2a6054862f039e 0x73c054810306ed)) (q (w 0x11ec68940a98276 0x102421a8c550896 0x9c07b802f080a 0x230209dc0a901be) (w 0xf220e7c8a70b36 0x25420381d1074e 0x135c160835d0612 0x22bc5dd85870e16))))) (q (q (q (q (w 0x4ec002847b0f6a 0x112c38c842b0812 0x74217cc0a9086a 0xb04350830904d6) (w 0x161c22b863709ae 0x12943da88af1776 0x2a421a813b05f2 0x7444a488a083a3)) (q (w 0x10d4204844b12ea 0x70c21d41d18152 0xf8451582670792 0x2bfc30085fb043e) (w 0x1403f813b03a2 0x2bfa088c0a90222 0x11ec682413b8b7a 0xb0415f827d1b96))) (q (q (w 0x102421a81c38e7a 0x19e4317813b03a3 0x984121896703d6 0x287c01781ab047e) (w 0x44434d8097000a 0x90c0e8413b8152 0x1c9441e86c483a3 0x19e4317813b03a2)) (q (w 0x8fc130896703d6 0x1450f802f0356 0x2a4088869b012e 0x30e06187b28153) (w 0x1f52088cb6b1189 0x11ec3c288c117b2 0x102421c843718aa 0x44209dc07f0152)))) (q (q (q (w 0x373a088c7d505b2 0x2224415820b08e2 0x2f6458b873d0c7e 0x10bc37282d90c82) (w 0x42c1ea80370ef2 0x1bb431041d188f6 0x144461f83d3083e 0x1f0c3e687df09ca)) (q (w 0x42c1ea81d10fa6 0xdc3af811108f6 0x31542218687052e 0x1f6c16c83d28223) (w 0x315408888db1182 0x44603f80a902ae 0x109a0e8c1570151 0x42c1b183d509ca))) (q (q (w 0x31543ea870b08f6 0x1f34225871903a2 0x1f4c3e887d70fb6 0x1784054809d07d2) (w 0x315401b8320813b 0x4ec08881d1013a 0x27631780a902a6 0x1b1415f83571995)) (q (w 0x70c39e84090582 0x8fc121825b12ce 0x1450f802f04be 0x21404e81ab12ca) (w 0xd5466e41118152 0x44421b86c5036e 0x8fc4b3800518c2 0x2740d589650c5e))))))))) (q (q (q (q (q (q (q (q (w 0xafa088c0a9010a 0x4ee0908ccb05ba 0x22944598dcb0e15 0xd740af813b0312) (w 0x44407b803d0066 0x8fc12d844b0e32 0x2740d5896704be 0xf9201ec0a9010a)) (q (w 0x8e43ba40858e32 0x296204ec007000a 0x161c3da4027804e 0x3de002846e8153) (w 0x1182088cc551645 0x97411d41b788ee 0x18a0e1c1ab03d6 0x18e23a848d0bce))) (q (q (w 0x74635e8ba71615 0x11ea10fc18114a5 0x1f9211cc24b0f12 0x97e16882d70c72) (w 0x1cac1d485e30121 0xc6c324427d806e 0x7043f187f70bc6 0x17bc147869085bb)) (q (w 0xa2c34442f98c92 0xbe42d985c10e5a 0x15ec6918d1b05ba 0x1fdc247863b0382) (w 0x13cc30b87ed0fc6 0xdc3c387790ebe 0x97a145c4411436 0x1d7c3c3828b0966)))) (q (q (q (w 0x1fb43f187f7006e 0x211a145c4f30c2e 0x286c5b8818b0636 0x18f466a857d0882) (w 0x1ce41dc80370ef2 0x12cc6918d1b13a6 0x13dc14583fd094a 0x1f8c3fb8c0709e6)) (q (w 0x1fd430b86430fda 0x1cb414686888517 0x185c31e8cd50afa 0x16fc376825f0b82) (w 0x2443af87871436 0x1fdc01b8441092a 0x185c28f87ed0fc6 0x12cc01b877905bb))) (q (q (w 0xbe614587f5095a 0xbe401b827d0411 0x82630b87f50516 0x62c24484530fe5) (w 0x1704396866d0e76 0x1fdc24a8091051e 0x185c28f87ed0fc6 0x123c31f863b0382)) (q (w 0x17c20c5c34d0c2e 0x15ec1c8863d066e 0x12c40aa87c08383 0x1d7c3bc81c105ba) (w 0x185c0c58037092a 0x554104418b8412 0xf3c1b887ee8383 0x1e8437d86f3086e))))) (q (q (q (q (w 0x434347883f173a 0x1fb43f187f7054e 0x12c422587050db6 0xdc3bc8cd50972) (w 0x12ac29984090c2e 0x12740c584e30f82 0x8240e082b907fa 0x62c31787e88317)) (q (w 0x70415c8cd50ff6 0x62e30b80370ef2 0x70615c8aa10f81 0x1ac2104cdad0b51) (w 0x1c7213ec3bb023a 0x95c3dd428b80e6 0xbe6391837485bb 0x59c0b58cb1104d))) (q (q (w 0x230c00b88908643 0xd363168018802f 0x7dc1048ce51969 0x139420786f286c7) (w 0x187c30e810b08f6 0x1cf21b8c44b12ea 0x195a16ac24705aa 0x172c37582f5043a)) (q (w 0xbd43148aea86ef 0x1d8c349820c85eb 0x13ec225856908da 0xea61eb8932874f) (w 0x30e21dcc2d9124d 0x3543b443cf8ad6 0x101c0308a1e87af 0x19840308c6087c3)))) (q (q (q (w 0xc6c22d440f870e 0x6ac0d6807c884f 0xf5e1eb86ea886f 0x10ee556856d0b5d) (w 0x30b40148b811439 0x17a2014c9df152e 0x12ac06b44638bea 0x17542ec446d85b2)) (q (w 0x1154309446f869e 0x1d5c32f86e704e6 0x17942e48a7f0eaa 0x13400d820f037e) (w 0x31c411784db071e 0x1174491842f0d72 0x4dc1e884430d0e 0x36d4247401b8a6e))) (q (q (w 0x1f6c139c7d90e62 0x12fc24e83c31326 0x1f3c25d87d9151a 0x248c3998b10871f) (w 0x1f643e789a708ba 0x81c41243d18976 0x18ec3248599051e 0x11a43bc87870ea2)) (q (w 0x244244803708ba 0x1f842d8861707fa 0x1f343e1883d0bb2 0x1f6c29b83cb0fb2) (w 0x90c11286d08123 0x7540c6838b0e2a 0x86c09b855b1622 0x18641d8875f1246)))))) (q (q (q (q (q (w 0x123c1e8803708ba 0x14dc04887df0aea 0x127424287d70fb6 0x269c54683cb097e) (w 0x1f7425d87d90f9e 0x19c2ef40918c5a 0xf441c787de87a3 0x269c04883c31326)) (q (w 0x12ec3ec8a8d0f9e 0x12fc24e82728123 0x1b02139c7db0976 0x1f7c55a80670b9a) (w 0x12ec3ec8a8d04e6 0x2e7426b40678c5a 0xfec2ed86f30612 0x186458887e106c2))) (q (q (w 0x1cfc14986150c2e 0x1f0c2208531091e 0xf2c24e87d70f9a 0x15d404887d9151a) (w 0x18b43ed85370fbe 0x1662139c0670fba 0x1bcc33685b703ba 0x18643a88b1106c2)) (q (w 0x117439f82930376 0x1f2c2208531091e 0x1f7c2ba853704e6 0x12743eb87cd0f86) (w 0x1f743ec8a8d0796 0x18b43ed809100ce 0x2ad431684d280cf 0x19e3ec84bb00ce)))) (q (q (q (w 0x12743188ac10851 0x19e03387e10c2e 0x1f041de86311581 0x1f8421786e502a2) (w 0xe8417089628123 0x26542428c4b06f2 0x2443ec8067169e 0x9ce2278b4c8377)) (q (w 0x2b045d785870f8d 0x55c5e087cb0f3e 0x16ac1a58115023a 0xeec0dd82730936) (w 0x2ad43e7843d0fba 0x1f043e9899509c6 0x1f640338b4f0a0e 0x1c1a0ddc6310122))) (q (q (w 0x20d420280d5015a 0x2d3c4ca81bb06e6 0x19c3ec8091156a 0xc3c18a8b8c8377) (w 0x1d8c09b82530096 0x2b04260850d0b0e 0x12143eb86311896 0x14cc223879f0812)) (q (w 0x1f6c29b81510f82 0x1dc45a387dd0776 0x13fc35a87cf06aa 0x1f4c03380910376) (w 0x1214625404b8c5a 0x246560873c80cf 0x1f7c0ab879f04ae 0x12e03382a70096))))) (q (q (q (q (w 0x5ba033cac10ec5 0x2eda092c1250246 0x139c4e94137864e 0x39443041bb89ca) (w 0x12ac3e942738fbe 0xa4e1d583e308ae 0xc9e3ea80e5195d 0xd5613b826d12a5)) (q (w 0x44c13f80250085 0xe5c2ff40258936 0x10fa021c34f0baa 0x10d4201427f86ba) (w 0xdce316801486c3 0xde604b837d0e11 0x812165c2cb0aa5 0x6f60de82750586))) (q (q (w 0x42a102c25d196d 0x97625b8449148e 0x34fa1c7c94110ed 0xc3c3b143ab91ee) (w 0xf464bc84408797 0xf9a1fdc1d50569 0x22bc4618cff0b56 0x104c63c443d822a)) (q (w 0x2843b1848d0232 0xb8411f443f941e 0x18c40078093089f 0x13bc276882488ab) (w 0x225c43d87ef18e2 0x1662234c16909be 0x95c1298b7314fe 0x22d43d9831d0a6e)))) (q (q (q (w 0x82c0b484690fe6 0x16641da8a7e88ef 0x14dc12b82530b3a 0x22d444787b3063a) (w 0xa421dac20b0fe6 0x114c3048897076e 0x77c26f834b068e 0xdc3bc8477076a)) (q (w 0x1d44491844b0e46 0xa46105816908ba 0x2a3424d86d708c1 0x27ec67988df0086) (w 0xbec14888cf05ba 0x1d8c0ea81eb0462 0x18b408a81b10e7a 0x9ac01b86db031a))) (q (q (w 0xb8c56082ad04da 0x4f4003815502ae 0x694018818d020a 0x3c220897908aa) (w 0x10e60e83790c62 0x127424d81b70225 0x2b044e781530532 0x1b5c66641138582)) (q (w 0x35ca0dbc46106b2 0x11ec23483d50726 0x1c8c01b872b065e 0x11743a889230896) (w 0x298c30481bf087a 0x126c24e863f0a62 0xa440a982e3036e 0xbec39e87630416))))))) (q (q (q (q (q (q (w 0x4540d881d503d6 0x1de436d81a50c5a 0xab4136826b006e 0x8c1bc80430226) (w 0x1c082813d0062 0x63460e844112f2 0x6de318800f08aa 0x13ac0dfc5150ee5)) (q (w 0x230c45b87fd1132 0xab40b481b7119a 0x1c1bc80430226 0x41408a813d0026) (w 0x11540118031031a 0x112c39180370e56 0x18c4007844112f2 0x2c42974023983a))) (q (q (w 0x30ac2818b511502 0xc40d28023152e 0x24c002853b08aa 0x10e6c388c68047) (w 0x1232058ccff0f19 0xb1c3b1411389d2 0x1b3c1708b56827b 0x8c0968b390c62)) (q (w 0x5a40b78b7e82d3 0x2e3a0dbc023054e 0x2382118c1b708ce 0x127407483fd01ae) (w 0xe143b28d4c81d3 0xb7446f80e90936 0x1b6c31687130592 0x279c1538023006e)))) (q (q (q (w 0x3fc0a58233010e 0x8c40fb81b702d2 0x324233830281d3 0x5a40db80e90193) (w 0xd6164803481d3 0x1a343df8527118d 0x19142cc4231913a 0xed40cf85371962)) (q (w 0xc7c33181330d46 0x33dc21483fd0c36 0x11743a880370ef2 0x67e0dc81650416) (w 0xb8c0a68155087d 0x258c3c5832d03a6 0xe141a883530746 0x740cf849d0936))) (q (q (w 0x9ac14082af12ba 0xc0c67a81d5046e 0x130418481b10486 0xba4111845b0592) (w 0x52c0118087054e 0x11044bc80370db6 0x6dc07f89e70c5a 0x324074859102d2)) (q (w 0x322074c169036e 0x127429840c982d2 0x18b43b2849b0592 0x15cc0b489e70046) (w 0x6dc07f80e90192 0x8c318800e8047 0x5a40f88bae8047 0x132417940238046))))) (q (q (q (q (w 0x32608e84f10626 0x1404681f91631 0x80c07d830281d3 0x14dc69740fb830a) (w 0x33f42cc416988ba 0x67e22e875100a2 0x21ca0d8c4a5115d 0x31c20dbc8750906)) (q (w 0x54c3d941d38aea 0x21cc6bd884c83e3 0x107c66d429190ea 0x21b4609810a85c7) (w 0xd6613a86748627 0x112c3918975037d 0xde62c98860837f 0xe1626889bb0881))) (q (q (w 0x1a821d1c6670671 0xf2c43343b588ae 0x7bc43a43b78fde 0x145a0f7c8b70ffa) (w 0x36bc3fd843d861e 0x114e2338aea887f 0xcea22ac64f115d 0x1186164863d1206)) (q (w 0x1302233c36912a5 0x1dc03a86691336 0x7540c7830088d3 0x9dc43a846900ca) (w 0x25745db826b04da 0x233444388d9032e 0x19621786c90592 0x14dc5b1835512b9)))) (q (q (q (w 0xd566bd8543032e 0xc2416282470671 0x9b413b830112a6 0xd5223bc1d504d6) (w 0x32c42af834306d2 0x10bc3648537032e 0x11743a884410e7e 0x10242ff80a686ab)) (q (w 0x1c74121824b0b62 0x254c234822b033e 0x117438186b9054e 0x1b24156819513d6) (w 0x1bda053c2c9085e 0xc543b14117822e 0xeec08b82c9014e 0x1bba053c4430e3e))) (q (q (w 0xc1c009812f025a 0x232444281d508ee 0x63c181411784d6 0x9ac08b84df022a) (w 0x10fc16480a710e6 0x1941aa88851192 0x1c7c21786e50266 0x11743a883210886)) (q (w 0x2d8c233848280cb 0x29e29b81971962 0x45e15781a10559 0x1222099c74716b1) (w 0x1e0a0cfc45108e2 0x185c09941a18726 0x4ce42788591a36 0xc86431847910ad)))))) (q (q (q (q (q (w 0x283c22f848d0141 0xda622b8b4c8143 0xde6428837910ad 0xe1445d82cd07f9) (w 0xaac350443f81ca 0x115c1c2861707fa 0xaae3e487d30fc2 0xaae155843f0641)) (q (w 0x902190c12f175d 0x161a21fc093035e 0x5cc615445185b2 0x2e3c11b859e88cf) (w 0x359c3b14469825a 0x11a4184832308e3 0x69c0d7832102da 0x189453e44778c5e))) (q (q (w 0xfcc3d9426984d2 0x115c243888f1172 0x1bfc3c982af0c26 0xb2419c86db1362) (w 0x98411e853500d6 0x1af4184826b04d2 0x7dc121812d171e 0x26423380870132)) (q (w 0x277c0fb8931087e 0x11dc317800f0642 0xa740a38302847b 0x1d8c18485db065a) (w 0x1bf41dd881084d3 0x4b44ee829d8d62 0xda44c1432d822a 0xa0427186fd1022)))) (q (q (q (w 0x3ee191830301f6 0x117a191c5ab0659 0x138c2ff8b5f0a66 0x14345a685b10812) (w 0x9a2028c45700a2 0x14e450a82698056 0x9a4679432d8132 0x33e219cc0990a72)) (q (w 0xcb419c805104d2 0x8ec0ea82c901f6 0x21c035853905c2 0xc8404980990646) (w 0xcea028c62f002a 0x14422740fb8592 0x5423b800f047a 0x7342c740518c5e))) (q (q (w 0x2fcc1bf85710bf2 0x146028807e839b 0xa4c38d86e501f5 0xc2406f8c2306ba) (w 0x4b45fa859f0296 0x8f6190800f0132 0x189c48c81af0399 0x18bc1908539047a)) (q (w 0x15ac20c8362839b 0x7dc498843f042e 0x19a10bc62f0132 0x85c0e640678612) (w 0x112a0e6c62f002a 0x53405042178f22 0x95c08640a182aa 0x1b9416980a10fbe))))) (q (q (q (q (w 0x110421784011436 0x18bc00a80870056 0x1432015c26b0a72 0x320446988b3082e) (w 0x2fbc67c8d0719e6 0x260c30b83b48143 0xac050423d92e6 0xc0c135823d0502)) (q (w 0x18bc00a800f0646 0x73411d81d503ee 0x234049806b00a2 0x25f44b9402b810e) (w 0xc145c789dd0cb2 0xac12182330126 0x116c007402b80a2 0xae01583090c5e))) (q (q (w 0xe7464080cb03a1 0x180c41840a186c6 0x17744ec8d7119e6 0x28618480a10646) (w 0x2841828c2b0645 0x234049856b0ace 0x5411a8237034e 0x1440e6802b035a)) (q (w 0x2b045fa817c8057 0x8fc50081af0ec6 0xc2433783090143 0x3408887d88197) (w 0x19bc11f4111998e 0x53408881ad834e 0xc24065833502a2 0xe8c0698d708197)))) (q (q (q (w 0x15342818cf30c06 0x20c4664800d1ace 0x90c05040d3835a 0x10fc0b640a189ae) (w 0x7dc498834108d2 0x28605080d28223 0x34e0d7846902d9 0x1cac159851310ad)) (q (w 0x9ac220803712f2 0x37c0a6815502a6 0x278c0978bdf05fe 0x540c680d303ea) (w 0x6b65fa8d3c81a7 0xd742b885730a61 0x2b0462a80ab8156 0x44429c8015035a))) (q (q (w 0xc0a0d6c24103ea 0x31341ff826b028a 0x55400a8ac10156 0x2ae0888539035a) (w 0x52c08a84c101b5 0x2aa0a2c4430e3e 0x44400a814501be 0x2ae069823f0486)) (q (w 0xff43fc81511b95 0x20c400682c9063a 0xbc0bc40d39446 0x7d412181451832) (w 0x3174544823f0ae2 0x28405580d3034e 0x73406581110a72 0xae02880150056)))))))) (q (q (q (q (q (q (w 0x233a028c07f0c5e 0x152444a8b1d054a 0x286459854d06ae 0x61c5e5805110e1) (w 0x2ae15384850c66 0x286c66382231166 0x61c0c181890882 0x6246b387948197)) (q (w 0x32c03f81870306 0xb2466a40cb854e 0x32c452862d1a12 0x62466384411202) (w 0x3352065c1870306 0x282c25084a904be 0x11742478901139a 0x342440a84410886))) (q (q (w 0x216c3178631198e 0x220c40f853f0196 0x6240c381831062 0x18bc0508d088197) (w 0x10240c381830312 0x158c2a6854b0bf6 0x233a050c0cb11a6 0x22cc58e80ab0516)) (q (w 0x117450d8703198e 0x60c1ab85490882 0x1edc2048189030e 0x15342a585fb088e) (w 0x32c4698563112a 0x1fa050c0a110b6 0x22cc05380ab8046 0x2f4136827510e2)))) (q (q (q (w 0x233c29b84890c1e 0x1cfc50d852b18fe 0x342466384410886 0x2294318862d10b6) (w 0x234c2b188950142 0x61c0c181890196 0x1fa050c8830a7e 0x216c438802300ca)) (q (w 0x2864318862d023a 0x110c22b871f114a 0x138c1a98729169a 0x233c05088b31372) (w 0x1edc12b833c80cb 0x234c21786e502ae 0xc2403288950ac6 0x2842a6854f0ca6))) (q (q (w 0x140c288807e80cb 0x158c25e88d310e2 0x16a458e83b103aa 0x15240c480650b42) (w 0xd4c39483570306 0x15342a786530612 0x28445989b909c6 0x194c184847080cb)) (q (w 0x6240c1854d0a9e 0x372c08540a1830e 0x26e427180a10c62 0x6240c18065117e) (w 0x2b5445940a1830e 0x22fc2a485a10762 0x624050883100ca 0x22ca053c1870306))))) (q (q (q (q (w 0x20c403288bf0226 0x60c0c481870142 0x104c5838894817b 0x233c29b8ad90762) (w 0x22fc1a988d3014e 0x2054684883100ca 0x62405084430a56 0x29e20481870306)) (q (w 0x2894249828f0595 0x273429084ad19aa 0x1104221848f1202 0x20c4441881f198e) (w 0x6240c381830142 0x10241d288d3083e 0x60c6848065117e 0x18b442d8189030e))) (q (q (w 0x359a065c0bd0c62 0x20c405383fd0c5e 0x372c20483a50142 0x1940c181870312) (w 0xe8a032c0bd0196 0x12941e940a18612 0xb8c24640a78592 0xf944de8640817b)) (q (w 0x34e3ca88768197 0x23143ea82d90f29 0x23d419e411180fa 0x1ed4639839a828b) (w 0x61e1f082408307 0x21543f484eb11ad 0x62642b88610f52 0x26520d3c06506b5)))) (q (q (q (w 0x19400441ad80ca 0x6be03285088013 0x133a0e6c065169d 0x1945fc41d180ca) (w 0x8ce0328cca83eb 0xfaa11ac0651909 0x19441e423780ca 0x36032800c8477)) (q (w 0x1cda11ec0650ed1 0x194090425f80ca 0x9a6032842c8243 0xa1a140c0650ab9) (w 0x1940ed428780ca 0xa2e032876e83b7 0xf5a09dc0650275 0x1944c842a580ca))) (q (q (w 0xd1c1a48a2680cb 0x2202165c4411436 0x3943e68155094a 0x18b443e85850552) (w 0xd1c1a1844b0e32 0x249c0de89be85c7 0xc2415241bd8622 0xb2419f80fb0486)) (q (w 0x6bc6af84608643 0xa9406a85730612 0x1b2a06ac5cb0bfa 0x6be10a83470692) (w 0x856271837510fd 0x140c23181590c01 0xa9c0d7886503ee 0x21920fbc2e30ee2)))))) (q (q (q (q (q (w 0x1e5c1f741af835e 0x140c2fb802910f6 0x10243b883450686 0xb8c15381f7035e) (w 0x157c491845c8053 0xd0c0148837032e 0xb2417188850692 0x6be5b485d88053)) (q (w 0x15642b982e10bf9 0x16c41a184410e7e 0xd2422e87510b2e 0xb8c4428029110e) (w 0x85432a4029868a 0x122422586150e46 0x2841a38349068a 0x92c16482cb1116))) (q (q (w 0x28641b80291112 0xd0c220873f1621 0x221401488890692 0x4541f3887e83ef) (w 0xd142c280df13ce 0x1c8c38c80a1068e 0x2860fb862d0896 0x220420b81570f59)) (q (w 0x28443d88e907de 0xa444483450686 0x213a014c44b0e0a 0x213a050c0290c62) (w 0x339a014c0290c5e 0x18d447541f79706 0x110438c873f0552 0x28443e844b0912)))) (q (q (q (w 0xd241a18029110a 0x186c0384029868e 0x52a038c6410c7e 0x12dc08540a18102) (w 0x42c6e088e2842b 0xdc395831714be 0xb2e26088608553 0xc7c27580290179)) (q (w 0x19b205ec25104aa 0x1d8c16a8245051a 0xb1c199837107fe 0x13ac05f42e18052) (w 0x1d8a171c10b08f6 0xdc36d8d0f0d32 0x226c6b187948647 0x4ac0af85c2865b))) (q (q (w 0x217405285750826 0x2674505822d0982 0x2b04196824b08ba 0x57c42b412b8f2a) (w 0x92c42e80a50826 0x57c56043399582 0x276c287833882bf 0xcb43ca812b00e6)) (q (w 0x1dc03a865e8257 0xc0443b40758052 0x1d411781d505d6 0x9ac05c828d1082) (w 0x1a6415882ad0982 0x2344415886103b2 0x11044bc832d0256 0xc8c184845d133a))))) (q (q (w 0x1de397803a80eb 0x29f2095c1570f55 0x534289428d83f6 0x1241b386e885d7) (w 0xecc38b837507ce 0xa422b84a90942 0x5ac6a488228093 0x1dc0ed433982ca)) (q (w 0x241198c2883b7 0xd0e1c787628467 0xb21a2c7490afd 0x237a016c8c5089a) (w 0x18bc04f43478a6e 0x693 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3579082731499056414794),(1,14499438098204019736582),(4,98967590600839),(6,810744151738220686),(7,12215246902),(8,657604719695413264),(10,14362787926),(11,70730425516595134570651674),(12,14362820694),(13,168798166894700920821188868643951332343842),(17,14429937839),(18,4381532852081048213366829793575056),(19,114363102060679),(20,67),(21,69823362131481580149243950),(22,72543814282076663019331601),(26,68725651202077),(27,413),(28,1139534413333717165),(29,1139543212648267957),(30,963884132261617799),(32,104581381609634144050708506),(33,1135030261601239129),(36,471006293115869146025130747952271028535302),(37,123709487775768),(40,1040449174217523246),(41,8633923006042299809964),(43,76170591740937046170501174),(46,562999986703786013),(49,563012082338594875),(50,1139534415615631567),(51,12685066392),(56,7626463340372683356005723508408354),(58,1080990368232030255),(59,9335137998015013961909),(62,126456119214177),(63,1425454),(66,1932092624492707862),(72,12215058480),(78,1013423728095584391),(79,1080990366688133217),(80,84672462856327),(81,1080966727188471920),(82,62129319837744),(83,62128917241911),(84,1008885487811100719),(85,14429937710),(88,7342856270845887814182774099501152),(94,168798831366707088053488701717602577555490),(95,1080977166776877137),(96,1035945575932190859),(97,111834272426486779701772304),(98,111229809129352856005836879),(99,1657386792192172049),(100,940939013525403961419945697309),(101,3837319131933054533654),(102,1035947225669755014),(103,68725651234845),(105,1080966169043075119),(106,9335137998011658117175),(107,139102985584696),(108,1548336),(109,104580717400733504317603866),(115,9298212941231439978587),(116,1058472368484507787),(118,626468388938715869480406302854),(119,124829265653040831970082903),(123,8634008573885799587975),(124,32989308600346),(125,21475328055),(128,13355924651156800397354),(133,6510313560),(134,175934075502640),(135,1085463728806281351),(136,72544035688058588922691631),(137,68725987041360),(139,767611684168065468537604784168),(140,1135020366264647741),(143,122407096840672632358789126),(144,98967926169768),(146,94018781536390),(148,824256598410469415),(149,123707540848656),(153,62477407509957774138363059908383408182),(154,56826413428427738337034390),(155,7870342540318794055723833295683618),(156,8486322008206566809616),(157,3793263735438554786575352534868118),(158,4026982425),(162,1441283833832013884),(172,1450040),(175,123707273125945),(177,80273610948643),(180,59380809392170),(182,91819019944070),(183,94018043199622),(184,98416089710726),(185,124804368777350),(187,14905419600110310195234),(188,92918531571846),(189,95117554827398),(190,99515601338502),(193,12987642858152588345360),(195,8634008580482332409998),(196,106394327572149130518200374),(197,85770296500252),(199,1548344),(206,10846928735012546469894),(207,53882311598165),(208,13208332681419567013961),(209,277331515939638287204440408098),(211,14228750536),(214,139103322218696),(215,1085497268005109959),(216,123151342837847),(217,467997858884264306003884032134),(218,1035927981128999046),(219,8634112156669644849190),(221,117269494288334069109948482),(222,792376530431646579293084377134),(223,247617327702812490298950893574),(224,13872654188542725644316),(225,8892172917275381571719),(226,833262149740863630),(227,1053968764427231282),(229,1058448728984338571),(230,1085491220020134100),(231,12987543778965483995216),(232,132505379938511),(233,1612350796187099174),(235,113809789468807),(236,8855473083357954695207),(237,1139543212648317134),(239,50583642456090),(242,11142189231282564972561),(243,247610677356250354299502420008),(244,777516413555760094553181634604),(246,132503030833198),(247,8633913981795782033463),(248,10268393488),(250,1058459174412042378),(251,71031328720404924974973062),(254,9335137998015282348220),(255,131956495745048),(256,1053937981860438154),(257,1053944578930204810),(258,1085496714558021798),(260,9298240006267967348906),(262,3166841946426044148030950735741819418986127386),(265,118211392782471),(266,6510313497),(267,47834259308566),(268,1139543212312363181),(269,59485062437019639940397353020015870024),(271,131953543487632),(276,1360149213027319846),(280,827020117203354891342584971278),(281,76471457997162163891142791),(282,8892393593657189851303),(283,76473450484245341574242449),(284,62128917184559),(285,9335137995264959815880),(286,9335137998013873062076),(294,747788327911460538984306098190),(300,2271877479334687806636249575604240),(301,842269349196734606),(302,1139514066327756825),(303,9335137998014946975950),(308,116562259992721),(312,100066027577372),(313,8855256894083166822423),(317,4280081524847911821337),(318,104576031409772597604737053),(319,936862531476611143),(320,70729023460508926341406892),(322,100067639189650),(323,72844680538322124993282214),(325,8892393593657189851278),(326,9335137998015013806219),(328,886435798775119776134115835951),(329,1540314641283465238),(330,126034796609696959604080660),(331,24832032869),(332,927827294809759832),(334,7018293141066930305647749385347098),(336,139102986379445),(337,126454374121496),(338,1139543212648005808),(340,9298239956231530438744),(341,9298167919531904401495),(346,32439284351002),(348,85772107980828),(349,1058459174680584367),(357,131953610063920),(359,175925820301337),(361,13651725600821841641488),(362,3154452505),(365,8633913992795529773222),(366,1053921485226065969),(367,1058470171138973835),(368,2028481148238765635688335702958102),(369,1080977166776860701),(370,175925618925585),(373,106394770212926162530476119),(374,916185040805901156987932467227),(378,9335137998013805740176),(379,139100771729565),(380,1932094823784398922),(393,1008908581582078010),(395,193520556769360),(397,15089999657227509891106),(399,2515266397298923014271456770277404),(400,1441290985154633783),(401,131953609637935),(403,846818694612989590738297348151),(405,114363102445713),(406,1080977172481032239),(407,193520556802136),(408,7896026203352466571403),(409,3691380761),(412,1612415116274950179),(416,129205234262155),(417,1080966175620202552),(418,15053047625036465766440),(419,1080992560946405475),(420,131953677353057),(421,1558296054712582170),(422,15503671382),(426,3948067152568544321583),(428,481917599413035034),(431,111834272426525270594928690),(432,1085491219147604110),(433,9298240006267967332527),(438,12027664488512367419398),(439,846849518089044367295929499720),(440,123314123386406114666496025),(441,15503638614),(443,76473450479735695975235728),(444,8855446074959027961910),(445,7933036814229268979851),(448,4665484109443757495728421985124487),(449,1053968771675086944),(450,50033685356566),(455,1080966175620202557),(459,1139540462124204220),(460,100953940049993599566864398),(461,193520556802128),(467,2535548817783202245163791342084122),(468,2515288693821595278891962281033762),(469,111229661915688235847770129),(471,12618036867212570648598),(474,63777782030386),(475,927843788289327160),(476,175930249535513),(478,175930249510941),(485,3959881757),(486,1630361895557537869),(487,8892389116445774422183),(488,311),(489,62128917250104),(492,563003285641232413),(493,9335106467319728660618),(494,113813212414094),(496,8634008580482332450958),(497,1540278906820018198),(498,1540279456911474710),(502,1855545175393828912),(504,1504246261309063182),(505,12322933991431280402446),(506,1932087675817869326),(507,72846451619424479909306545),(508,8389001245),(509,94012204048410),(510,8389328952),(511,30790016974870),(512,47832447205401),(519,579425459516324627913773269126),(526,4612208486017445355549),(528,76167713706561583562055768),(531,15089999657227107237922),(532,7785349176),(535,432),(537,1139544862318485724),(539,100617059360865),(541,8670902070828774801575),(542,32439284244506),(543,127005338452103),(544,420),(545,416),(546,58830784905258),(548,63777580441625),(549,428),(550,8855446079355061403737),(552,3154321425),(553,139104395567159),(554,1008892084880891931),(556,1558357081903030359),(557,491575),(558,424),(559,1080987069696835665),(566,139102985576473),(567,1139543212312625357),(569,114860719424487787185266717),(570,8389091376),(573,6510280784),(575,68723436568618),(576,21475172369),(577,58830784872486),(580,7785431122),(581,131951059468335),(582,6510313552),(584,827014676003959742973000204302),(586,8389361724),(587,932345739924947091),(591,136129065463174158265326177157794008154129),(593,747786511497275891038583717902),(608,450608),(609,114363102224523),(610,563012083009732650),(611,702640715096104976),(613,481918149437308975),(614,508963937799495697),(616,1540281106246066198),(618,68727060521007),(619,491568),(620,53332421509149),(621,26391433527334),(622,463901001410535438),(624,1080977170467922012),(634,123314123386407213708361757),(636,3959816221),(640,927825092095434830),(642,13429788193594314203180),(645,175925551816721),(647,7583752239),(648,7583793199),(649,106394770212927811797917783),(650,193520556695625),(651,32989308706842),(652,62129319903288),(654,5111736740548265718408485721563270),(657,1135030261869445180),(658,12618608822715979259926),(660,12987642848257521090657),(661,3416427),(662,1058459724167897239),(664,6980042808),(670,1139526716819398811),(695,1139531664219070610),(704,1139513522277163178),(705,193520556802135),(707,3758481425),(710,128108541313192),(713,62128917250127),(717,193520556761168),(719,846779544618819726),(723,1085491219147350155),(725,347),(734,76171219020333936612565192),(738,277331515939561726010775109666),(739,500916249433730844048614312445708524388418),(744,76473192009125538680750227),(745,96768432914478),(747,1053968769124950074),(748,1085497268005109960),(761,1008885487811043375),(769,68727060914236),(771,70730646913613844569997446),(773,13577366650333239713809),(774,113811266027566),(776,1441265691621466168),(787,932341339932147846),(789,83572547854352),(803,53332488675408),(805,129205167079563),(808,1053968768856514614),(812,102814740168732),(813,122407429003680743806222365),(814,96768768565387),(815,14351864145614343323654),(816,8486466158039661658246),(817,14315123789751604543522),(818,837748151007264784),(819,321),(820,14942159955973048975366),(821,846779546229489707),(822,15089887040847405711394),(824,1008908577018609722),(825,9298001285247925452954),(826,481917599077490714),(827,3547451),(828,1085481323139809415),(830,3318031),(831,12987642818567015686224),(832,1441220607818981405),(833,1139531664017686696),(834,9335137998015013798062),(837,102264782405689),(841,3514653),(842,102266795671609),(843,14499591230488700059682),(844,131953610063929),(846,14499591248083033849922),(847,175930249535543),(852,50583642497050),(853,138550948626493),(855,6510272592),(856,1558295504688332826),(857,8634112168222034092202),(858,1085491220020134095),(859,1396146123604959254),(860,3547439),(861,121509860958346),(863,3187015),(865,102265117949968),(867,8855274878243026100282),(868,3547447),(870,1859767),(872,96768433111086),(873,3416379),(874,83568923975735),(876,80273610948709),(880,91277847448039477437923375),(882,3547457),(885,1139543212648169648),(886,14942313105852063088706),(887,1035908187906162790),(888,1080944184179867760),(889,15052993570294320398402),(890,131953073455164),(892,139104395993293),(894,1053922586415644778),(896,1010265462141132823407404638274),(897,3481935),(898,3514703),(901,1540281106246066246),(902,1058448727910498350),(903,8634008574435555172495),(904,123616354638624696366809105),(905,1441280535833690160),(908,3514711),(912,13208377722364716834895),(913,3514715),(915,1008923976758067258),(922,13651072556336153288754),(926,458800),(927,3449191),(928,842273747041992855),(929,927827290380279867),(930,1558296054712688666),(933,108207494967681376829784143),(934,32438747373585),(935,114363102052491),(936,3481963),(937,481918149437284378),(941,7261672134656253607542357926535247),(942,9335137998015349252265),(944,11806925115755695177784),(945,491576),(947,14026547292),(949,1657386792527716369),(950,1013424829015400495),(952,1884387),(954,113811735658631),(955,1062978719844016334),(957,111230030877608350300454959),(958,62129386946608),(959,113259898847289),(960,1085464273729814584),(969,3383667),(970,7583760431),(972,1085497266461343889),(973,1080966725309087856),(974,175925820325917),(978,7583793169),(994,684627416971264024),(1025,1008908581313675322),(1026,1585335794821455960),(1030,134706013634740),(1032,927821796849270862),(1036,1630433364417462346),(1040,109414501771908560867213354),(1046,8633918497494601515146),(1049,139104395952333),(1055,21475860533),(1057,1085494517749383337),(1076,1008923976758140986),(1142,196819561537571),(1146,131953073455153),(1147,1035951067181686880),(1148,12483747926),(1150,1080987066072694873),(1152,3449209),(1155,1008892086827352125),(1158,13577312604388730871887),(1166,3383611),(1168,131951059410991),(1169,3481959),(1171,175930249535544),(1175,175925551767569),(1176,1058448728514674830),(1179,175929444204591),(1181,1080949679992873053),(1184,1080949679992578107),(1186,562982392235900954),(1187,113811266068646),(1191,11142315338119512449038),(1193,2170465435547780508135207559380998),(1196,1013423728900579470),(1198,170427993702438),(1205,1139543212648366288),(1206,1139543212648317130),(1208,963850593868234838),(1210,3514721),(1211,2892097),(1212,3449143),(1213,846779546498138282),(1215,3383643),(1217,80273610948698),(1218,76170628643448889009602715),(1220,1134987379708313724),(1221,1008886590141939808),(1222,837749804301860922),(1229,14905419600110645796898),(1230,3481903),(1234,968387732895359118),(1238,113810661916807),(1240,3383607),(1243,837768498281513018),(1245,3449175),(1247,175930249535536),(1251,1396148323769171990),(1252,1008923976489705526),(1254,3416445),(1255,123157516910649),(1260,102816485294234),(1261,100065222270992),(1262,102814740168794),(1265,102816082477195),(1267,113811198787734),(1271,15100985401),(1275,1035930179346415677),(1278,1612350795918393382),(1283,134702658117778),(1285,3481969),(1287,138553498763357),(1289,1080987070167130256),(1291,1040445877024571527),(1292,12765628834750780792858),(1293,3449203),(1298,208915598639164),(1300,102265051635847),(1305,563013731270230072),(1308,1035927975893524519),(1322,139104060407989),(1327,68725987041368),(1331,828762947891413043),(1333,8486150848334338334799),(1336,8633913992245169733770),(1337,1396148323836420118),(1341,270248416993689626),(1342,1139543212648317098),(1345,103915594293390),(1346,1711436585663037499),(1351,129207784136843),(1352,94907133839717774592892954),(1354,1585329197751697487),(1363,1540281106178449430),(1364,129204361674891),(1366,113813011087535),(1375,56826413423925238221193367),(1376,12215058489),(1385,13355924648406880313355),(1395,206715166064665),(1397,139104395690157),(1407,114363102478471),(1416,1612350795918622790),(1417,1085463729074946190),(1419,21475328025),(1420,8486322025257252274310),(1426,76171182131349388753494155),(1434,1053937981860438159),(1436,842269349062525062),(1437,1085497266527731768),(1438,247615513981987629636415406086),(1439,1085463728604979342),(1442,1585329197751664719),(1444,517249969260297448407461202620828797698114),(1448,114363102445743),(1451,842273196279382070),(1457,1612345298024587305),(1460,132506990485703),(1465,1630361895557636173),(1467,76473192009122789901680778),(1468,132506990739537),(1471,842273197286178962),(1474,463920795304517711),(1479,103366643761299),(1485,247614002861602096447494873094),(1490,270248416456818714),(1491,1135011021960085660),(1493,98416425255046),(1499,1396148323836420134),(1501,8265082711149895884847),(1506,2089335797133173826439968242941962),(1510,72543814313632103021019278),(1514,648571678695759951),(1517,1441220604195102737),(1518,100615448510550),(1519,963870386017198219),(1524,9298244509316563935374),(1528,139104060145844),(1529,127007553347719),(1530,102814606057614),(1531,846779546565034131),(1536,6862977020473640075402),(1537,1139543212312354989),(1538,1139539913509036205),(1540,1008891537675518010),(1542,1008892088639234076),(1545,1008908581582118970),(1548,103366643605651),(1552,138548934877277),(1554,138548129734672),(1557,8670987641421523443850),(1560,138553297805468),(1563,1139544862318485692),(1564,1085496717980590253),(1565,1139543211641364653),(1566,1657386792527913008),(1569,1441251945980854319),(1571,1013423729169260689),(1572,963872585039945786),(1573,83568655515672),(1575,5608467799828595417175),(1576,891813343278465159),(1577,123155503587415),(1578,123159664853081),(1580,824239005419749462),(1585,842274297670394003),(1592,1612347497450889254),(1593,1134986277444886544),(1594,9298086833846011830353),(1595,7600761199081552486428),(1598,100616522383502),(1605,4219253764885110406635521900691482),(1607,100616790794378),(1612,132505044328583),(1616,56221839838157080735432850),(1620,828762948696924295),(1621,8671005660219421343883),(1622,100615649910926),(1623,12618581870388051640342),(1642,1693417239149862968),(1647,846779546699481258),(1651,6936818045460759527558),(1654,100615448510488),(1656,810742502202212376),(1659,25233760344),(1661,8486430115490425069607),(1663,1008919573410086987),(1664,8633913996085943459883),(1665,8264843986837359870045),(1668,1035926881885814886),(1672,1819518574713471015),(1675,132502896590993),(1677,122408351372412926619615298),(1685,102266863099993),(1686,1058442681200550027),(1689,932345739992227975),(1692,14020088509750865256508),(1695,1657386792259280913),(1699,1693410641006223415),(1700,13208332681419566997542),(1703,9335137998015349260457),(1706,10884029392041627942946),(1719,109411734719758510718410799),(1722,594245071879327059109264850984),(1726,113647882516860699668856888),(1729,9298212957725321977899),(1732,837753100084912186),(1738,1058470170803527819),(1743,8855328947281171587153),(1744,113809789468811),(1747,837755300987248698),(1748,594280737700078172957720641583),(1752,842273747645841542),(1753,1035945572240769113),(1758,1135030265761988697),(1763,15975362285431414972430),(1766,1080987070233444441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521674 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127a1a9c9210665 0xcbc1cd82c30632 0x1cac1728145125e 0x1fc468882b0db6) (w 0x24ec01b80290f7a 0x5340aa87ff118a 0x516455886102a6 0x231422f893b0919)) (q (w 0x279c0a9814d02aa 0x516075814506af 0x21da1abc0eb06ad 0x1bc5fa865f026e) (w 0x26744bc806b00da 0x76422e844109ba 0x20ac05a862d11b6 0xa4430807f11a2))) (q (q (w 0xd5c0a987bd11ea 0x3734085406f828a 0x53431888c51276 0x2312037c06f02aa) (w 0x1c0aa81378692 0x4541c78516828b 0x48c003879b10ee 0x1be0a2886100de)) (q (w 0x21dc1c782c714f5 0xb9616382e4828b 0x18b40ec82c7176d 0x1b2403787df00fe) (w 0x2c621a4c861085e 0x264316811507f6 0x1c430834913ce 0x7644e343498c62)))) (q (q (q (w 0x5121abc0e5054e 0x4540918b1903aa 0xd5c03f89e70132 0x1bc3ef8007054e) (w 0x10bc36488ab05d2 0x116433041458692 0x22ac00384970132 0xd5e45c844b0e46)) (q (w 0x1ffc1adc2d90f39 0x4421b3c0370db6 0xd5c03f836702a2 0x1f7c003814510c2) (w 0x446317834900de 0x1ffc0a2c2c70f39 0x44443080370db6 0xd4a1a4c06f0fbe))) (q (q (w 0x48c4f3807f029e 0x1f7c08888610692 0x90c4a3411180de 0x1ef4172833f00fe) (w 0xac43ff818d029e 0x1bc3ef82c7028a 0x1b2401b86db01be 0x44407e8861085e)) (q (w 0xb3c38883708223 0x1ef44628333125e 0xdc36d814f02a2 0x1bc3ef88d11056) (w 0xa4088889b1172 0x54401687bc828b 0x44444d806f029e 0xb60a288610c62))))) (q (q (q (q (w 0xb403783670fbd 0xc5418c8d74805b 0x4f425784b50816 0x24ec085848d05aa) (w 0x226c04d814f0ffe 0x1bc3ef800b000e 0x1fc07f812d0296 0x44601688770046)) (q (w 0x1f7c088808906a5 0x4b40a588c500de 0x21dc011807f01fe 0x19ac1174111805a) (w 0x10bc3b186b90612 0x4443188860828b 0x238c17b893a8223 0x22e41418a5f0216))) (q (q (w 0x1134462802d10ee 0xe12141c06f0222 0x22ac226828304e6 0x44603788b90222) (w 0xc0c18482d90ec5 0x21dc096806f0fbe 0x8c4554283805a 0xd4c1ff807f04e6)) (q (w 0x36c44308157058e 0x2c003828304d6 0xb443b806f0fbe 0xa44a9402d8222) (w 0x446014866880df 0x1bb2139c0290b8d 0xa437942838052 0xbde014869c85ab)))) (q (q (q (w 0xa18ac0290cbd 0xa45e240038052 0xcce0148d1a8633 0x2d221a4c02909e9) (w 0xa408f43538052 0xd5e014865a823f 0x1c02106c0290419 0xa41b843678052)) (q (w 0xdc601483a686d3 0x6ea00dc0290035 0x1b2415840298052 0x218403f81d9085e) (w 0x7661e782048377 0xaa102c3271141 0x5fc0da40238046 0xcec12b89da8057))) (q (q (w 0x5fe21786e509ae 0x21d20dac4fb1465 0xc9e470885f0d3e 0x2120f2c24903c9) (w 0x11241ff844b0c12 0xaba042c2cd01ca 0xabe164863f0c12 0x299a041c083167d)) (q (w 0xb3619d82f10582 0x8fc65081c90019 0x8fc0ab821e8393 0x24c40028c010392) (w 0xcee00381ab0126 0xdd621a85f70eed 0xce1d6839f0065 0xd4401989850295)))))) (q (q (q (q (q (w 0x18bc3b88375069e 0x6ac049833b047e 0xcc02283808067 0x1460081c90302) (w 0xcec318862f0106 0x6ac0498931000e 0x19e42d185d88067 0x554019434f86c2)) (q (w 0x8fc3b88375069e 0x6ac120833b0c5e 0xdd41a780770126 0x30040e4823f0482) (w 0xcec3178771000a 0x6ac0498931000e 0x1de16c87e08067 0x2b4a019c1030065))) (q (q (w 0x9bc14a433b877e 0xc2c168862301a2 0x1a9400182f70d2e 0x5343ef4003833a) (w 0xc2c331831501c2 0x20ac4688877071e 0xbbc02782f081a3 0x38618a8662809f)) (q (w 0x29c200dc01b02d1 0x135a015c2030056 0x112a0cec31d06e2 0x183a137c36507ea) (w 0x2a444ae42958aaa 0xd3e1848ba485ef 0x9ee6c4827b0f95 0x138c274803b10f1)))) (q (q (q (w 0x35e27180d686e3 0x9621bac2651085 0x2574185830d0372 0x2eda12cc0fb0982) (w 0x62c3ff438187a2 0x65c1c0418b9002 0x21b46e3842e8703 0x29c403f439d9186)) (q (w 0x90c2ff8920873f 0xe9668b807e8747 0x2a12045c08b00fd 0x98c03f43a78c2e) (w 0x22ec1ec88ae875b 0x7ac03f43b38fe6 0x70e0e1807e83d7 0x2cea06bc0d70215))) (q (q (w 0xabc1f243cf8812 0xabe48089791376 0xe2c1b786bf0051 0x42c23d87190e16) (w 0x53c50740298896 0x2c4c03f436f98e6 0x21a452f88788717 0x2e145ea43d190d6)) (q (w 0xf660a9845e87af 0x6f21f2c41f08f5 0x110c36980370db6 0xf9e22b841c837b) (w 0x45a02ec45700b9 0x9ac15643eb9aaa 0xfd6188875287df 0x8dc406818104cd))))) (q (q (q (q (w 0x172c57582a5186e 0x96613a8258846f 0x99e34a83fd10f1 0x20121fdcc8b0809) (w 0x1c21ffc86d10d2 0x6c46a3859b0726 0x10661648817115e 0xfb612b842507d9)) (q (w 0x21b21a6c4a50699 0x1fa21e9c69507a6 0xe6a1e5c1510796 0x1252205c40b09ee) (w 0x21e43f586ab09f6 0xc2c12a83ea883b 0x57c3b1441f861a 0x1fa4430830f02fe))) (q (q (w 0x160c436415f82a2 0x20bc46a825882ff 0x1514486425990c6 0x107c07d442d8a86) (w 0xb542568366883f 0x18ea1b3c40b0a2a 0x20aa099c1330726 0x1fa1c9c1650452)) (q (w 0x5c457428b8516 0x22bc67f86b0802f 0xc82223c8c30817 0x1dc40ed44498cce) (w 0x115c1b88000889b 0x43c00c8869001a 0x30e403e8631012e 0x25b443583b10d0a)))) (q (q (q (w 0x62000c86d0ee2 0x101c204837d0d5e 0x19e411d83c90806 0x186c05e400d800a) (w 0x130407d8d7d095a 0x25e426869507a6 0x2f64d8891d05ed 0x1d7c25684b304e5)) (q (w 0x1454256827285ef 0x10b42098593152a 0x21dc04b886a84e7 0x1de436d886f1016) (w 0x9e418c4097806e 0x61e0c3807e84f3 0x1304164850f083d 0x2324411885d04ea))) (q (q (w 0x25e401b86db11b6 0x2dcc5cd43d38882 0x1abc24684650966 0xfa4204826908f6) (w 0x6346a4801884d3 0xd4a201c2bf0c62 0x44c52f84ad0966 0xd4e01b878709d2)) (q (w 0x7760ee820f0b31 0x15e40b481e70b2d 0x63411a8c710b62 0x88c43a886f05b6) (w 0xea20f3c2810512 0xcdc61e85f10422 0x83e2ba82d105ae 0x1f7c3eb87c30fb6))))))) (q (q (q (q (q (q (w 0x16d42f5428185b2 0xa0c3ac4289879a 0xe4428284ad0753 0xe46246810b079a) (w 0xf36288820f0f29 0x166c33c84090bb1 0xe842ec441f80fa 0x36006807c8743)) (q (w 0xe862e583a112d5 0x1fa07bc0f700fd 0x16f41b0442d9a66 0x1e62227c43517d2) (w 0xbdc246426384c6 0x9ba17bc0370b26 0x95419f426f8776 0x1166363886684ab))) (q (q (w 0x238212ac2c504a9 0x23720dec8cd037a 0x131441742c588fe 0x5ae0b3816b104e) (w 0xf92230c3b10889 0x185c1a943e58966 0x1dec25282a886a7 0x21e2154c0370ebe)) (q (w 0x1c9a1ffc86b07fe 0x118e3d58877084a 0xf6627083d90919 0x139c27283e50435) (w 0x223c44d85370aea 0x110439f88971126 0x238c06487fe8437 0x123454a8459017e)))) (q (q (q (w 0x112c4ba87231842 0xdc3c3842f0cee 0x1f0423987d2817f 0x2edc14a863c8193) (w 0x21214ac2750c2e 0x7e403f40858956 0x6ae0d5807e83f3 0x1fa0d2c1a500fd)) (q (w 0x88c04d40938126 0x8fe11f807e8137 0x802130c26100fd 0x90403f42018446) (w 0x236046807e8483 0x1fa043c08700fd 0x2ab403f40998132 0x1196541807e87cb))) (q (q (w 0x1fa233caa900fd 0x88c5bb437b86f6 0x11c6601807e88d3 0x1fa239cc0100fd) (w 0x314403f44779856 0x7160e2807e88f3 0x1fa23fcc4700fd 0x8d403f448793ce)) (q (w 0x123e654807e846b 0x1fa249cb5100fd 0x96c03f44978c0e 0x126e1118b3484b7) (w 0x1fa24fc2230d09 0x88c07644a1964a 0x6ce11181b281db 0x1fa254cd2d00fd))))) (q (q (q (q (w 0x318c03f44af93c6 0x12d6111882c8963 0x1fa15dc2bb00fd 0x88c2e844b98cba) (w 0x14e11180528977 0x1fa007c00f00fd 0x301403f40a38146 0xb7e16f807e897b)) (q (w 0x1fa087c10f00fd 0x14b403f4287850e 0x131611186f4897f 0x1fa1bbc22306ed) (w 0x88c17a41d983b2 0x1326359807e85eb 0x1fa1b1c36300fd 0x10ec03f43e187c2))) (q (q (w 0x10de21b807e8877 0x1fa267cb3900fd 0x10fc03f40e981d2 0x134e313807e887f) (w 0x1fa011c02300fd 0x88c0dd42db85b6 0x7260e4807e8377 0x1fa015c02b00fd)) (q (w 0xcc03f40838106 0x13763ae807e8067 0x1fa111c223046d 0x98c03f41e783ce) (w 0x1fe05e807e846f 0x1f8205ec08f1955 0x25c43640c98192 0x65c04c823e812f)))) (q (q (q (w 0x1b24121895d031a 0xa9c21784c107a6 0x23f418b426384ea 0xc40a6814f1b3e) (w 0x1cac19f8243047e 0x98c04b43178db6 0x8fa04bc643054e 0x2edc39e818d0486)) (q (w 0xb2419fc42f0d92 0xbdc43344df8132 0x21b4439887708b2 0xbdc3d7445990de) (w 0x335412b85470f6a 0x21c0b7845f005a 0x90c19f86d10126 0x1d426083d301d2))) (q (q (w 0xb243218591054e 0x25740c680370ef2 0x116413a842f0d92 0x25e04b86430b22) (w 0x36240908371065d 0x25d406a814d04c2 0x35643583210dc6 0x3d4074c115090d)) (q (w 0x35460981610696 0x172c11b886d10d6 0x29f419086db12fe 0x127c319896d0762) (w 0x35615380970ee2 0x29cc03f80df01d1 0x1b6c4d880d504ea 0x127c04c82c90642)))))) (q (q (q (q (q (w 0x25c0ed80970ee2 0x54c3d5407f8ee2 0xdc28c83ed1b12 0x1a5443b887310da) (w 0xc5c1a14097854e 0x35604988c5006e 0x166a074c3a10925 0x191a090c4a5079e)) (q (w 0x10cc4b584e30812 0x10a429886150ae6 0x98c04b4237894a 0x227413988dc84c7) (w 0x1cac3af88e3118e 0x25c3b180370622 0x1fc2c882630592 0x16342d185fc84c7))) (q (q (w 0x326401881a507ca 0xac406f8487024a 0x1aac306823f031a 0x10bc3b182430d92) (w 0xb24131807f0982 0x34e445a41258132 0x27344808617052a 0x1b7436f89b10f26)) (q (w 0x69634f83110db6 0xb2443c838111b9 0x1d8c0a786aa85ef 0xbdc0d285870f56) (w 0x496164807f024a 0xd9c21382530d85 0xdc3b1872b0d56 0x21bc43c88670982)))) (q (q (q (w 0x10a0d2c2c91016 0x96420a847b029a 0x1b2401b86db054e 0x1d8c3558259885e) (w 0xb2413185e1113a 0x98e03f8125034a 0x694131831108b5 0x1efa131c07f024a)) (q (w 0x1aac18882f7829e 0x69413185870ec6 0x49609282c900fe 0x26c43c989010529) (w 0x231c34f86db0dbe 0xb24092886d1182 0x95c095407f80fe 0x1b6c1908877024b))) (q (q (w 0x3a20d2c0370982 0x69403f4263886a 0x95c0ab87a0834b 0x13043ce81510ffe) (w 0x1b6c0d2807f0592 0x98c22641a5806e 0xd0a0d2c07f034a 0xa560a882c90a1e)) (q (w 0x1fc14a8771093d 0x54435541a5834a 0xb2418bc763052b 0x1f2a03fc1a500fe) (w 0x63415880e502a6 0x90c12b823f0f56 0x69621786c90e7a 0x183a19fc14d0fa9))))) (q (q (q (q (w 0x1f2a1b3c5470a82 0xe06163837182aa 0x69412b80870f55 0x54c3ef41a58e7a) (w 0x135c0ad86aa879f 0x5dc08f8a3882b7 0x28a40eb43e5832a 0xbe42254427804e)) (q (w 0x19b217cc86b08ae 0xb3c5db830d0326 0x1b6c1b482c7027a 0xd9c21786c9006e) (w 0x64e13a84411436 0x5443f086ab0279 0x129401442cf82aa 0xda612b873c8053))) (q (q (w 0x52214c62d00fd 0xa9c34a8429034a 0x5941f5442990ee 0x2edc186830b0372) (w 0x10bc36487630e7a 0x9d42208a1b06ce 0x45421e41b98592 0x37c07284870f82)) (q (w 0x15440dc842887d7 0x10ec233442980fe 0x48202fc05f03f2 0x7a2090c01512ee) (w 0x1a9c356811702ea 0x18b409041178222 0x48615385cb0642 0x53413d84e910d5)))) (q (q (q (w 0x6d43f5417590da 0x21e430b81750d56 0xa9c43686950242 0x5d6214812180fe) (w 0x59400e80b7022d 0x24745db8a73009e 0x3ec28b86db1362 0x15440dc8174809f)) (q (w 0x45e0a880b780fe 0x1944358c4901dd 0xec0aa825f09c6 0x18b44db86db002a) (w 0xa9c22984dd0642 0x19605b842900fe 0x19443c8da70069 0xea01ac1170fd6))) (q (q (w 0x3941f58cf104be 0xc8436d89b114e6 0x18b400a815513de 0x544153845309ba) (w 0x1aac164804e8077 0x1fc2a885910076 0x2dc01a815104ea 0x143c43b40358852)) (q (w 0x13e49082ca8077 0xa9c027814f0685 0x13e01a850f0592 0x1a7c28582f70d55) (w 0xd4190806581f6 0x13c09080370db6 0xc5c224804e806b 0x1fe01a82a70d2a)))))))) (q (q (q (q (q (q (q (w 0x1b6c190869f059d 0x13c01a807f006e 0x13e21c832a806b 0x1fe21a815705e9) (w 0xdc205bc24b0bd9 0x49439e40e5827a 0x126420740ef8702 0xad408a8487005e)) (q (w 0x26426481d507c2 0x236208bc035054e 0x230c46f889904e6 0x48601b875f0e56) (w 0x2ec128830b01c1 0x1cf43b181650336 0x10bc3648bb714e6 0x110450d827506ce))) (q (q (w 0x2ee01b86db04aa 0x86c5a2833b0c6e 0x183c30980370e56 0x14ac13a84411436) (w 0xa9c1e985370886 0x7746ba40a7814e 0x226c5b1861b0a2a 0xf645b980a70982)) (q (w 0x14ac39f80370e56 0x183c309846b0886 0x286c15383d30a6e 0x2ea053c2750882) (w 0x273c46288910676 0xf4c29b8613014e 0x110450d82a70242 0x29e13a84430a56)))) (q (q (q (w 0x29a070c14f08bd 0x25c01a8643022e 0x50c10f80dc814f 0x15411f8a13179a) (w 0x63407f837b00c2 0xbc159840f0056 0x121c0a6814f01be 0xbbc08a83090d56)) (q (w 0x13240ea83e1056a 0x19dc36482a70132 0x25c13a8035085e 0x5343f0402b814e) (w 0x227445d80bf0326 0x15601a81bd11ba 0x154305836f00c5 0x6f401b875f02d6))) (q (q (w 0x25c01a80a70056 0x2fc070811280ab 0x154471889b1172 0xd4053802b037a) (w 0xac0de80b1012e 0x110c2958097014e 0xd1c46d402b806a 0xac077887680ab)) (q (w 0xb72053c117012f 0xb2438981ef02ba 0xd401b86db054e 0xe3419d836c8163) (w 0x2c4428c80bb0336 0x198c35f82c903a6 0xd9c221852b0e7e 0x184c01b86db04aa))))) (q (q (q (q (w 0x9d42208a1b0a6e 0x203a05dc30d0616 0x2fe0b388170202 0x121439a874b06bd) (w 0xf4c05f845b0176 0x110450d873f054e 0x9d401a84430a56 0xac04b80a70162)) (q (w 0x29cc0cd80d08057 0xb2407d895d0676 0x226c02a81dd16c6 0xac46d88df0982) (w 0x10bc36480370db6 0x110c29584410e7e 0x29c04b8275006a 0xa442ba88768057))) (q (q (w 0x110439f82a710e6 0x237a04bc02b006a 0x29e01a802b0a1e 0x65c3708337176d) (w 0x8a2058c2750996 0x2c446d825507ca 0x132c1c9830b061a 0xd9c05381e106b2)) (q (w 0x1b6c153809704ea 0x10bc36486b9006e 0xae01584411436 0x9d40f080b10589) (w 0x1a540d28372812f 0x29e43b802b054e 0x1ed2058c5510371 0x29a05dc7d502a6)))) (q (q (q (w 0xe4a015c02b0162 0xec01540a782ce 0x4340a682708077 0xdc36d824b126e) (w 0x2fe1538323061e 0x1ffc260814f1241 0xa9c191830f017e 0xfc2015c03b0056)) (q (w 0x1dac03984170b2a 0x106c246403b83ca 0x1204336834905aa 0x53413687ab0fd6) (w 0x12b4259895d02a6 0xb6c3c0818d1b12 0x1b6c36482430416 0xdc21784c10ec6))) (q (q (w 0x202c01a802b08a6 0x21b4153869510de 0x10441ab8a18817f 0xefc43583f10236) (w 0x174c306806b10ce 0x38c18a80470406 0x198c0bb81550f96 0x55c3d58253063e)) (q (w 0xab4158827704da 0x90c10582db031a 0x1d8c36487050e46 0x190c217844b0982) (w 0x21bc405802b08a6 0xa9c34a803510ea 0x90c16d4047817e 0xd44ae84c1031a)))))) (q (q (q (q (q (w 0x9d421786c908a6 0x1eca023c02b008e 0x5dc15a811f029e 0xd9c0b28195044a) (w 0x1b0c1858275176e 0x286c21786c90b0e 0x130412382450882 0x2fe1648763008e)) (q (w 0xd24037839102d1 0x9b43368577003e 0x1fac14881b70172 0x202c43788750bae) (w 0x65c5db82b112ba 0x178401a82a713ee 0x1b2416487630056 0x14ac220873f085e))) (q (q (w 0x130412382450886 0x1bc1a6878080df 0xb2432180bf0ec2 0x90c01580370db6) (w 0x35a037c0470982 0x5743d940b9894a 0x5dc15a811f0fe6 0xd9c0b28195044a)) (q (w 0x10bc3648275176e 0x1e7418584411436 0x1b6c12282470256 0xdc26085870ec6) (w 0x11e164806f008e 0x21b46c4814d0839 0x1be02382a704ce 0x231c12c84df1139)))) (q (q (q (w 0x1bc22d83110d56 0xae023802b0bc2 0x21b428586c30839 0xc9c0158097008e) (w 0x1ae401b86db054e 0xd4023842f0d92 0x11c14a80fa8057 0x54435580e4806b)) (q (w 0xb3a04bc0470056 0x25c023845b0622 0xd4037402b8056 0x2c401ac0370db6) (w 0x1b6c032402b8056 0xd40158047006e 0xd618d83448057 0x6ac24782a10391))) (q (q (w 0x48c32a84d3140e 0x121c04c813f0282 0xec42d586b0808f 0x28a404f8661115e) (w 0x12f43188019008e 0x45404c877105be 0xac00784bf090e 0x21542748062808f)) (q (w 0x2134430885710c6 0x87c0e440638056 0x134c0d5842d08e6 0x121c04c814f0246) (w 0x28a404f852280cb 0x12fc24380650d56 0x11e02384a100c6 0x841ae82690925))))) (q (q (q (q (w 0x74c2ba85590f52 0x217442f865107da 0xac42c886110ae 0x14ac220873f006e) (w 0x61a010c0470886 0x74c2ac818d06ba 0x23041c188c311ee 0x8407b809f118a)) (q (w 0x11c220873f0132 0x3e015800e8043 0x8601080478c5e 0x112c39182ed0d61) (w 0x110c29584411436 0x1a2c1b4406388ae 0x1fca032c8770f56 0xec435887d306b6))) (q (q (w 0x1c8c31880190cc2 0xcc217844b0dca 0x194243811502a2 0x8425f815502ae) (w 0x1562037c00f0132 0xec41ae85970bca 0x1ea423f808b12b2 0x13e439f852b04ae)) (q (w 0x217429b84410886 0x218442f81510fd2 0x1bc010802b109a 0x902045c6310043) (w 0x1842438097857a 0x22c33084970182 0x1bc010809901ee 0x21344f783ca8043)))) (q (q (q (w 0x11c010406f8056 0x165c2d881ae8043 0x10d41b084050762 0x90c1a781fc8117) (w 0x421881d5022a 0x3a453e84870516 0x3c25f85cb04c6 0x601080990ee2)) (q (w 0xe0c45780631185 0x19841d8807d10da 0x2c631880f70032 0x25c3a740bf8132) (w 0xd8423783c90b4e 0x8400080bf086a 0x21b2000c099001e 0x1743fa409787a2))) (q (q (w 0x48c03e88c7115e 0x12fc243805f09a6 0x3c00080970032 0xfdc22b83fa80bf) (w 0x1144a284791176 0x90c0a681d518aa 0x20c0878a290482 0x17c0d5842d1932)) (q (w 0x2640108019012e 0x121c3b88001022a 0x3c318800f097e 0xf0c318851c808b) (w 0x10d401983610926 0x8425f8487008a 0x1160008099001e 0x4022844f0161))))))) (q (q (q (q (q (q (w 0x18bc04c800f0042 0x1d7c1074001801e 0x201c01b83230f2a 0x213443084d510b2) (w 0x4015885d0056 0x53c51440218b22 0xf32022c1030142 0x22f4460805f89aa)) (q (w 0xdc3af886d118a 0x25e21786b9014e 0x122c26286430501 0x640a7814d0552) (w 0x40c0eb81310c62 0x25c04f8007000a 0x42c880370ebe 0x83c28840978042))) (q (q (w 0x1bbc378861109aa 0x1d7c36d816f131a 0x10bc35c80a7006e 0x1a0414040b18002) (w 0x55428887950572 0x1b6c058802d02a2 0xa5c00080370ebe 0x110450d8631017a)) (q (w 0x2742c88021012e 0xc62010c0970042 0x1342224097816a 0x19f442b83ed00f2) (w 0x1ae40bb8155129e 0x644185830d1582 0x136c01b842f0332 0x217c191824b0f2a)))) (q (q (q (w 0x21644308d0110ba 0xfa4015884d100e 0x9fa026c0210002 0x2c440f084450812) (w 0xe0c461824b014a 0x8443688c51182 0x1e600084410e7e 0x21d446f805f11b1)) (q (w 0x29c01b875f119a 0xae202fc42f0d72 0x194490848b09f2 0x1960a8815502ae) (w 0x1e204ecc4f1b51 0x4026809f00ca 0x21cc04b898c814b 0x81c4a781e310de))) (q (q (w 0x122c262805f051e 0x23c12689210456 0x84052806b0112 0x25e000842f0d72) (w 0x34c345815308c5 0x1e540948228814b 0x6841d485048163 0x236c02a8169033e)) (q (w 0xc44186826b0162 0x2940f082f30cea 0x160c3578cf707aa 0x18c400c8079094a) (w 0x25d4010805f00ca 0x1ae401b87790896 0x110439f842f0cee 0x75c08a80950002))))) (q (q (q (q (w 0x8604b804d0206 0x5343d48ac10b0d 0xcba026c02b029e 0x13ac08e84d9041a) (w 0x1a4c18784f90f3a 0xdc36d844b12ea 0x17e0a987c880ab 0x1fa4187835b1886)) (q (w 0x1b6c015884d009a 0xbe2026c001006e 0x5441d880191b4e 0x1a2a032c3610c62) (w 0x19942c3824902b6 0x21b403f887900ca 0x8400083e900fa 0x9140d14065809a))) (q (q (w 0x20fc1d3849505ae 0x231c1888927137e 0x16442f08771093e 0x1b6c00080799036) (w 0x8403e80370f0e 0x73204bc04d00ca 0xe1c06683511862 0x10140a8807f0c62)) (q (w 0x840008097086a 0x1f40264097809a 0x231c366849e814b 0x32205fc7b517b6) (w 0x1aac3b1815505b2 0x1e1c225872302a2 0x29405f807f0cee 0x1b6c03280970112)))) (q (q (q (w 0x134010842f006e 0x175c04540658002 0x1a2a045c02110ea 0x22c332858702aa) (w 0x14ac1f4807d10da 0x13400080650886 0x18c42308660812f 0x29646188c103c2)) (q (w 0xf6c14980df0e9d 0x18c400c80cd0d6a 0xd84202815506ba 0x840528435089e) (w 0x25c03e844b0e32 0x296000804d00ca 0x1e8205fc5f30739 0x1b6c16c835b0b0e))) (q (q (w 0x55425140c1806e 0x22405f81510182 0x25c03e80a500d6 0x194026842f0d72) (w 0x53c1bb40658002 0xc4c20484e307fe 0x84434867102fe 0x112c4ba86310032)) (q (w 0x28a204bc04d0002 0x102435740a582a2 0x1efc22887e0819b 0xb340a7814d0622) (w 0x10141d08031084e 0x25c08a80950002 0x19408181d7014a 0x19dc01b86db0042)))))) (q (q (q (q (q (w 0x231a068c04d085e 0x135c23a830903fa 0x406880cd1776 0x25c31880191932) (w 0x13408181d7014a 0x206204bc02100ca 0x112c4ba841f0bae 0x102457f83b110ea)) (q (w 0x21b431880190d5e 0x110c29580950116 0x840328097009a 0x25400680208117) (w 0x3604b804d00ca 0x238446e8d830889 0xc4457f83b1001a 0x3342028031059a))) (q (q (w 0x45421786770032 0x25c01b86db03ae 0x18c404581030002 0x36032804d012a) (w 0xb44186827909b5 0x135c0f0867500da 0x22f43da80bf0152 0x10e45dd81cf1186)) (q (w 0x75c08a8409086a 0x19401086310206 0x25c026844b12ea 0xc6006808b0002) (w 0x8ec01883c915fd 0x19400280211932 0xfd44614031812e 0x34018844f118e)))) (q (q (q (w 0x40c0eb81150116 0x8404a8001012e 0x1f02000c065009a 0x363f087d300ba) (w 0x6000862f0099 0xfb425b805f0f51 0xac430803706f2 0x54c3bf40218002)) (q (w 0x129444b845f0a32 0x64000862f0d5e 0x1aba018c0210c62 0x18c400c80310826) (w 0x24c1cf40318042 0x18bc04f80050356 0x117c16c83ce809b 0x119c37886af01aa))) (q (q (w 0x134018802d086e 0x401086310032 0xac3188856809b 0x314c57387d480bb) (w 0xeac47b87b502a6 0x224401588570c5e 0x6401b87790ebe 0x13400088c500ba)) (q (w 0x863188020809b 0x1f7a02ec4130471 0x53c0a98941162e 0x8400c86af08be) (w 0x443b80370db6 0xb6419f40218062 0x144418787f50f2a 0x134010886d118a))))) (q (q (q (q (w 0xac0af884c8043 0x83c39e40318042 0xc2026c47509ae 0x31c3d5405f8c62) (w 0x196000886710e6 0x15d44768a0b0099 0x42026c45d1246 0x6340248467016a)) (q (w 0xebc5c289fd003a 0x95c3d787b306ca 0x1c0c2c88033009a 0x23b422587230e32) (w 0x7622e89230aea 0x108c1e0836b0005 0x18c58882890422 0x74c61e84d70be2))) (q (q (w 0x223c12b84810a6e 0x401587af1132 0x1b943a88a0b0886 0x248c2ba88ed085e) (w 0x1c84062400388ba 0x42ba801d0006 0x55c22e89231416 0xb6415189f68007)) (q (w 0x1ee412b873d09ae 0x282c0ab80650006 0x1404268400388ba 0x36cc292401d911e) (w 0x76149801d06ca 0x17c00c82970005 0xc401084411436 0x2e1425581fe8007)))) (q (q (q (w 0x236c45c86310032 0x8401880031136 0x55c01040038002 0x1ebc3a187a48093) (w 0x155c266404d8002 0xfcc2ab822c80bf 0x21cc3d58d3f00e6 0x27da031c00110ce)) (q (w 0x1cc1f9822d00be 0xc3c0a887a1009a 0x2484505802100c6 0x11744ce8703098a) (w 0xe3a026c0030092 0x124262804d02a2 0xc431780030042 0x2894199899a8007))) (q (q (w 0x8623a883f0622 0x2b043e484b70f01 0xc6001802b10ae 0x283c35580f91005) (w 0x53c0a5811503b6 0x1dc400084a9191e 0x54c01883a503aa 0x12600183ad010e)) (q (w 0x11c410184b918f9 0x148a026c003047e 0x1340a786ab00fa 0x8fc01881ab0092) (w 0xe940438153075a 0x40ed40318006 0x171432440498006 0x185c41f82d7049e))))))))) (q (q (q (q (q (q (q (q (w 0x1ed419e80cf09fa 0x206c3fa88c70ec2 0x1cac3c3851310da 0x178400080370db6) (w 0x262a026c6ab0006 0x13447c405f80fa 0x1f52026c00f029a 0x14a443688c70772)) (q (w 0x18e00086db0e56 0x1644024804d006e 0x1aba024c0310ee2 0x22643dd804d882a) (w 0x4695829880cb 0x22e135840280db 0x115418782c105e2 0x1fd446083830ec2))) (q (q (w 0x534036886d1122 0xdc36d800f01e6 0x1174491842f0cee 0x80c12040978002) (w 0x29600281ab0126 0x90c36885b10469 0xeec39e81d50b2e 0x22bc46182d90202)) (q (w 0x224446083830faa 0x11c404b80a500fa 0x1d44018800f0006 0x126024800108ba) (w 0x534355806d0a45 0x3c01b804900c6 0x3404410400f8062 0x84431849f10be)))) (q (q (q (w 0x1cac3c387510a2a 0x217401b845d0db6 0x201c42c885710a2 0x1dc4001802b109a) (w 0xd6c3ee40318002 0x1ff2024c8750ffa 0x1fba031c7bb0e9a 0x22a036c7af0e9a)) (q (w 0xc3c3ce82ef0582 0x7943dc87a10a6e 0x1b6c03181e100da 0x10bc33b86b9006e) (w 0x22e000845d1246 0x116018804500f9 0x1e41c18d6f1185 0xc4368891115e))) (q (q (w 0x1d4401b87870db6 0x1eba03cc00108ba 0x29aa04bc7cf08a2 0x53404b40a587ae) (w 0x12943578299014a 0x18c400c8079008a 0x3e000800f0062 0x88c2484031808e)) (q (w 0x310c03984150612 0x84431814f0f52 0x1e1c38187e90a2a 0x117402a86db0e56) (w 0x215c4288855006e 0xac426880710b2 0xc4001800f0002 0x55c007c00f0c5e))))) (q (q (q (q (w 0xc60a8800e8043 0xb640aa80c90d15 0x40ed86ab0ec6 0xc43b8842f0cee) (w 0xdc3c3844b0e46 0x79a022c003001e 0x175c39e8243049e 0xc3d5868b10e6)) (q (w 0x11e22e87511246 0x156000877f076d 0x1f043f984ab1709 0x1b6c3b1879d13ee) (w 0x1f4a03cc055006e 0x1e416c82b904fa 0x11c402386310032 0x15436d80450092))) (q (q (w 0x112c391802102aa 0x1bc0188003006e 0x346254045801e 0x1aac3b182d90d16) (w 0xac0188155008a 0x3c037862f001e 0x1e841f387be801b 0x9243d587b3184a)) (q (w 0x9ba015c6ab09ae 0x21ac439887500e6 0x11600088670f56 0x78407981e50f3d) (w 0x1b403180c10116 0xc4015849f008a 0x43b886310032 0x1bc00680210006)))) (q (q (q (w 0x18bc21786b9001e 0xba4000c00f00de 0x360f980008007 0x2007c1fb0001) (w 0xbf40004019825e 0xae09380008043 0x2018c12d0001 0xc1400040458602)) (q (w 0x1261818000808f 0x202ac3290001 0xbfc0004063860e 0x1be0f5800080db) (w 0x203cc3250001 0x2774000408b85f6 0x2963878000812f 0x2054cb570001))) (q (q (w 0x11a400040b5971e 0x3065fb8000817f 0x2001c0031811 0x2afc00040c597ea) (w 0x32623b8000818f 0x2066c70d0001 0x3b400040cf84b6 0x34e0d9800081a3)) (q (w 0x206ac4af0001 0x12c400040d799ce 0x38632c800081bb 0x2071c6730001) (w 0x12d400040e58f36 0x3b615d800081d3 0x2077cd950001 0x25ec00040f799be)))))) (q (q (q (q (q (w 0x436325800081f3 0x2087c7410001 0x14c00041138976 0x45e09a800080a7) (w 0x2051c0a30001 0x72c000411b9832 0x47e1a08000823b 0x2090c2870001)) (q (w 0x2dfc00041238b3e 0x49e2c08000824b 0x201cc0390001 0x4ec000412986c6) (w 0x4b661d80008257 0x201ec03d0001 0x2764000412f8386 0x4d626780008263))) (q (q (w 0x2055c0ab0001 0x14400040238046 0x4ee6d8800080a3 0x209fc1f70001) (w 0x8cc0004141851a 0x60a280008287 0x2314471819d0ffd 0x1fa20a2c82b11a2)) (q (w 0x201c42c8863033a 0x576318803c82b7 0x21420afc907118d 0x59642e88550202) (w 0x1fba064ca8f0191 0x1f20b3c2e30b26 0x194454416982ba 0x1ecc026889e80cb)))) (q (q (q (w 0x13ac354404d911e 0x5d6055863282d7 0xe120bbc4eb1431 0x121c06f80f318aa) (w 0x5a445788a10006 0x52a0b4c0ab02ba 0x1f40bfc1030126 0x22340bb87f0830f)) (q (w 0x1fba0c8c8a9113e 0x4aa0b5c88f02d6 0x90411f816104c2 0x104c051812f0106) (w 0x1c8c0c886af02d6 0x24c0d580cd0896 0x64018805f0206 0x2ac0c381150056))) (q (q (w 0x18d4244408382d2 0x248c22b8b850ab2 0x22bc461845d0a6e 0x33645088c106ca) (w 0x5a4041889101da 0x1d12041c1750156 0xac08a80971a06 0x1f4a076c0310032)) (q (w 0x25c2095c41503e2 0x59442f40ed81da 0x218c3018860825f 0x1d6c408416590be) (w 0x4f43e741698dfa 0xeec073413d8232 0xef2073c6a90d62 0x61e45d87f30daa))))) (q (q (q (q (w 0x112c391813d01ce 0x5b209ec42f0dca 0x204c59e416d8356 0xd2c0ef8389111a) (w 0x1c8c27181ad0e8a 0x63c06041938896 0x5fc09a80dd0582 0x37603180c182ea)) (q (w 0x35404682b70481 0x5fc06080dd0276 0x56411f408d82ea 0x4d424780930582) (w 0x64018816d0042 0x322010c175011a 0xc400c803309a6 0x2ac0ae84968067))) (q (q (w 0xa7c17340c18032 0x123c08b8155038a 0x25c2064c1030126 0x356018801902d2) (w 0x30406a80930481 0x1dc4019845d1246 0x5b401080a30156 0x20c04680190062)) (q (w 0xa744b8409382ea 0x8409080c9012e 0x5b4060844b0e46 0x45400c80310066) (w 0x20c0498771011a 0x592010c0ab02ea 0xce023830901f6 0x1d12041c1b10765)))) (q (q (q (w 0x8a041c083141e 0x8a046c02100de 0x11940634093830a 0x1b4204cc099090e) (w 0x4a407c821d0ad6 0x28e0558051024e 0x30646389070a45 0x28e010808d0145)) (q (w 0x28c01b86db0065 0x2340558051024e 0xce01080930042 0x84037843f02f5) (w 0x8c046c0310032 0x33a011c0210066 0x7640284033810e 0x116c02b40878156))) (q (q (w 0x215202bc30900f2 0x1b413583b512ba 0x49c118861700ae 0x112c382842f0d92) (w 0x63c0234057802a 0x21c02b81551582 0x1ac0c280990066 0x7b4368818d0716)) (q (w 0x234055805100de 0x8c055802100a2 0xab2010c0210c5e 0xd2011c26d0586) (w 0x3ec1fe863d072a 0xce16486db0ef2 0xd622e899d0455 0x3e2028c35310a9))))))) (q (q (q (q (q (q (w 0x185c01940578412 0x1be03580348067 0x69c0e88b69080a 0xf7c35d847d0486) (w 0x22c32b8653054a 0x172c0a0896d03aa 0x1e63b8802114fa 0x130200dc01b0905)) (q (w 0x21e0cb801b044e 0xac413b801f0221 0x8b44cd82c912ba 0x1b2435c8023010e) (w 0x120c00d81e3085e 0x36f4268401b832e 0x2a9c3f0401f9176 0x4cc2c140239176))) (q (q (w 0x5442b89c90d5e 0x2dc46840878c2e 0x3ba046c5430a8a 0xf344624093878a) (w 0x26601b875f1182 0x7540b7811b0161 0x842888309008a 0x5bc09240a38276)) (q (w 0x2c608280a08157 0x1ee0a9807b0661 0x8404d8bab0295 0x48c0ea806e816f) (w 0x28c378406f808e 0xa140c282008147 0x3a2063c0e9024a 0x57a05bc021016e)))) (q (q (q (w 0x25d42888119152a 0x326507844b028a 0x33e0b7817100d9 0x273a06ac6a912e1) (w 0x376196879500ba 0x1c4077c15311f9 0x145439e8921048a 0x154406e88c50d32)) (q (w 0x112c4ba8075065a 0x1ae405380370ef2 0x312038c021085e 0x1d600581530136) (w 0x2b0431687950375 0x3166d080df01ea 0x33c016824b00dd 0xc8c18480c501bb))) (q (q (w 0x1a62088c0710042 0x53439e81890a1e 0x368403d8bdf1242 0xc2406e844b12ea) (w 0x1c401081110646 0xe143ca88b881bb 0x3c400a8c531582 0x3740eb821301be)) (q (w 0x392038c02100e2 0x273a06ec0a90a1e 0xe6a072c7950472 0x25d407288c51276) (w 0x10944ed40e58896 0x1e5404889cf02a6 0x3bc08541118496 0x231434c893b0916))))) (q (q (q (q (w 0x1c401580e50222 0xa444640718042 0x27c2a8805d111e 0x17601b875f011a) (w 0x230c16c803b0175 0x35c08f805d1122 0x1c1435c875f0612 0x10bc01b87950a22)) (q (w 0x1c401086310896 0x35a01dc071026e 0x17601085110612 0x11ec20484c3008d) (w 0x37c0798c55195e 0xc24318805d1b42 0x8422585110e32 0xa202ec0710076))) (q (q (w 0x22e4455809f0aa2 0x17431888d1118a 0xa6038803b07d2 0xd418481d5008d) (w 0x284490806b098a 0x8401481030296 0x18bc02f402980e2 0x54c22f82388077)) (q (w 0x26202ec16718aa 0x18bc02e88a10816 0x1d7c32180a7011a 0xdc06487230d72) (w 0x84318844b085e 0xa40158071022a 0x22e449d81be80bb 0x226c468882b118a)))) (q (q (q (w 0x4c015811500ba 0xa400c80310076 0xc401d815d00e2 0xa603880290032) (w 0x208c45a82e10fb5 0x1adc3e7405d9192 0x4043ee405f99f6 0x65c15886d5058e)) (q (w 0x1b24097805f00ba 0x176221852b085e 0xe8a02fc31d18ed 0xc741fc864d0b62) (w 0x283c246840918ee 0x2aa038c0370f0e 0xef4606408d823a 0x53c507810b0086))) (q (q (w 0x112c4ba8ac10a52 0x172021c42f0dca 0x1640a580df01ea 0x8409280ab03aa) (w 0x241a02ec62d011a 0x3ec00d87b5029e 0x215c46088c30a16 0x18b402e881b117a)) (q (w 0x23421786e50042 0x534252829880bb 0x16403d814b0212 0x17400a81250156) (w 0x22440f287b48133 0x2ac04c81d500f6 0x10bc35c8021024a 0x1bac021405d80ba)))))) (q (q (q (q (q (w 0x80418480b48133 0x26402182190ec6 0x2bc056862d1582 0x26603a800b0136) (w 0x27e46389070ec5 0x1bac4618355115d 0x224442b88c1013e 0x2bc056862d0132)) (q (w 0x3fc0a5809b029e 0x26603a8ac10016 0x5456082370555 0x1d4014809918aa) (w 0x1a0a04fc02100ba 0x1024271812d06ea 0x42c15580e9016e 0x54005809f08f6))) (q (q (w 0x1d4014809918aa 0x264319802100ba 0x27e010805d0052 0x27c42b80850fa9) (w 0x17403a8099002a 0x4e202ec0290042 0x1d601a822f0492 0x2c40a5806b0c5a)) (q (w 0x1c09281d5020a 0x1aba042c42f0d72 0x76c2e5856116f2 0x315415540998052) (w 0x54c175409f802a 0x1dc204fc015013e 0x5404f81db0132 0x842258975010a)))) (q (q (q (w 0x84063805d0052 0x27e02e8007000a 0x1ed40a98c550409 0x10bc38c86b903ca) (w 0x4940ea80850896 0x224402e80070042 0x14a202ec09f10ae 0x18bc03e409f85d6)) (q (w 0x1b340ed40a780ba 0x227c1a988ac8157 0x286c14b80ab013e 0x18c4225844112ea) (w 0x178405381030142 0x27e02e80290b22 0x1ed462a80b1027d 0x1d8c2c383fd0612))) (q (q (w 0x3040a687d505b2 0x8404f80ab118e 0x224204fc05d0052 0x18bc318807d019a) (w 0x1ecc39a87b0814f 0xd7c03284150f72 0xe6406684411436 0x11043828a1b06be)) (q (w 0x9ac03586310896 0x40c05080e90296 0x8431780a7000a 0x123424a8c7480cb) (w 0x17404f80648143 0x3ac033811a80bb 0x10c4184823c80cb 0x52c04482f51886))))) (q (q (q (q (w 0x8421786e500ca 0x19e014805d011a 0xcdc13581390559 0xc2403780490492) (w 0x10bc36486e51886 0x215c02888628093 0x224316804910b2 0x178401080ff0296)) (q (w 0xa402e808d0b22 0x364037404980ce 0x1efc1a987b280a3 0x52c12480890f6a) (w 0x286c14b806500a2 0x23403380490882 0x17401485e10042 0x15411e40498b22))) (q (q (w 0x215c17287d480ab 0x1b9402a867f0306 0x584225842f12ea 0x9c00a804f0812) (w 0x75c10980f1005e 0x17401080491932 0x12640a540498052 0x269202ac089009e)) (q (w 0x80424d8da100c2 0x310c1848aeb008e 0x31cc10a406780aa 0x2b042c387b50f3e) (w 0x1b94033805501ea 0x1240148021085e 0xfbc000409f80ba 0x92419b87a90272)))) (q (q (q (w 0xc24037842f0d92 0x52c03580c71886 0x1b9402a809f1b42 0x174010862d085e) (w 0x2fa000c0490052 0x1ec0a580559756 0x82037c0210112 0x2eec260405580aa)) (q (w 0x130c20486af10ae 0x8402a800b024a 0x400a804900ba 0x2bac100804680ab) (w 0x1546d08c430612 0xa402e802100de 0x124000842f0dca 0x115c0c3885480ab))) (q (q (w 0x13c1ae8153042e 0x5421786e5029e 0x2eec1fc404f81be 0x10241cd88c70fea) (w 0x5341c38a0f080a 0x524225897517d2 0x1d9c3fa406f8212 0xd740a68405141e)) (q (w 0x115c06783e3011e 0x310c0d88309063a 0x17840108087055e 0x1de421786e512ea) (w 0x1104014804f006e 0x1742258719003e 0x42406f801500aa 0x1544037404f8002)))))))) (q (q (q (q (q (q (w 0x402a8021009e 0x13e02e80490052 0x3ac62a8ac107f9 0x1c6406f801f009e) (w 0x15400080150896 0x33c12480d8803f 0x30a027c0210022 0x924169406f8492)) (q (w 0x286c074805104d6 0x52c0448da10882 0x36840a58089009e 0x400a8055003e) (w 0x6024805d0042 0x40028007018d 0x2f2000c0210092 0x41c07e803b0c5e))) (q (q (w 0xd403e85f2803f 0x22403181d50c5e 0x36840a5813b00d6 0x108200fc021003e) (w 0x3444c58983094e 0x3f40108bdd19da 0x1984030810e8077 0xec024c08f0c5e)) (q (w 0x402e801f020e 0x368409d80e88077 0x4010801f0076 0x174000877500ba) (w 0x76c50c86fc8003 0x67422589890e46 0x5cc68186d902c6 0x25c07080031022)))) (q (q (q (w 0xc40158019022a 0x28402f8c74803f 0x3041cd804302a6 0x25d43168079141e) (w 0xa4000802b0896 0x26419088568077 0xec00a842f0dca 0x91420c40558052)) (q (w 0x3040ad80830d52 0x842a88055141e 0xac08a80290bc2 0x1de422589750e46) (w 0x401d8015006e 0x1760ce87f280ab 0x1aa445788171176 0x15403c805f941e))) (q (q (w 0x542208a1b052e 0xac08a80290076 0x2e4102403b8002 0x112c38c8c551582) (w 0x13400b4055802a 0x14c2b784e30d52 0x1540a98c430612 0x36c21786e508a6)) (q (w 0x1362258723002a 0x4f406081530a25 0x18b400a80db009a 0x84225872312ea) (w 0x4018802b022a 0x6a02ac03b0052 0x1f5c3ee87db0f86 0x21540bb885e80c3))))) (q (q (q (q (w 0x1ee42b88510fd2 0x1843b1830904b9 0x92030c6431582 0x3dc29e81810536) (w 0xc2424e805301f2 0x1840a98c430532 0x41421786e50056 0x2302012c0190402)) (q (w 0x206c45e88c30036 0x7c3218453004a 0xac225872300f6 0x54c021401f822a) (w 0x283c020801700e2 0xac2258723003e 0x39c02e401f822a 0xce40268a0f0082))) (q (q (w 0x5414b844702d6 0x1c8c39f8a1b003e 0xec02a844b0882 0xac08a80290042) (w 0x1c200fc0010062 0x18c462a8dbd02a6 0x2ac50780c10216 0x401580290042)) (q (w 0x18c400f4025803e 0xc400c80ec8077 0x5ac253812a8083 0xe6c19781910d52) (w 0x112c4ba8723002e 0xfc13280b2802f 0x102429082990102 0x112c39181910d5e)))) (q (q (q (w 0x230c20588a0807f 0x20cc034803e8087 0x308409682010286 0x10400b84e30086) (w 0x9401d844b0e46 0x4540148021003e 0x5e000802b0032 0x6c4c480790df9)) (q (w 0x58c3168d09033a 0x1b640bc817d02f6 0x8405480e10006 0xc400c81150052) (w 0xe6c06040038002 0x10244ba8079141e 0x101c202844b0792 0x254316837d07ba))) (q (q (w 0x401580190006 0xe3188029002e 0xe5c21c83091885 0x8403c85cb142e) (w 0x101a00dc0951932 0x285c1bf842b0792 0x1b9400c801b0c66 0xa5c02f8095085e)) (q (w 0x11043918a1b0082 0x45401480150896 0xc00b80010056 0x25c68180d48037) (w 0x5c001801b007a 0x45400c802b0062 0x16409240018002 0x55c0004003818e)))))) (q (q (q (w 0x26c032814a802f 0x84046811d002e 0x28c06c811e8037 0x2ac490842f0d72) (w 0x5bc031401f8042 0x43c0a540258276 0x2e9c11085ad00b6 0x94007810d023e)) (q (w 0x52a007c017003e 0x2c07e801f8136 0x8400d8017001e 0x142007c00102a2) (w 0x8403f801b9242 0x2e9a014c00102ae 0x3e42d480570b9e 0x1d201dc13100c6))) (q (q (w 0x1ae4014803b03aa 0x1dc40ab8021085e 0x52c03580010c5a 0x1e54016402981fe) (w 0x40108ac100fe 0x1efc3d18032805b 0x1e542c382470f52 0xdc2a88ac100a2)) (w 0x110450d82970c66 0x40ab8021005a 0x544007808d0052 0x298002))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,224),(1,8633895966300445990959),(4,98967590600839),(6,15772000427),(7,129206441951366),(8,657604719695413264),(10,14362787926),(11,145),(12,1269899),(13,1080948582830440495),(14,103371644043208280987328534),(15,62265361982947223244161071),(16,46),(17,12618707937094636593174),(18,824243404003164294),(19,114363102060679),(20,1058445978326204550),(21,1286299),(24,1269907),(26,26391433527310),(27,413),(28,139103321907373),(30,117661637206151),(34,12617924778),(35,12617859226),(36,64685169125672580939866246),(37,123709487775768),(39,693634616628691078),(41,1053945678844493871),(49,11946770586),(51,6490997543674827614477854767792175),(54,103366039781530),(55,916146359717779699316918984751),(59,138548666662969),(63,9335137998014946861103),(66,968373985778655279),(69,12684976283),(72,12215058480),(73,129207784562827),(78,594280737700078172957720633391),(82,1053956124540297359),(85,1139543212648153271),(91,8634004052691368624262),(95,9335106441476708581423),(98,72543482209174634349289519),(99,8633895966300445949999),(101,3837319131933054533654),(104,76473191860486407596326959),(105,57128497300358411217584175),(107,846777345595490438),(110,1080963976530018351),(113,1135006074090520730),(137,9335106444225487724591),(146,100066967896210),(151,109416420787291612588195882),(156,8486322008206566809616),(157,100617327558790),(161,9334876754598251790471),(174,13893034119),(183,94018043199622),(184,98416089710726),(189,95117554827398),(190,99515601338502),(197,138554572505116),(199,1548344),(201,5132006769542598706350673698701318),(224,13872654188542725644316),(227,1053968764427231282),(235,113809789468807),(242,1360130521329647633),(250,1058459174412042378),(256,1053936882281431087),(303,9335137998014946975950),(320,911196412949403649302826819641),(321,1824012830304206920),(329,1540314641283465238),(331,24832032869),(370,1441182120482643985),(431,111834272426525270594928690),(432,1085491219147604110),(460,100953940049993599566864398),(508,8389001245),(512,47832447205401),(535,432),(544,420),(545,416),(549,428),(551,76171219020333937753448590),(552,3154321425),(553,139104395567159),(566,139102985576473),(581,131951059468335),(610,131951059501103),(611,702640715096104976),(619,491568),(661,3416427),(695,1139531664219070610),(707,3758481425),(789,83572547854352),(860,3547439),(868,3547447),(870,1859767),(882,3547457),(892,139104395993293),(898,3514703),(908,3514711),(913,3514715),(945,491576),(950,1013424829015400495),(958,62129386946608),(994,684627416971264024),(1168,131951059410991),(1238,113810661916807),(1292,12765628834750780792858),(1293,3449203),(1322,139104060407989),(1376,12215058489),(1528,139104060145844),(1529,127007553347719),(1580,824239005419749462),(1622,100615649910926),(1672,1819518574713471015),(1703,9335137998015349260457),(1744,113809789468811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521674 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xd2016c6cd0125 0x34c071807f1242 0x54407e81d500d6 0x35c0128063195a) (w 0x55c014802d0276 0x3e0008021001e 0x4bc17281390561 0x1b94364852b0c5a)) (q (w 0x37c560842f0886 0xc092814b03aa 0x12c010800f02ae 0x131c3df40258002) (w 0x52a014c5870ec6 0x3c01281090006 0x55c00f40038042 0x2c00b80b6803f))) (q (q (w 0x1b2001c00f0006 0x5bc3e282d9031e 0x1f42012c0030276 0x135a016c7b108a2) (w 0xc24135803380de 0x52c02c804700c6 0x18bc016801d01be 0x112c22087191436)) (q (w 0x7600081570042 0xa41fc82490c55 0x1dc01b87790382 0x9201fc0290077) (w 0x3c0018631003a 0x2c07e801e803b 0x40108003003a 0x7649080908007)))) (q (q (q (w 0x10bc372815700ce 0x7c22780c4803f 0x84316804f011e 0x40018157001e) (w 0x4246d0804e803f 0x40018157003e 0x55c033801a803f 0xa200dc42f0dca)) (q (w 0x54400d80259582 0xc0ab800f0042 0x1e7a00dc01f0002 0x2b042c387a90802) (w 0x2fc135801502ae 0x3c00080210016 0xa2005c01b003e 0x84560801b82a2))) (q (q (w 0x2e005800102ae 0x44c06880491b41 0xc00586310042 0x8c016401f801e) (w 0x1c64490818b07f2 0x10d420240238896 0x544149802306ba 0x13c6d0808f01be)) (q (w 0xb400f844b0e32 0xc0ab800b0c62 0x32b200fc0210002 0xc005801f014a) (w 0x2140104003801e 0x90c048400b8006 0x18cc52a80091a9e 0x2c00e85cb04be))))) (q (q (q (q (w 0x55c0038125001a 0x9401080010006 0x40ab802102a2 0x115c25580ca8013) (w 0x15cc3be88b90fbe 0x1db42d286330ae2 0x9c2038409086a 0x26b40eb80df005e)) (q (w 0x840928009012a 0x5400180070002 0x6a004cac10016 0x24063400b82ae) (w 0xc00380050042 0xd40ea81f4800f 0x52c03580ab1242 0x3601f802c8013))) (q (q (w 0x55c00286310012 0x1c081815103ae 0x2601080010006 0x18bc02383090065) (w 0xe405f820104d6 0x2a007c4411436 0x18c4016800f0076 0x55c00381510012)) (q (w 0x40108003000a 0x112001c00102aa 0x5ec0b7817d066a 0xc4015801902e2) (w 0x22c2d640058006 0x97c1e38a5517e2 0x8400e86f90b96 0x400b80030032)))) (q (q (q (w 0x1314140848a800f 0x18bc05580370ebe 0x16440108643000e 0xac0124007802e) (w 0x2e318800c8013 0x8400b80070012 0x42003c0030056 0x15ba004c7c508a2)) (q (w 0x2864229805309c6 0x1ebc3d987a90612 0x742c387630f76 0x454560844b0e46) (w 0x5c01080070062 0x24010400d8006 0x2600180310032 0x1e7c3d9819308d9))) (q (q (w 0x286c14b8001022a 0xa0a007c0030882 0x3444208840d0c32 0x7941168399040e) (w 0x9ac1af81c700e6 0x161c19e82c1057e 0xb414b800f0492 0x1b9435c8a1b0c62)) (q (w 0x112c21784410e0a 0x40c0a181a90c5e 0xe410080090026 0x1c00c8001001a) (w 0x1e00180170042 0x1c015800b0049 0x5540018021002e 0x27462c40078002)))))) (q (q (w 0xc400c80dd0c5e 0x24840ae80908017 0x8403f800b02ae 0x2e00380010006) (w 0x3601080170039 0x1be40a383c906c1 0x1c00180190002 0x55c0ae80088007)) (q (w 0x1c0018009801a 0x2001c00b0002 0x18ca004c0070012 0x2fcc202837d007a) (w 0x10d40018005012a 0x55400380010012 0x2 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h31 h32 h55 h57 h59 h60 h61 h79 h80 h95 h96 h97 h109 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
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
  have u121 := (R u57 Z2912 57)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521674 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3960,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1072,(R Z2007 u119 119),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u79 Z331 79),Z4085,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1267,(R u98 Z2163 98),Z3395⟩,⟨Z554,(R (R Z1495 u95 95) u125 125),Z2368,Z3682⟩,⟨(R u82 Z907 82),(R Z1793 u97 97),Z2679,Z3864⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1120 82),Z2029,(R u60 Z2978 60)⟩,⟨⟨(R Z374 u16 16),Z4115,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u82 Z1329 82),(R u60 Z2226 60),Z3496⟩,⟨Z638,Z1532,Z2446,Z3738⟩,⟨Z941,(R u98 Z1828 98),Z2733,Z3896⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4026,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2054,(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4135,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1394,Z2256,Z3572⟩,⟨(R u80 Z701 80),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨(R u18 Z985 18),Z1872,Z2768,Z3918⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4046,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1215,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3318⟩,⟨⟨Z515,Z4161,Z515,Z515⟩,(R (R Z1442 u96 96) u124 124),(R Z2302 u61 61),Z3617⟩,⟨(R (R u80 Z829 80) u96 96),Z1752,(R u123 Z2622 123),Z3827⟩,⟨Z1038,(R u98 Z1937 98),Z2859,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1083 18),Z2011,(R u57 Z2922 57)⟩,⟨⟨(R u79 Z335 79),Z4095,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1288,(R Z2191 u59 59),Z3428⟩,⟨Z562,Z1500,Z2374,Z3691⟩,⟨(R u82 Z914 82),Z1799,(R Z2694 u124 124),Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1151 u31 31) u55 55),Z2039,(R (R Z3013 u121 121) u124 124)⟩,⟨⟨(R Z378 u16 16),Z4119,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1343,(R u60 Z2231 60),Z3517⟩,⟨Z650,Z1536,(R (R Z2460 u16 16) u64 64),Z3756⟩,⟨Z951,(R u98 Z1838 98),(R (R Z2748 u119 119) u125 125),Z3901⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4030,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1190 32),Z2059,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4141,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u60 (R u32 Z1401 32) 60),(R Z2273 u124 124),Z3579⟩,⟨(R u80 (R u79 Z755 79) 80),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2577 82) 98),Z3800⟩,⟨(R u82 Z1007 82),(R (R Z1903 u97 97) u109 109),Z2779,Z3923⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4054,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1234 u96 96),(R u34 Z2122 34),Z3325⟩,⟨(R Z534 u15 15),Z1447,Z2332,Z3632⟩,⟨(R u18 (R u1 Z838 1) 18),Z1765,(R u123 Z2634 123),Z3831⟩,⟨Z1046,Z1958,Z2878,Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3994,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1094 18),Z2018,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z342,Z4105,Z342,Z342⟩,(R u18 Z1302 18),(R Z2196 u59 59),Z3452⟩,⟨(R Z590 u16 16),(R u32 Z1504 32),(R u63 Z2385 63),Z3706⟩,⟨Z924,(R u34 Z1810 34),Z2700,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1156,Z2043,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u80 Z399 80),(R Z4125 u109 109),(R u80 Z399 80),(R u80 Z399 80)⟩,(R (R Z1366 u31 31) u59 59),(R u60 Z2239 60),Z3536⟩,⟨(R Z669 u109 109),(R Z1549 u96 96),(R u80 Z2479 80),Z3762⟩,⟨Z965,Z1852,Z2753,Z3907⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4038,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1197 32),(R u57 Z2067 57),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z469,Z4145,Z469,Z469⟩,(R u60 (R u32 Z1407 32) 60),Z2281,Z3594⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z1736 98),Z2594,Z3806⟩,⟨(R u82 Z1012 82),(R u34 Z1911 34),Z2787,Z3929⟩⟩,⟨⟨⟨Z307,Z4058,Z307,Z307⟩,(R u57 Z1242 57),(R u34 Z2134 34),Z3333⟩,⟨(R u79 Z543 79),(R (R Z1470 u31 31) u61 61),Z2339,Z3639⟩,⟨(R u82 (R u65 Z864 65) 82),Z1770,(R Z2643 u119 119),Z3837⟩,⟨Z1057,(R Z1982 u55 55),(R (R Z2884 u55 55) u64 64),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3998 u109 109),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1107 82),Z2025,(R u60 (R u57 Z2968 57) 60)⟩,⟨⟨(R u79 Z346 79),Z4109,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u82 Z1319 82),(R u123 Z2216 123),Z3489⟩,⟨Z626,(R u32 Z1514 32),(R u63 Z2396 63),Z3722⟩,⟨Z936,(R u34 Z1815 34),(R (R Z2722 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨Z159,Z4022,Z159,Z159⟩,(R Z1176 u95 95),Z2047,(R u60 Z3091 60)⟩,⟨⟨(R u1 Z420 1),(R Z4129 u109 109),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u123 Z1382 123),(R u60 Z2243 60),Z3543⟩,⟨(R Z692 u16 16),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2511,Z3773⟩,⟨(R u18 Z971 18),Z1862,Z2761,Z3912⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4042,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1205,(R u57 Z2083 57),(R Z3228 u125 125)⟩,⟨⟨Z492,Z4153,Z492,Z492⟩,(R u60 (R u32 Z1413 32) 60),(R Z2297 u61 61),Z3613⟩,⟨(R u80 Z814 80),(R u98 Z1742 98),(R (R Z2615 u55 55) u59 59),Z3816⟩,⟨Z1026,(R u34 Z1918 34),Z2799,Z3933⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4064,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u57 Z1254 57),(R u98 Z2154 98),Z3341⟩,⟨Z547,Z1479,Z2344,Z3647⟩,⟨(R u82 Z901 82),Z1781,(R u60 Z2656 60),Z3858⟩,⟨Z1065,Z1988,Z2904,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3981,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1074,(R (R Z2008 u111 111) u119 119),(R Z2911 u128 128)⟩,⟨⟨Z332,Z4088,Z332,Z332⟩,Z1273,Z2166,Z3399⟩,⟨(R u79 Z555 79),(R (R Z1496 u95 95) u125 125),Z2369,Z3684⟩,⟨(R u82 Z909 82),(R Z1794 u97 97),Z2680,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4005,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,Z2030,(R u60 Z2981 60)⟩,⟨⟨(R Z375 u16 16),Z4116,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u82 Z1332 82),Z2228,Z3498⟩,⟨(R u79 Z645 79),Z1533,(R Z2456 u64 64),Z3739⟩,⟨Z948,(R u98 Z1829 98),Z2736,Z3898⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4027,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1182,Z2055,Z3177⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1395 32),Z2258,Z3574⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3793⟩,⟨(R u82 Z997 82),Z1881,Z2769,Z3920⟩⟩,⟨⟨⟨Z249,Z4049,Z249,Z249⟩,Z1218,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3319⟩,⟨⟨Z520,Z4164,Z520,Z520⟩,(R (R Z1443 u96 96) u124 124),Z2329,Z3618⟩,⟨Z830,Z1754,Z2624,Z3828⟩,⟨Z1039,(R u98 Z1942 98),Z2871,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3985,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1087 18),Z2013,(R u57 Z2932 57)⟩,⟨⟨Z336,Z4101,Z336,Z336⟩,(R u18 Z1290 18),(R Z2193 u59 59),Z3434⟩,⟨Z565,(R u32 Z1501 32),Z2375,Z3697⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1800 34),(R Z2695 u124 124),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4009,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1153 u31 31) u55 55),Z2040,(R (R Z3015 u121 121) u124 124)⟩,⟨⟨(R Z379 u16 16),Z4120,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1344,(R u60 Z2233 60),Z3521⟩,⟨Z652,Z1545,(R (R Z2461 u16 16) u64 64),Z3758⟩,⟨Z960,(R u98 Z1839 98),(R Z2749 u119 119),Z3902⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4033,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1191 32),Z2060,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,(R u60 Z1403 60),Z2277,Z3589⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1719 34),(R u98 (R u82 Z2583 82) 98),Z3801⟩,⟨(R u82 Z1008 82),Z1905,Z2781,Z3924⟩⟩,⟨⟨⟨Z300,(R Z4055 u109 109),Z300,Z300⟩,Z1235,(R u34 Z2125 34),Z3327⟩,⟨(R u79 Z539 79),Z1452,Z2333,Z3633⟩,⟨(R u18 (R u1 Z840 1) 18),Z1766,(R u123 Z2635 123),Z3832⟩,⟨Z1051,Z1959,(R (R Z2880 u55 55) u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨Z88,Z3995,Z88,Z88⟩,(R u18 Z1095 18),Z2019,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨(R u79 Z343 79),Z4106,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u18 Z1303 18),(R u123 Z2204 123),Z3456⟩,⟨Z615,Z1510,(R u63 Z2388 63),Z3716⟩,⟨Z926,(R u34 Z1811 34),Z2706,Z3881⟩⟩,⟨⟨⟨Z139,Z4017,Z139,Z139⟩,Z1158,Z2044,(R (R u123 (R Z3068 u121 121) 123) u124 124)⟩,⟨⟨Z402,(R Z4126 u109 109),Z402,Z402⟩,(R (R Z1367 u31 31) u59 59),(R u60 Z2240 60),Z3538⟩,⟨Z671,(R Z1550 u96 96),(R (R Z2482 u111 111) u128 128),Z3763⟩,⟨Z966,Z1854,Z2755,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4039,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1199 32),(R u57 Z2070 57),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z471,Z4146,Z471,Z471⟩,(R u60 Z1410 60),Z2285,Z3595⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1737 98),Z2597,Z3808⟩,⟨Z1021,(R u34 Z1912 34),Z2788,(R Z3930 u109 109)⟩⟩,⟨⟨⟨Z310,Z4059,Z310,Z310⟩,(R u57 Z1245 57),(R u98 Z2148 98),Z3335⟩,⟨(R u79 Z544 79),(R (R Z1471 u31 31) u61 61),Z2341,Z3641⟩,⟨(R u82 (R u65 Z866 65) 82),Z1777,Z2647,Z3840⟩,⟨Z1058,(R Z1983 u55 55),Z2897,(R Z3951 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3999,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1109 82),Z2026,(R u60 (R u57 Z2969 57) 60)⟩,⟨⟨Z349,Z4110,Z349,Z349⟩,(R u82 Z1322 82),(R Z2218 u111 111),Z3491⟩,⟨Z627,(R u32 Z1515 32),(R u63 Z2399 63),Z3724⟩,⟨Z937,Z1824,(R (R Z2724 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4023,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1177 u95 95) u119 119),Z2051,(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨(R u1 Z421 1),(R Z4132 u109 109),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u123 Z1383 123),Z2250,Z3546⟩,⟨(R Z694 u16 16),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R Z2538 u97 97) u121 121),Z3774⟩,⟨(R u18 Z972 18),Z1866,Z2762,Z3913⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4043,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1211,Z2086,(R Z3229 u128 128)⟩,⟨⟨Z495,Z4154,Z495,Z495⟩,(R u60 Z1414 60),(R Z2299 u61 61),Z3614⟩,⟨(R u80 Z816 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2616 u55 55) u59 59),Z3817⟩,⟨Z1027,(R u34 Z1922 34),Z2802,Z3934⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4079,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1256,(R u98 Z2157 98),Z3359⟩,⟨Z548,Z1481,Z2345,Z3651⟩,⟨(R u82 Z902 82),Z1789,(R u60 Z2664 60),Z3859⟩,⟨Z1069,Z1991,(R (R Z2906 u119 119) u128 128),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3982,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1077 18),(R (R Z2009 u111 111) u119 119),(R u57 Z2920 57)⟩,⟨⟨Z333,Z4091,Z333,Z333⟩,(R Z1285 u121 121),Z2170,Z3422⟩,⟨(R u79 Z556 79),(R (R Z1497 u95 95) u125 125),Z2370,Z3686⟩,⟨(R u82 Z910 82),(R Z1795 u97 97),Z2683,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1130,Z2031,Z3010⟩,⟨⟨Z376,Z4117,Z376,Z376⟩,Z1337,(R u60 Z2229 60),Z3500⟩,⟨(R u79 Z646 79),Z1534,(R (R Z2458 u16 16) u64 64),Z3741⟩,⟨Z949,(R u98 Z1836 98),Z2745,Z3899⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4028,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u32 Z1184 32),Z2056,Z3195⟩,⟨⟨(R u65 Z449 65),Z4137,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1399 32),Z2262,Z3575⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3794⟩,⟨(R u82 Z998 82),Z1894,Z2776,Z3921⟩⟩,⟨⟨⟨Z261,Z4051,Z261,Z261⟩,Z1227,Z2117,Z3320⟩,⟨Z522,(R (R Z1445 u96 96) u124 124),Z2330,Z3619⟩,⟨(R u18 (R u1 Z833 1) 18),Z1763,(R u123 Z2628 123),Z3829⟩,⟨Z1043,(R u98 Z1943 98),Z2872,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3986,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1088 18),Z2015,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R u79 Z340 79),Z4103,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u18 Z1293 18),(R Z2194 u59 59),Z3439⟩,⟨Z567,(R u32 Z1502 32),(R Z2377 u109 109),Z3703⟩,⟨Z917,(R u34 Z1801 34),(R Z2697 u124 124),Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4010,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1154 u31 31) u55 55),Z2041,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u80 Z387 80),Z4123,(R u80 Z387 80),(R u80 Z387 80)⟩,(R (R Z1363 u31 31) u59 59),(R u60 Z2235 60),Z3524⟩,⟨(R u79 Z656 79),Z1546,(R u80 Z2474 80),Z3759⟩,⟨Z961,(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125),Z3904⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4034,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1192,Z2063,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z459,Z4143,Z459,Z459⟩,(R u60 Z1404 60),Z2278,Z3591⟩,⟨(R u80 (R u79 Z804 79) 80),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3803⟩,⟨(R u82 Z1009 82),(R u34 Z1906 34),Z2782,Z3926⟩⟩,⟨⟨⟨Z303,Z4056,Z303,Z303⟩,(R u57 Z1239 57),(R u34 Z2128 34),Z3328⟩,⟨Z541,Z1464,Z2336,Z3635⟩,⟨(R u82 (R u65 Z859 65) 82),Z1768,Z2636,Z3833⟩,⟨Z1052,Z1960,(R (R Z2881 u55 55) u64 64),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3996,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1100,Z2020,Z2965⟩,⟨⟨(R u79 Z344 79),Z4107,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1311,Z2205,Z3458⟩,⟨Z618,(R u32 Z1512 32),(R u63 Z2390 63),Z3718⟩,⟨Z934,(R u34 Z1813 34),Z2710,Z3882⟩⟩,⟨⟨⟨Z146,Z4018,Z146,Z146⟩,Z1161,Z2045,(R u60 Z3085 60)⟩,⟨⟨Z406,(R Z4127 u109 109),Z406,Z406⟩,(R u123 Z1371 123),Z2241,Z3539⟩,⟨Z678,(R Z1552 u96 96),Z2488,Z3764⟩,⟨Z967,Z1855,Z2756,Z3909⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4040 u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 Z1200 32),(R u57 Z2074 57),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z472,Z4151,Z472,Z472⟩,(R u32 Z1411 32),Z2287,Z3596⟩,⟨(R u80 (R u79 Z810 79) 80),(R u98 Z1739 98),Z2598,Z3810⟩,⟨Z1023,(R u34 Z1916 34),Z2793,Z3931⟩⟩,⟨⟨⟨Z316,Z4060,Z316,Z316⟩,(R u57 Z1248 57),(R u98 Z2151 98),Z3337⟩,⟨(R u79 Z545 79),(R (R Z1473 u31 31) u61 61),Z2342,Z3642⟩,⟨(R u18 Z890 18),Z1778,(R u60 Z2652 60),Z3841⟩,⟨Z1063,(R Z1984 u55 55),Z2898,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4000,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1113 82),Z2027,(R u57 Z2972 57)⟩,⟨⟨Z353,Z4113,Z353,Z353⟩,(R u82 Z1323 82),Z2223,Z3493⟩,⟨Z628,(R u32 Z1516 32),(R Z2404 u15 15),Z3733⟩,⟨Z938,(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨Z172,(R Z4024 u109 109),Z172,Z172⟩,(R (R Z1179 u95 95) u119 119),Z2052,(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4133,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u123 Z1387 123),Z2253,Z3561⟩,⟨(R Z695 u16 16),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z2539 u97 97) u121 121),Z3784⟩,⟨(R u18 Z981 18),Z1867,Z2763,Z3914⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4044,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1212,Z2094,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4157,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1423,(R Z2300 u61 61),Z3615⟩,⟨(R u80 Z818 80),Z1746,(R (R Z2619 u55 55) u59 59),Z3823⟩,⟨Z1032,(R u98 Z1932 98),Z2804,Z3935⟩⟩,⟨⟨⟨Z329,Z4081,Z329,Z329⟩,Z1262,(R u98 Z2160 98),Z3388⟩,⟨(R u79 Z550 79),Z1490,Z2349,Z3654⟩,⟨(R u82 Z903 82),Z1790,(R u60 Z2665 60),Z3860⟩,⟨Z1070,Z1997,(R (R Z2907 u119 119) u128 128),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),(R u57 Z2921 57)⟩,⟨⟨(R u79 Z334 79),Z4093,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1286 u121 121),Z2185,Z3427⟩,⟨(R u79 Z557 79),(R (R Z1499 u95 95) u125 125),Z2371,Z3688⟩,⟨(R u82 Z912 82),(R Z1796 u97 97),Z2692,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4007,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1132,Z2034,(R (R Z3012 u121 121) u124 124)⟩,⟨⟨(R Z377 u16 16),Z4118,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1341,Z2230,Z3505⟩,⟨(R u79 Z647 79),Z1535,(R (R Z2459 u16 16) u64 64),Z3752⟩,⟨Z950,(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),Z3900⟩⟩,⟨⟨⟨Z194,Z4029,Z194,Z194⟩,(R u32 Z1187 32),Z2057,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4140,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1400 32),Z2267,Z3577⟩,⟨(R u80 (R u79 Z752 79) 80),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨(R u82 Z1000 82),(R (R Z1900 u97 97) u109 109),Z2778,Z3922⟩⟩,⟨⟨⟨Z262,Z4053,Z262,Z262⟩,(R Z1229 u96 96),(R u34 Z2119 34),Z3324⟩,⟨(R Z533 u15 15),(R (R Z1446 u96 96) u124 124),Z2331,Z3620⟩,⟨(R u18 (R u1 Z836 1) 18),Z1764,(R u123 Z2629 123),Z3830⟩,⟨Z1044,(R u98 Z1948 98),Z2875,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3993,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1089 18),Z2016,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R u79 Z341 79),(R Z4104 u109 109),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u18 Z1299 18),(R Z2195 u59 59),Z3451⟩,⟨(R Z588 u16 16),(R u32 Z1503 32),(R Z2380 u109 109),Z3704⟩,⟨Z922,(R u34 Z1802 34),(R Z2699 u124 124),Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4015,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1155 u31 31) u55 55),Z2042,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u80 Z388 80),(R Z4124 u109 109),(R u80 Z388 80),(R u80 Z388 80)⟩,(R (R Z1364 u31 31) u59 59),Z2236,Z3528⟩,⟨(R u79 Z658 79),(R Z1547 u96 96),(R u80 Z2476 80),Z3760⟩,⟨Z962,Z1850,(R (R Z2752 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4036,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1196 32),Z2064,Z3223⟩,⟨⟨Z460,Z4144,Z460,Z460⟩,(R u32 Z1406 32),Z2280,Z3593⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),Z3805⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),Z2783,Z3928⟩⟩,⟨⟨⟨Z306,Z4057,Z306,Z306⟩,Z1241,(R u34 Z2132 34),Z3331⟩,⟨Z542,(R (R Z1469 u31 31) u61 61),Z2338,Z3637⟩,⟨(R u82 (R u65 Z862 65) 82),Z1769,(R u123 Z2640 123),Z3835⟩,⟨Z1053,(R Z1979 u55 55),(R (R Z2883 u55 55) u64 64),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3997 u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1103 82),Z2021,(R u60 (R u57 Z2966 57) 60)⟩,⟨⟨Z345,Z4108,Z345,Z345⟩,(R u82 Z1316 82),Z2211,Z3488⟩,⟨Z625,(R u32 Z1513 32),(R u63 Z2394 63),Z3719⟩,⟨Z935,(R u34 Z1814 34),(R (R Z2721 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨Z158,Z4020,Z158,Z158⟩,Z1167,Z2046,(R u60 Z3087 60)⟩,⟨⟨(R u1 Z417 1),(R Z4128 u109 109),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1381,(R u60 Z2242 60),Z3540⟩,⟨Z680,(R u32 Z1617 32),(R u57 Z2499 57),Z3765⟩,⟨Z970,Z1860,Z2757,Z3911⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4041,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1202 32),(R u57 Z2076 57),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z488,Z4152,Z488,Z488⟩,(R u60 (R u32 Z1412 32) 60),Z2289,Z3602⟩,⟨(R u80 (R u79 Z812 79) 80),(R u98 Z1740 98),Z2604,Z3813⟩,⟨Z1025,(R u34 Z1917 34),Z2794,Z3932⟩⟩,⟨⟨⟨Z319,Z4061,Z319,Z319⟩,(R u57 Z1251 57),(R u98 Z2152 98),Z3339⟩,⟨Z546,Z1478,Z2343,Z3644⟩,⟨(R u18 (R Z900 u2 2) 18),Z1779,(R u60 Z2655 60),Z3854⟩,⟨Z1064,Z1985,Z2901,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4002,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1115 82),Z2028,(R u60 Z2977 60)⟩,⟨⟨Z369,(R Z4114 u109 109),Z369,Z369⟩,(R u82 Z1325 82),Z2224,Z3495⟩,⟨Z637,Z1525,Z2435,Z3735⟩,⟨Z940,(R u98 Z1827 98),Z2732,Z3895⟩⟩,⟨⟨⟨Z173,Z4025,Z173,Z173⟩,(R (R Z1180 u95 95) u119 119),Z2053,(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4134,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1388 u95 95),Z2254,Z3564⟩,⟨(R u80 Z700 80),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2541,Z3787⟩,⟨(R u18 Z983 18),Z1868,Z2767,Z3917⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4045,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1214,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3317⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,Z1428,(R Z2301 u61 61),Z3616⟩,⟨(R u80 Z821 80),Z1751,(R (R Z2620 u55 55) u59 59),Z3826⟩,⟨Z1037,(R u98 Z1936 98),Z2805,Z3936⟩⟩,⟨⟨⟨Z330,(R Z4083 u109 109),Z330,Z330⟩,Z1264,(R u98 Z2161 98),Z3392⟩,⟨(R u79 Z551 79),(R Z1494 u95 95),Z2367,Z3680⟩,⟨(R u82 Z906 82),Z1791,Z2670,Z3861⟩,⟨Z1071,(R (R Z2005 u111 111) u119 119),(R (R Z2909 u119 119) u128 128),Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
