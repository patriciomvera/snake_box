import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2499601 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117660227125306) (lf 90119) (lf 90119)) (lf 11342766217) (lf 12322848423588720590862) (lf 68727329366077)) (node (lf 5301739535) (lf 401449) (lf 12617996333166656897046) (lf 3359035)) (node (lf 100615582834823) (lf 846779546229620890) (lf 53332555800657) (lf 3211625)) (node (lf 6509830173) (lf 127008023109831) (lf 129758144512170) (lf 100065759117336))) (node (node (node (lf 4764917767) (lf 16912449603) (lf 4764917767) (lf 4764917767)) (lf 10994736881380184383498) (lf 6510223437) (lf 3227907)) (node (lf 82209907429036952849072140) (lf 11289668611578937106450) (lf 66526963769429) (lf 3227973)) (node (lf 84122707067016) (lf 139100906021045) (lf 128658163130530) (lf 3506545)) (node (lf 123156108116120) (lf 13490512009) (lf 130307900154029) (lf 10469531676))) (node (node (node (lf 110511187435657) (lf 123159932829786) (lf 110511187435657) (lf 110511187435657)) (lf 11879686315) (lf 6107603027) (lf 3244315)) (node (lf 10134659219) (lf 3691405351) (lf 14698561738) (lf 3342673)) (node (lf 120407060603027) (lf 4094042145) (lf 128108608413863) (lf 3449251)) (node (lf 1876149) (lf 129206509478091) (lf 203417436569682) (lf 14631067738))) (node (node (node (lf 13624270987) (lf 136354877866086) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417102) (lf 6241820755) (lf 3162411)) (node (lf 954862087519248530) (lf 991273) (lf 53332555702301) (lf 3342685)) (node (lf 846764701413228692) (lf 1630279) (lf 136904835670185) (lf 95667175669776)) (node (lf 127005875364007) (lf 6241787981) (lf 1135043461982748852) (lf 128654538260526)))) (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 15637749897) (lf 114363102478534) (lf 1711436585662906428)) (node (lf 3154239495) (lf 97318457409704) (lf 14430126278) (lf 3506491)) (node (lf 118209782145159) (lf 4094124061) (lf 12986944728738600517664) (lf 3391851)) (node (lf 270353) (lf 963883583378350214) (lf 129207784521898) (lf 117657945423896))) (node (node (node (lf 13355786375) (lf 15369617486) (lf 13355786375) (lf 13355786375)) (lf 129204361715851) (lf 123709085573325) (lf 3350935)) (node (lf 6493974569610265067656) (lf 1482805) (lf 66526963769369) (lf 3162439)) (node (lf 1946378259) (lf 139100905971869) (lf 2007269) (lf 3424627)) (node (lf 1466531) (lf 1663051) (lf 1135037413527748780) (lf 123155772080156))) (node (node (node (lf 1812045835) (lf 136354072559706) (lf 1812045835) (lf 1812045835)) (lf 12685025453) (lf 6107586579) (lf 3473695)) (node (lf 10403111059) (lf 1396146124410372118) (lf 120410617757850) (lf 3359063)) (node (lf 120409073868947) (lf 614467) (lf 127558852591782) (lf 3391869)) (node (lf 56628003282983) (lf 129206375243915) (lf 2007157) (lf 15704809578))) (node (node (node (lf 7453250302387237781643) (lf 138555109113976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11745452199) (lf 7852499029) (lf 3326251)) (node (lf 3691192343) (lf 33539064487979) (lf 105181121531399715324264476) (lf 3440993)) (node (lf 2214813719) (lf 56630687948871) (lf 59930565173323) (lf 113259361976336)) (node (lf 8486285992611741450374) (lf 15906480331) (lf 66528306077785) (lf 12214362166)))) (node (node (node (node (lf 1335443) (lf 13825065027) (lf 1335443) (lf 1335443)) (lf 58827026571307) (lf 113813011087502) (lf 16980541628)) (node (lf 81605370723237347941498886) (lf 1466419) (lf 118211594469526) (lf 3375425)) (node (lf 963870386017198214) (lf 68723570860061) (lf 1843360) (lf 3244397)) (node (lf 6509830173) (lf 5436416071) (lf 7315742765) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 138552290541646) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 123709085573265) (lf 3514795)) (node (lf 7674638256168252850312) (lf 958517) (lf 51133398278171) (lf 3162443)) (node (lf 50031738724379) (lf 1135011022429913244) (lf 57731273252903) (lf 3178869)) (node (lf 1384611) (lf 58829979639883) (lf 202317388120144) (lf 136349911810076))) (node (node (node (lf 2885902347) (lf 128657893703776) (lf 2885902347) (lf 2885902347)) (lf 15906218125) (lf 120410819158163) (lf 3195173)) (node (lf 14161240211) (lf 450601) (lf 53332555816989) (lf 3539287)) (node (lf 981886983818403978) (lf 1459212463857270850) (lf 7047274569) (lf 3408255)) (node (lf 56628540137479) (lf 129207314768011) (lf 8389566549) (lf 102266258800686))) (node (node (lf 112710479126669) (lf 3288719405) (lf 134154714497172) (lf 3506479)) (node (lf 47832446984211) (lf 11584825526706189451290) (lf 794719) (lf 3539297)) (node (lf 6375563279) (lf 98530627489893313900199942) (lf 1630362445917470794) (lf 15369109520)) (node (lf 3288670247) (lf 15906480269) (lf 16712106216) (lf 123157516910646)))) (node (node (node (node (lf 1543626759) (lf 1876035) (lf 1543626759) (lf 1543626759)) (lf 58827026554891) (lf 53331750412361) (lf 3129438)) (node (lf 113811198713999) (lf 32439284424723) (lf 66526963769431) (lf 3522881)) (node (lf 84122774184073) (lf 8389107757) (lf 1859683) (lf 3375473)) (node (lf 123705863938201) (lf 7047094345) (lf 7315497005) (lf 10940022812))) (node (node (node (lf 84122371432583) (lf 126458199326806) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 941365585509941392) (lf 3244303)) (node (lf 5570224147) (lf 16443154611) (lf 12765570287955625000986) (lf 3359055)) (node (lf 6107127819) (lf 1499311) (lf 1612345848116068390) (lf 3342709)) (node (lf 1482921) (lf 99739700883462732043010058) (lf 1657384043480219696) (lf 12483584058))) (node (node (node (lf 10403029131) (lf 15705350250) (lf 10403029131) (lf 10403029131)) (lf 26941189349391) (lf 119860996235410) (lf 3326245)) (node (lf 117108257235091) (lf 8120623129) (lf 68725718605853) (lf 3490139)) (node (lf 86322065875085) (lf 1745101) (lf 8121032745) (lf 3539327)) (node (lf 127005338443943) (lf 1679437) (lf 13724936103172250435636) (lf 119858445107246))) (node (node (lf 1171471) (lf 3288719377) (lf 48934106488855) (lf 3424567)) (node (lf 47832446984199) (lf 1414162721943142426) (lf 6376054863) (lf 3359079)) (node (lf 1288081172219478030) (lf 127007486189767) (lf 130307900334283) (lf 138548129792016)) (node (lf 7046832169) (lf 44535523106831) (lf 2040040) (lf 136351656640566))))) (node (node (node (node (node (lf 548871) (lf 119859250413626) (lf 548871) (lf 548871)) (lf 15637749927) (lf 12322848423038629232654) (lf 68727329235005)) (node (lf 3154239499) (lf 401425) (lf 12617996333166656798742) (lf 3391803)) (node (lf 118207768879239) (lf 1548349) (lf 53332555800609) (lf 3309929)) (node (lf 2214797329) (lf 118211393151111) (lf 1062978719843958954) (lf 102264782405656))) (node (node (node (lf 4765048839) (lf 117661569302606) (lf 4765048839) (lf 4765048839)) (lf 129204361732267) (lf 6510223433) (lf 3260675)) (node (lf 82209907429036952849072136) (lf 102816485367955) (lf 53332287332377) (lf 3260741)) (node (lf 87971199107208) (lf 103916399599773) (lf 1876195) (lf 3539313)) (node (lf 123156108116112) (lf 15638077641) (lf 139104127393965) (lf 113260167282716))) (node (node (node (lf 900812294115631238) (lf 15369715802) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992683) (lf 6107619411) (lf 3359007)) (node (lf 10403094675) (lf 3691405335) (lf 120410617757850) (lf 3162451)) (node (lf 102814874558603) (lf 401441) (lf 127008828350631) (lf 3187075)) (node (lf 1026919682631073954) (lf 113813212455051) (lf 203417436569650) (lf 15033720928))) (node (node (node (lf 11476885643) (lf 138553901154406) (lf 11476885643) (lf 11476885643)) (lf 1360113478899384334) (lf 7852433491) (lf 3195179)) (node (lf 1237015) (lf 991257) (lf 68725987057693) (lf 3318163)) (node (lf 846764701413228684) (lf 47834058006599) (lf 1049465172316979368) (lf 100065222246416)) (node (lf 127005338427527) (lf 7315529805) (lf 1117027413064843444) (lf 136351119769646)))) (node (node (node (node (lf 1335431) (lf 128655343566906) (lf 1335431) (lf 1335431)) (lf 1044931881915957384) (lf 936862535504150670) (lf 1711436585126035516)) (node (lf 5301723143) (lf 97318457409680) (lf 118211594469526) (lf 3522875)) (node (lf 819738705199775878) (lf 8389107771) (lf 12986944728738600452128) (lf 3457387)) (node (lf 6509830161) (lf 1035941177416278150) (lf 1941613) (lf 119856968712216))) (node (node (node (lf 10134610055) (lf 126457662455886) (lf 10134610055) (lf 10134610055)) (lf 129205167022219) (lf 114912858316945) (lf 3416479)) (node (lf 7674566190327676371080) (lf 434227) (lf 103972048106303450790821912) (lf 3211591)) (node (lf 1946378251) (lf 139100905906333) (lf 1892455) (lf 3473779)) (node (lf 1859747) (lf 50033081294923) (lf 7315726417) (lf 15369207836))) (node (node (node (lf 1812062219) (lf 138553095848026) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 102157552558725185994768402) (lf 3490079)) (node (lf 12013723795) (lf 12282290327) (lf 53332555817045) (lf 3408215)) (node (lf 120409073868939) (lf 680003) (lf 127008761233574) (lf 3416479)) (node (lf 30239724199943) (lf 129207314800843) (lf 8389599349) (lf 16644333688))) (node (node (lf 86321394720907) (lf 11745452175) (lf 16443416787) (lf 3359023)) (node (lf 5838675991) (lf 33539064487963) (lf 6510338139) (lf 3473761)) (node (lf 2214813711) (lf 47834057990151) (lf 59930565173291) (lf 117657408552976)) (node (lf 8486322021408760414342) (lf 13758980237) (lf 8121131097) (lf 113261912113206)))) (node (node (node (node (lf 89070240874630) (lf 14362001475) (lf 89070240874630) (lf 89070240874630)) (lf 58827831877675) (lf 1712209) (lf 16980476092)) (node (lf 113809185431691) (lf 32439284441139) (lf 53332287348821) (lf 3408193)) (node (lf 963870385950048390) (lf 4094074909) (lf 15101198496) (lf 3309933)) (node (lf 53328528744465) (lf 5973286983) (lf 68726792478765) (lf 128653061865496))) (node (node (node (lf 13355901063) (lf 119861129461846) (lf 13355901063) (lf 13355901063)) (lf 3288703019) (lf 123709085556881) (lf 3547567)) (node (lf 1204243) (lf 7852236853) (lf 51133398212635) (lf 3195211)) (node (lf 3959644179) (lf 1135011022429847708) (lf 56631493189671) (lf 3228021)) (node (lf 1417379) (lf 50033081278475) (lf 202317388120112) (lf 138548935098396))) (node (node (node (lf 5033385995) (lf 136354475212896) (lf 5033385995) (lf 5033385995)) (lf 8707709976289488486540) (lf 120410953375891) (lf 3227941)) (node (lf 14161436819) (lf 450585) (lf 68725718605909) (lf 3211609)) (node (lf 981886983751221386) (lf 1679561) (lf 7047274537) (lf 3441023)) (node (lf 10846928735012546469894) (lf 981897982156300426) (lf 8389566517) (lf 11677491246))) (node (node (lf 918820095555379338) (lf 3288719405) (lf 1761367) (lf 3522863)) (node (lf 3691175943) (lf 1414163272303001642) (lf 6376087639) (lf 3162467)) (node (lf 1288081172622163990) (lf 98531217785703672605851654) (lf 1630362445917470762) (lf 126453501706256)) (node (lf 335911) (lf 1695823) (lf 16712106216) (lf 15369420854)))) (node (node (node (node (lf 2617368583) (lf 15435874371) (lf 2617368583) (lf 2617368583)) (lf 58827831861259) (lf 5436465225) (lf 3162371)) (node (lf 113811198697611) (lf 3959873587) (lf 53332287348761) (lf 3547567)) (node (lf 720660063086346376) (lf 8389107741) (lf 7181492323) (lf 3408241)) (node (lf 123705863938193) (lf 7047159881) (lf 13429788191944845393964) (lf 95667980976156))) (node (node (node (lf 92918464454791) (lf 128657222615126) (lf 92918464454791) (lf 92918464454791)) (lf 7315267629) (lf 1008921229187940496) (lf 3490065)) (node (lf 3422773267) (lf 16443220149) (lf 12765570287955624935450) (lf 3457359)) (node (lf 6107389979) (lf 12483739822) (lf 1612345298024710182) (lf 3252619)) (node (lf 1876137) (lf 99740291179273090748661770) (lf 7852548147) (lf 1335363))) (node (node (node (lf 13624254603) (lf 16644874360) (lf 13624254603) (lf 13624254603)) (lf 26941189316623) (lf 119861130453138) (lf 3162407)) (node (lf 117108525670547) (lf 434201) (lf 68725987057749) (lf 3539291)) (node (lf 103914386186381) (lf 1876173) (lf 13282196222757367775272) (lf 83572547584016)) (node (lf 100616656707719) (lf 5436448843) (lf 139104933028053) (lf 123156980039726))) (node (node (lf 1140973579) (lf 401455) (lf 47834326425623) (lf 3522871)) (node (lf 84023517546404981246148614) (lf 12685107371) (lf 778327) (lf 3424615)) (node (lf 1318945) (lf 113812943986823) (lf 130307900137643) (lf 85772107743256)) (node (lf 335881) (lf 43435743043599) (lf 16712106216) (lf 138550679928886))))) (node (node (node (node (node (lf 1161964988953346054) (lf 123157785346106) (lf 1161964988953346054) (lf 1161964988953346054)) (lf 11879653513) (lf 114912858300615) (lf 1711436585663037532)) (node (lf 5301723147) (lf 97318524526737) (lf 12617996332616565440534) (lf 3440955)) (node (lf 118209782161559) (lf 4094124085) (lf 53332287299617) (lf 3342697)) (node (lf 270361) (lf 127007486173319) (lf 129758144315562) (lf 10201096216))) (node (node (node (lf 10134560903) (lf 119860592590926) (lf 10134560903) (lf 10134560903)) (lf 102815948431499) (lf 6510223377) (lf 3293443)) (node (lf 79724190736521) (lf 819754100241744018) (lf 66526963769417) (lf 3293509)) (node (lf 87971199090824) (lf 139100906021037) (lf 1908965) (lf 3359091)) (node (lf 1368227) (lf 15638012041) (lf 1135037413930598604) (lf 117658213859356))) (node (node (node (lf 900812294652502150) (lf 126458467762266) (lf 900812294652502150) (lf 900812294652502150)) (lf 11611234445) (lf 50033618214931) (lf 3408159)) (node (lf 12013707411) (lf 3691307031) (lf 14698561690) (lf 3277139)) (node (lf 120407060603019) (lf 175925887369248) (lf 127558852821190) (lf 3219847)) (node (lf 1368103) (lf 129207314784459) (lf 203417436438578) (lf 1876131))) (node (node (node (lf 13624369291) (lf 136355146301546) (lf 13624369291) (lf 13624369291)) (lf 1360112928808026126) (lf 6241853525) (lf 3244331)) (node (lf 1677910035) (lf 11511308763640348606488) (lf 105180088500219139439820828) (lf 3375457)) (node (lf 846763051944411276) (lf 56630151028807) (lf 1117020815994978472) (lf 102264245534736)) (node (lf 127005875298439) (lf 7315628109) (lf 1135041811574325428) (lf 138550143057966)))) (node (node (node (node (lf 1204363) (lf 136351925076026) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 114363102478478) (lf 16980541676)) (node (lf 43433863536647) (lf 97318457376912) (lf 14430126230) (lf 3277117)) (node (lf 963853893275631750) (lf 33539064504349) (lf 12986944728738332016672) (lf 3539307)) (node (lf 794657) (lf 1035945575462789254) (lf 8389501035) (lf 123155503644696))) (node (node (node (lf 11208351879) (lf 128656685744206) (lf 11208351879) (lf 11208351879)) (lf 6862972516324592599178) (lf 123709085573321) (lf 3449251)) (node (lf 7674638247921714299016) (lf 7852171315) (lf 1794139) (lf 3293511)) (node (lf 3959660571) (lf 851282596235411612) (lf 57731273482311) (lf 3506547)) (node (lf 368681) (lf 58829174317131) (lf 7315726385) (lf 126454307012636))) (node (node (node (lf 2885804043) (lf 15369764960) (lf 2885804043) (lf 2885804043)) (lf 12684992653) (lf 120410953392339) (lf 3522847)) (node (lf 14161207443) (lf 100617260679318) (lf 53332555817037) (lf 3424599)) (node (lf 837755303000948874) (lf 811075) (lf 1908841) (lf 3359103)) (node (lf 56628540203047) (lf 120410416439435) (lf 8121131093) (lf 16912769148))) (node (node (lf 112709673787531) (lf 792729753094504590) (lf 14295916693) (lf 3408175)) (node (lf 3691175955) (lf 33539064422427) (lf 6510338135) (lf 3490145)) (node (lf 2214780943) (lf 56630151012359) (lf 59930564976683) (lf 119856431841296)) (node (lf 8486322024707295297670) (lf 15906513101) (lf 8121032793) (lf 117659958689846)))) (node (node (node (node (lf 1105927) (lf 14630469699) (lf 1105927) (lf 1105927)) (lf 32438747488267) (lf 53331750412365) (lf 139104597409980)) (node (lf 96216999387271) (lf 3691421747) (lf 66526426882133) (lf 3473729)) (node (lf 1253401) (lf 8389107765) (lf 15101198496) (lf 3342701)) (node (lf 6509830169) (lf 7047028807) (lf 8389501005) (lf 136349643374616))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 4094009387) (lf 123709085524113) (lf 3383707)) (node (lf 1812127763) (lf 12685058227) (lf 50033349713947) (lf 3244363)) (node (lf 6107127827) (lf 1532087) (lf 1612345848116297798) (lf 3277173)) (node (lf 1482915) (lf 58829174300683) (lf 202317387923504) (lf 11678277678))) (node (node (node (lf 5033517067) (lf 138553498501216) (lf 5033517067) (lf 5033517067)) (lf 1433647) (lf 119861130461395) (lf 3260709)) (node (lf 7748434236364146507923) (lf 991287) (lf 68725718605901) (lf 3359067)) (node (lf 1286173) (lf 1745097) (lf 66527500755017) (lf 3473791)) (node (lf 10847144907794660253702) (lf 1053955576194228362) (lf 68727597867093) (lf 113261375242286))) (node (node (lf 918828891648401546) (lf 3288719401) (lf 48934106587207) (lf 3277107)) (node (lf 5838659591) (lf 1414163272303001626) (lf 6376087631) (lf 3309923)) (node (lf 1288081172622163982) (lf 98531217821732469624815622) (lf 1630362445917274154) (lf 128652524994576)) (node (lf 7046766631) (lf 44535523139655) (lf 2040052) (lf 126456051843126)))) (node (node (node (node (lf 4764852231) (lf 15704342595) (lf 4764852231) (lf 4764852231)) (lf 10994520702001000833034) (lf 6510223439) (lf 3187075)) (node (lf 113811198697607) (lf 3691405331) (lf 66526426882121) (lf 3178821)) (node (lf 720660063086346376) (lf 95509714816837451367415836) (lf 1594332549051342914) (lf 3457393)) (node (lf 123705863905425) (lf 14027399367) (lf 139104127639757) (lf 100066027552796))) (node (node (node (lf 92919001325703) (lf 136353804124246) (lf 92919001325703) (lf 92919001325703)) (lf 4094009357) (lf 1728595) (lf 3211543)) (node (lf 5570256915) (lf 16443154581) (lf 12765570287405265141786) (lf 3490127)) (node (lf 85232590957988797898440714) (lf 499761) (lf 128108608643271) (lf 3375481)) (node (lf 1482925) (lf 99740291233316286277107722) (lf 7852417075) (lf 13825761358))) (node (node (node (lf 10403045515) (lf 16913309820) (lf 10403045515) (lf 10403045515)) (lf 25841409253391) (lf 1744981) (lf 3211559)) (node (lf 99516339658901) (lf 991285) (lf 53332555767837) (lf 3178845)) (node (lf 6936696433977169445004) (lf 1876181) (lf 136904835915977) (lf 85771570872336)) (node (lf 127005875314855) (lf 6241755211) (lf 139104933028021) (lf 15369355310))) (node (node (lf 1140973575) (lf 3288719377) (lf 12617996333166656897094) (lf 3211577)) (node (lf 100615582834835) (lf 12685107355) (lf 778319) (lf 3457383)) (node (lf 2214830105) (lf 127008023060679) (lf 129207851638955) (lf 10939990040)) (node (lf 860201) (lf 12322848423588720623686) (lf 2072701) (lf 12482797626))))) (node (node (node (node (node (lf 1138823) (lf 15369453626) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 114912858300559) (lf 1711436585663037500)) (node (lf 43433863536651) (lf 97318524493969) (lf 118211661586583) (lf 3473723)) (node (lf 118209782145171) (lf 4094124077) (lf 12986944728738600517712) (lf 3359083)) (node (lf 6509830169) (lf 127008023044231) (lf 1062978719843958954) (lf 113259898847256))) (node (node (node (lf 11208302727) (lf 123159127523406) (lf 11208302727) (lf 11208302727)) (lf 129205167038635) (lf 101553310987325458780586000) (lf 3326211)) (node (lf 114910844690577) (lf 837768498751226002) (lf 53332287234073) (lf 3342661)) (node (lf 1269787) (lf 139100906021021) (lf 1941733) (lf 3391859)) (node (lf 1400995) (lf 1044949476249747592) (lf 1067481769849749676) (lf 119857237147676))) (node (node (node (lf 1138699) (lf 128657491050586) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 5839151123) (lf 3440927)) (node (lf 14161191059) (lf 30239992635415) (lf 14698496154) (lf 3342675)) (node (lf 120409073885339) (lf 581699) (lf 127558852821158) (lf 3375485)) (node (lf 30239724216359) (lf 120410282221707) (lf 203416228479026) (lf 15436374118))) (node (node (node (lf 13624500363) (lf 138554169589866) (lf 13624500363) (lf 13624500363)) (lf 11879702699) (lf 7852466261) (lf 3309867)) (node (lf 1677910023) (lf 1531963) (lf 105181121517887267174711324) (lf 3408225)) (node (lf 846764701413179532) (lf 56630687899719) (lf 1925227) (lf 9664225296)) (node (lf 6715398561535624495238) (lf 14027432139) (lf 2039929) (lf 102266795671606)))) (node (node (node (node (lf 1335435) (lf 138550948364346) (lf 1335435) (lf 1335435)) (lf 32438747504683) (lf 114363102445710) (lf 139104597409980)) (node (lf 5301985295) (lf 97318323159184) (lf 14430027926) (lf 3350935)) (node (lf 963870386017198226) (lf 68723570860077) (lf 1843408) (lf 3178861)) (node (lf 2214830097) (lf 1646665) (lf 7315742797) (lf 15369175064))) (node (node (node (lf 13355835527) (lf 136353267253326) (lf 13355835527) (lf 13355835527)) (lf 8633859947400709554314) (lf 114912858284177) (lf 3482023)) (node (lf 7674638256168252850316) (lf 499765) (lf 51133398278219) (lf 3342663)) (node (lf 6107144219) (lf 1135011022429913260) (lf 57731273482279) (lf 3539315)) (node (lf 160532187676712) (lf 58829979623499) (lf 7315529777) (lf 128653330300956))) (node (node (node (lf 5033287691) (lf 126458870415456) (lf 5033287691) (lf 5033287691)) (lf 15906349229) (lf 118211795902611) (lf 3178789)) (node (lf 12013756563) (lf 450613) (lf 68725987057755) (lf 3490135)) (node (lf 981886983818403986) (lf 630857) (lf 8121032807) (lf 3383707)) (node (lf 56628003266567) (lf 129206509461643) (lf 8121131061) (lf 100067235512366))) (node (node (lf 95118293082253) (lf 1450033) (lf 16443416725) (lf 3457327)) (node (lf 5838659603) (lf 32439015923739) (lf 6510338127) (lf 3514795)) (node (lf 1812127759) (lf 56630687883271) (lf 58830516477995) (lf 123154966773776)) (node (lf 1384489) (lf 14027432077) (lf 1693419988130267224) (lf 119858981978166)))) (node (node (node (node (lf 1543577607) (lf 15033172035) (lf 1543577607) (lf 1543577607)) (lf 58827831894059) (lf 5436465229) (lf 139104597409980)) (node (lf 113809185431687) (lf 3959857203) (lf 53332287348809) (lf 3506497)) (node (lf 5972893719) (lf 4094009373) (lf 15101198496) (lf 3285391)) (node (lf 88521223381137) (lf 5973352521) (lf 8389500973) (lf 138548666662936))) (node (node (node (lf 7305658333200028598407) (lf 15369683030) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234859) (lf 1008921229322191048) (lf 3211535)) (node (lf 3422740499) (lf 12148170901) (lf 12765570287955625001034) (lf 3342667)) (node (lf 3959644171) (lf 1532079) (lf 1612345848116297766) (lf 3309941)) (node (lf 1417385) (lf 58829979607051) (lf 202317119488048) (lf 12215148598))) (node (node (node (lf 9597722763) (lf 15436914790) (lf 9597722763) (lf 9597722763)) (lf 26941189349415) (lf 117661972979858) (lf 3309861)) (node (lf 86321931657363) (lf 8120623145) (lf 51133398229021) (lf 3391835)) (node (lf 103914654638235) (lf 1876169) (lf 8121032777) (lf 3506559)) (node (lf 10847144912192706764806) (lf 1053962173263995018) (lf 68727597867061) (lf 117659421818926))) (node (node (lf 918828892453707914) (lf 3288719401) (lf 48934106587159) (lf 3309875)) (node (lf 5838921751) (lf 1414163272302936090) (lf 778331) (lf 3342691)) (node (lf 1288081172622131214) (lf 118211393167559) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 401449) (lf 44535523139599) (lf 16712106216) (lf 128655075131446)))) (node (node (node (node (lf 2617434119) (lf 16643981379) (lf 2617434119) (lf 2617434119)) (lf 10994736874783114616842) (lf 5436465169) (lf 3195139)) (node (lf 783705509597364358) (lf 3959840787) (lf 66526426882073) (lf 3195205)) (node (lf 87971199107220) (lf 103916399665309) (lf 126459139874978) (lf 3482023)) (node (lf 88521156264080) (lf 15638012103) (lf 139104127639725) (lf 102265050841116))) (node (node (node (lf 92919001391241) (lf 138552827412566) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 5839167571) (lf 3277079)) (node (lf 5570453523) (lf 1499191) (lf 120410684874907) (lf 3539279)) (node (lf 102814874558611) (lf 499745) (lf 128108608643239) (lf 3424633)) (node (lf 1876141) (lf 120410416455883) (lf 6644457523) (lf 14362632278))) (node (node (node (lf 11476787339) (lf 128658296356966) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417126) (lf 5973385299) (lf 3309863)) (node (lf 117108525703317) (lf 335897) (lf 68725987057741) (lf 3244381)) (node (lf 720662262378037388) (lf 125358554317000) (lf 136904835915945) (lf 10939924496)) (node (lf 127004935774343) (lf 7315497035) (lf 136905641074869) (lf 126455514972206))) (node (node (lf 3154255887) (lf 401453) (lf 103366625961301253300994070) (lf 3309881)) (node (lf 118207768879251) (lf 12550758555) (lf 1843297) (lf 3178857)) (node (lf 270365) (lf 118210990497927) (lf 129758144512202) (lf 95667712540696)) (node (lf 11879653543) (lf 12322848423588720623630) (lf 68727329366109) (lf 113262180548666))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ae141827b0ec1 0x21b620e84ef07f9 0x21be1a3834d0a69 0x1032438c4130819) (w 0x16da439c411073a 0x1fc130487590d6 0x190e3a7864290ef 0x153c42948798d22)) (q (w 0x12a43c8487b909e 0x21fe3a7869090fb 0x5ca43cc8790689 0x13ac0c688818276) (w 0x1032441c849101a 0x221e04c88858856 0x213a34cc6330d31 0x1cfa43ec86110fa))) (q (q (w 0x4ec40248898e82 0x22363a7866a9117 0x1ba639f87410dd1 0x63439fc4f10a19) (w 0x22462a785ee911f 0x224e422813b1011 0x5dc44ac6430dc9 0x18d43a68618912f)) (q (w 0x226e3a786e49133 0x1b9444ec74f0e99 0x1434450c619113f 0x1a063a786809147) (w 0x1bf2452c4250ee5 0x22a629d88a78c5e 0x227630c889d0e79 0x1302335c87f0cd5)))) (q (q (q (w 0x80c2b248ab8796 0x22be015840e915b 0x1d34458c74f0e31 0x10ac217835e9167) (w 0x22de319864c916b 0x194c45cc73b0e21 0x22e435048bb8b36 0x18ea45cc3510b36)) (q (w 0x73412f463b8dde 0x22fe4468718917b 0x1d62460c7570c31 0x193632686190c66) (w 0x230e337871f0c91 0x64e21281930a19 0x5d2462c103091d 0x23260c688c78276))) (q (q (w 0x210243ac54f10e9 0x982465c4f109ee 0x6243b748cd842e 0x126445148cf831a) (w 0x23464008805101a 0x1434469c5ed0b6d 0x123a46ac6e50e32 0x22c437c48d7873a)) (q (w 0x22c646181748df3 0x23660c380e902ed 0x1a8246dc6810d21 0x13941a886df0e76) (w 0x7860f0854691bb 0x1b9e3a4874b0dcd 0x1bb246fc7bf0025 0x238e34b88e18dde))))) (q (q (q (q (w 0x1af2472c71f0d75 0x239e33886bd8dde 0x142a316c62d0cf1 0x1d2c3494679912a) (w 0x4a474c3450e92 0x1b52475c141028a 0x23be37288ed8e9e 0x1914478c74b0d05)) (q (w 0x2014193885491e7 0x1ee4475880291eb 0x1f063e0801291d7 0x23ac0a3813f0286) (w 0x23de476874691d7 0x4a3e6c7cd0025 0x1ee400948f98f86 0xd4431486a68f73))) (q (q (w 0xe0420448fb8cb2 0x1d4e3a9861891fb 0xd1247fc3bf098d 0x18bc33748e391c6) (w 0x240e34a82631203 0x53e0a8800d029d 0x20fa0a8c42906bd 0x13ec411490589f6)) (q (w 0x1f14009490789fa 0x1832484c35f0f8b 0x1b32485c5270a52 0x191e32386cd8e82) (w 0x1d3c364490d8906 0x16dc31987228d93 0x1ede3db8012921f 0x19bc488c71f0ea9)))) (q (q (q (w 0x244e131866f8c32 0x20f248ac6330ce5 0x24663f6891785aa 0x1b9248dc29b0591) (w 0x1d2c3a4491d8d92 0x18c6318864a923f 0x192e3f882d510a5 0x6bc33e87450ca1)) (q (w 0x20dc3df81c29243 0x248e34e83508f7f 0x18a60d786290cb1 0x18ae31587270b89) (w 0x200232cc0cd0989 0x1232492c80509da 0x22ec0d7492788a6 0x24a614d82f49177))) (q (q (w 0x1ae2481c9030689 0x24ae37286b98e9e 0x1b2c496c74b0dad 0x24be1bb840e8d97) (w 0x1f5a498c8e50c91 0x18404f493389f6 0x20da49ac40f0812 0x13f43ea493789f6)) (q (w 0x13ec27b88329273 0x24f61e684c09277 0x1eca49fc4431089 0x1d324a0c30b0612) (w 0x21fe30c834510fe 0xc243d649438636 0xc6c3f249459012 0x13dc42449478f36)))))) (q (q (q (q (q (w 0x252e2a785389293 0x20f24a6c4fd105d 0x2484172494f89f6 0x25463da80129243) (w 0x20d23dec7bd0025 0x213a4a9c4fb09e2 0x146c428495589e2 0x21324acc4f112af)) (q (w 0x13c43e1495b89e2 0x1ea409788408f87 0x98c461817692bb 0x2586227848c92bf) (w 0xa9a0f4c1a503d1 0x4b43d649638572 0x1bbc3ab49659012 0x259e32681768eaf))) (q (q (w 0x17ce29285290be5 0x14824b4c62f0e39 0x1f8a4b5c0650b0a 0x21024b6c7d70932) (w 0x25be3d4885509b2 0x25c6121824f0b09 0x25ce29383ed0b51 0x25d61aa83590875)) (q (w 0x103a383c74f0e0d 0x85c17b4977870a 0x1d0439449798622 0xf5a342c6850e53) (w 0x1d3c392497b87ce 0x1d3e1c1840e8e4b 0x21124bec5cb0c11 0x1c624bfc7ef039a)))) (q (q (q (w 0x104c20749818e4a 0x26163a1861a9307 0x261e0d780050c9e 0x1c9a4c4c2110432) (w 0x85c13247278e96 0x263616a88649317 0xd124c7c31b0689 0x12335c2610cd6)) (q (w 0xe3230dc61d0c36 0x247c38d461d873a 0x264e019840e9323 0x10324cac5cb0b89) (w 0xd1230ec4110c3a 0x146c2bb499791b6 0x1a0c3a5866c9333 0xb4c16a87948cdb))) (q (q (w 0x236e46d82f68d07 0x266e40682170fc5 0x1a2a4cec2d50f9d 0x73429d46338c66) (w 0x6ac291851e8d17 0x18c03285888a3f 0x26861e58410933f 0x268e02f80610b11)) (q (w 0x2696212827d0b6d 0x209a317c62f0d29 0xf2c4d3c4f109fa 0x172430649a99196) (w 0x18be317871c9357 0x1e3238ec3030c21 0x13c43f849ad89e2 0x26c614d85c6935f))))) (q (q (q (q (w 0x122a3e1c7c30025 0x162c4d549b381fe 0x13c43ed49ab8b82 0x26de2e48610936b) (w 0x21424dcc1490989 0x1c7c38549bb89e2 0x184c15d860c8e17 0x1c263a58708937b)) (q (w 0x184a4dfc46b08ad 0x18cc17949c18b16 0x22fe45f82609387 0x1ac2361c7430d85) (w 0xee434e86b18e86 0x172c41849c586a2 0x27262ed8610938f 0x103a4e5c58d0c15))) (q (q (w 0xddc24749cd86f2 0x27462c685b4939f 0x104237dc7410df5 0x17420647418702) (w 0x2756064848c93a7 0x12424ebc1bd051d 0x6dc14549d98706 0x1014244428b851a)) (q (w 0x26ae4d58570851b 0x15344edc5c90be1 0x277e2a685f893bb 0x27862db86f90a71) (w 0x5424f1c3d10991 0x91c4b94151885a 0x9824f2c57f0b12 0x243c33949e79202)))) (q (q (q (w 0x1df63be80128ce7 0x18d631a87470c15 0xd4400289850d39 0xa4c14c89868d3b) (w 0x6c60d880128527 0xd7a487c0d108b1 0x23ec0d749858746 0x27a6181861291f7)) (q (w 0x27ae3ea84f90fad 0x27b63e782d30efd 0x1432471c8e30a11 0x19420849ef884a) (w 0x1c86377872093e3 0x10224f9c3c5098d 0x1fc3b149f58796 0x1f924fcc7cf13ef))) (q (q (w 0x3ac0b949fb8c22 0x150c28f49fd89f6 0x28063a5864493ff 0x1d42501c8a10a11) (w 0x186425b8a05925a 0x282627584cf140f 0x282e1d583b30d39 0x1832479c8f305ed)) (q (w 0x1941ea4a0d849e 0x10e2507c4c50982 0xd5428785110336 0xbbc2e34a1186b2) (w 0x18d436a4a138aee 0x121c2384635896e 0x28562c685708dab 0x285e241891d0a19))))))) (q (q (q (q (q (q (w 0x143236bca010dad 0x4b40b94895912a 0xd7c22683d29403 0x286e26784ba9433) (w 0x1cb24e9c06513a5 0x287636c85c10dde 0xeec313868f0d6d 0x16742bf4a1f800a)) (q (w 0x1bb2511c3c11443 0xa042d946ed8e42 0x1b8c32b81af0aa6 0xacc18c83510d4a) (w 0x1d1c302860b08ce 0x108c2d842b38e32 0x22540b947218aa2 0x289620e85b0912b))) (q (q (w 0x1432486c90d02e5 0x7fc0f44a278832 0x28a60c0879a83ff 0x1b3a515c1870efd) (w 0x120c3abc6190eae 0x28be3a88618945b 0x1f94518c3270f35 0x27ec519c4cf09a2)) (q (w 0x133c50149fb899e 0x1d243a58750946b 0x18143a5c6190e93 0x1a9e35383508ea3) (w 0x5ca51bc11f0efd 0x28e609381471452 0x1bf251dc7470c0d 0x153c29a86191222)))) (q (q (q (w 0x2446082877e8dfb 0x141a51ec4130a15 0x14d23a6c74d1136 0x1b3a37cc5b10df2) (w 0x1d2430546cf8dde 0x3dc51647498c32 0x28b631987589137 0x19ea51fc61905f2)) (q (w 0xcc246467b8d36 0xbc204469b8912 0xac208402f881a 0x27664ec83831483) (w 0xb22521c31105e9 0xe2c2444a458cf6 0xbc1c64a478d36 0x10742da4a498812))) (q (q (w 0x227644e88909497 0x143a526c0f702e5 0x22cc30c4a4f87da 0x29462a785349167) (w 0x151a529c55f0bf1 0xd4252ac55f03ba 0x264430246a18d42 0xd41c44a578b62)) (q (w 0x29662a685450a8e 0x152a52dc3850a95 0x103a456c545115a 0x3fc5154a5d805a) (w 0xbe23dac7b50026 0xf142604a5f8276 0x298e101856294c3 0x12ea532c19b0ec1))))) (q (q (q (q (w 0x299428b4a678276 0xd42532c413083e 0x13dc30c46a58d4a 0x29ae11d88b894d3) (w 0x1422374c6e90bdd 0x3fc3bf4a6d8302 0x1862537c4a9091a 0x28c43e8474d8e9a)) (q (w 0x1b62518c13b025e 0x28b430c46d98dde 0x1bf637e87de8ddf 0xf4a516c89d0fbd) (w 0x29c62c0857f00ce 0x2442377c6ef05e9 0x1f92488c99d05c6 0x29d62678a738c1a))) (q (q (w 0x133c534889f0a15 0x186450284b8913f 0x29a61b4886c940b 0x5d253bc3810911) (w 0xd842004a798102 0x38c38f848f0d76 0x20430c89670eaa 0xa9e0d482a68d77)) (q (w 0x7b20f3c1a503cd 0x14a42f141ed834a 0x179629485e48bc7 0xa92290c1ab0a41) (w 0x69c11642a58352 0x8be0d3822e845b 0x17820f5c1a503d5 0x149c2d345e18a52)))) (q (q (q (w 0x158e29285628b4f 0x16a22b2c5250ac9 0x149c2d245a98a4e 0x1c7e0d489628b4b) (w 0xef21bac34706e9 0xd241dd43bd8692 0xee61a483b88777 0xdca225c34b0895)) (q (w 0xd1c1b84373868e 0x236627888d886e3 0x22024b1c0ff12c1 0x13ac50d488189ee) (w 0x232627888c89437 0x25aa50fc349143d 0x13b450b496b8356 0x282e1a48a0a89db))) (q (q (w 0x225250bc4eb1469 0x13c444f489589e2 0x28d62788a38913f 0x12312c6250009) (w 0x187c00246278c4e 0x188631080048c3f 0x6ba002c6230009 0x19440d746238c9e)) (q (w 0x194632981ae8c9f 0x6ba329c655035d 0x1a7c1a841af8cae 0xd4635183508cab) (w 0x186232bc7590c31 0x1d0c37946198eaa 0x1a8e3a186a88d3f 0x198232dc7430cb5)))))) (q (q (q (q (q (w 0x1d1433146618e86 0x1aa63a286b28cc7 0x193a30fc7450c3d 0x1d1432a464f8e8a) (w 0x1ace39d87328cab 0x1942310c73b0c41 0x1cec35046518e76 0x1638b80048d43)) (q (w 0xd42329c7170ca5 0x1b8c35643518e2e 0x189637186248d5b 0x19a2352c6e30d49) (w 0x1a3c31346698d1e 0x6960d280128c4f 0x4a0dac1b50025 0x69c00941ab8356))) (q (q (w 0x6a60d48012834f 0x4a0d9c1b30025 0x1f1c009468f8f76 0x1bce3cc80128dc7) (w 0x4a38bc7cb0025 0x1d7c00947338f92 0x2e00581c28027 0x70a007c00f0385)) (q (w 0xd3428e40118022 0x147629185208387 0x25aa290c4fb1499 0x13ec44d473b80c6) (w 0x1d1649288d08e87 0x1d5624e84950d49 0x10223acc2cd0f9d 0x5bc201475f86c2)))) (q (q (q (w 0x1b3447284bd090a 0x28bc3a98619125a 0x1eee0988a428f33 0x247c2d9833d0c0d) (w 0x1f1e30c8a2f12d2 0x6a23e4c02703d1 0x23ea3e5c00f0016 0x2264348489b872e)) (q (w 0x249645985b491a3 0x29224b5c62f0b69 0x1841eb4a39877e 0x293620784091487) (w 0x1f8450a870b0c31 0x184412785a694f7 0x29fe43585b494fb 0x189a540c4130862))) (q (q (w 0x2a1607a8a8381de 0xc643144a8782ee 0x21ac4a383449513 0xdac1b1869c928f) (w 0xc2c31783449517 0x296628c8a58951b 0x144a547c6270ded 0x25ac1a24a918336)) (q (w 0x26464c8860692d7 0x2542363c6270d8d 0x2a4e00780110016 0xc4c18b82e1130d) (w 0xd1400c807b01de 0x18c4348817502e6 0x2a5643588c11132 0x1d2254bc21311f5))))) (q (q (q (q (w 0x24923a4c7e10b1a 0x21ac43f49258b1a 0x2a6e21e84c49533 0x27f42408a9d824e) (w 0x230431886cf01d6 0xf9c2604a9f82f6 0x2a8e32689fc9543 0x2a96460863102e5)) (q (w 0x1b2c2404aa781c6 0x110c24f80eb0972 0x1eec2de84b88d97 0x1d1c478892d0c12) (w 0x4c41888899145e 0x1eee19a87d08263 0x1dfa52bc58b14ad 0x2aae0cc8aa985c6))) (q (q (w 0x6743bf812f0d95 0xc243dd899c8d97 0x21ac36d8699068a 0x5ec365812f0972) (w 0x1b2e2218aab0f36 0x6743bf812f1545 0x267236dc17b0872 0x1ec50f499d866a)) (q (w 0x28040ba80ef01ea 0x1a4432188ed097a 0x1f444358309068a 0x10c43b0812f133a) (w 0x1b2c26b86db07e6 0x14440bd8aab0f36 0x1f8c22185670a1e 0x1b2e2c5857e89af)))) (q (q (q (w 0x2aa24cec46b0c21 0x143c21c8aa3833a 0x23a43044aad8a22 0x23a62e584d90636) (w 0x21fa553caa70919 0x11ac3088aaf8606 0x21ac47487e5154e 0x10c4288817b025e)) (q (w 0x2aac3cd4aa78a1e 0xd7c2888aad154e 0x135c3eb87e30fba 0x162412385a889af) (w 0xb8c51b4aa78afe 0xe0445649119222 0x23a4551886a946f 0x27a43f248e982f6))) (q (q (w 0x2a044748a990b16 0x2aac3cd86db0862 0x1b6e44c871902f6 0x1f7a474c0e3091d) (w 0x2ab42188875146e 0x143c20986db0fae 0x226438c851d0fba 0x135e26b87e30a22)) (q (w 0x1b6e1ff804b0979 0x1c0a558c5c90b81 0x29642f74ab38d4a 0x2a3c0e14a598b82) (w 0xcd407487ce951f 0x2ade0308950956b 0x1f4c26281271529 0xc6c54c4ab98ec2)))))))) (q (q (q (q (q (q (q (w 0x1ec5474a9982f6 0x5d42e080f501de 0x16e409385e902e6 0x1c944b484c710ea) (w 0x1a542b383cb0c86 0x162c1a285a70d22 0x18443068303049e 0x10f42358a990fca)) (q (w 0x1d8421c879b1572 0x1dfc0ce819910d6 0x1f741af87d3093e 0x25422dcc41302f6) (w 0x2a3e246869b0192 0x113426084c500ca 0x2aee3ee835f1573 0x1f4c0cc8a950f35))) (q (q (w 0x1dfa54ac76102f6 0x13140938a95153e 0x1e42084a958862 0x11f4093836102ea) (w 0x190c36484c7153f 0xd142d386910796 0x18443068303049e 0x5ec4358a990fca)) (q (w 0x10f4555879b0862 0x2ab454a846b152a 0x143c55d87d70b72 0x16e63ee835f0a22) (w 0x12fc4e9802f12a1 0x1f642dc87e2952b 0xcd43e744d789ae 0x5f455245b98fa2)))) (q (q (q (w 0x104c2894a9981d6 0x2aee27b87d8955b 0x25424f5cab913d5 0x24cc24589b30206) (w 0x1944f584051552 0x143c55d84c1098a 0x26cc22689329367 0x1f741af84d71576)) (q (w 0x165447d44d78fc6 0x247c30349b38b2e 0x2aa645985b093d7 0x1f4255ec58d0b61) (w 0x13640988aa5156a 0x6743cd877f025e 0x14440bd84391422 0x1f643ee835f0a1e))) (q (q (w 0x2ad62ed85f48263 0x135c55a81310fc9 0x1832098c7dd06be 0x2afe2ed8a7d94fa) (w 0x21ac560c9df0b6d 0xdca561c8990e32 0x2b0a562c6270d5e 0x4c428784310826)) (q (w 0x1eec4f6413189ae 0x1e6c3bf8a99025a 0x144421c8a11033a 0x1eee3ee835f0a1e) (w 0xea454cc127098d 0x2ae43dd87d69587 0x1eee3ee835f0262 0x22ac563c46b0be9))))) (q (q (q (q (w 0x2b2e2ed860c9593 0x2a042c5858d0fca 0x2b243f088990e32 0xd7c098850f0f76) (w 0x1302098c4d70fba 0x1eee21e84d78752 0x1b3435e848507fa 0x2a9a540c7531182)) (q (w 0x10f42464acd8796 0x2b462e485f4959f 0x1f741af8ab91265 0x12e2098c1311576) (w 0x29ca55dc12f09b2 0x178a539c5c90b96 0x287425b42bb8576 0x1ca44448a58943b))) (q (q (w 0x184a52cca2d0ea6 0x2a4a15dc60d0576 0x6444714a938fba 0x28ce519861291c7) (w 0x189a52cca7314b1 0x15d425e8051016a 0x1b6c3134ad38762 0x70c2e380b71416)) (q (w 0x1bd452c858b15a6 0x133426586a50d4e 0x141c1b4836306d6 0x1af4470847d0902) (w 0x1b34394892d0e12 0x10743a98a2f1182 0x1f5c22187d50fa6 0x281e1d88a068db7)))) (q (q (q (w 0x1b6e3f186db0fb5 0x21b452cc01d06e9 0xbda569c41d07fe 0x6bc3e883030466) (w 0x17242e789fb0c22 0x27ec25785c093f7 0x2b4c1d884b30386 0x195435286ab0dea)) (q (w 0x16d42a785590aae 0x132c26687d30b62 0x1ca432b8633083a 0x1c6446086bd0ea6) (w 0x11bc48849fb9132 0x27ec2c58a750576 0x1f6c23989118fc6 0x1d3236dc6db0faa))) (q (q (w 0x1f6c36d89fb883a 0x1b6e3ec87e50faa 0x1f8c24c891112d9 0x7431386ae9223) (w 0x2b4c224805114eb 0x15d425d886d07fe 0x1c2449683b1140e 0x107446086bd145e)) (q (w 0x11240258a7495ab 0x12ec43683ff15a6 0x5e253ac41d096e 0x282c04584010042) (w 0x70c2e08449096a 0x29d41d586a50dea 0x16c42f4854f15aa 0x128424c84a50fa6)))))) (q (q (q (q (q (w 0x1d4c3948657116e 0x230435e8a2f125a 0x2b4e20e88990e32 0x107456ac18d0a15) (w 0x1f5456bc8c111c2 0x2b6e28c85c695b3 0x1f643ea891115b1 0xffc0b5850a9223)) (q (w 0x24b435e88e10976 0x2b661d88a2f1182 0x2b7646088e115a9 0x1f943ed89110db5) (w 0x244650984bc8db7 0xffc1fe86ab14b1 0x2b7e25285010caa 0x2b862c585cb0ea1))) (q (q (w 0x2b8e2ac81f70b6d 0x1a9457182af035d 0x181430485970b2a 0x247c4b484a50942) (w 0x172c517861913f6 0x16343024ae5883a 0x2b962678ae495cf 0x9fc35282dd035d)) (q (w 0x16c42da85590aae 0x133430c8969083a 0xfcc36d4ae98996 0x1f8c57284ad09fe) (w 0x21ac46a46db8fa6 0x12a43cd877f032e 0x5ec285850d09a2 0x2bb621e848895d7)))) (q (q (q (w 0x1f7c0e1837d0b82 0x8ec2db854f0bd2 0x1a9438886f50b36 0x2bbe1c787d30d42) (w 0x21b425b836115d9 0x128420e8aef0756 0x1af456c87e312da 0x2b943a987290db2)) (q (w 0x226457586db0fa6 0x2b4c20e88c111c2 0x1f8c30c896913f6 0xaec2c58ae895a7) (w 0x238457586db06aa 0x2b4c20e88991182 0x1f4c3f18ae50fca 0x2b4e0f881ae8db7))) (q (q (w 0x123c24480cd08b1 0x2b961aa837d15b3 0x2ba6018810503cd 0xff2575c37d0a89) (w 0x231252cc3ff14b2 0x4142474aef870e 0xf841ee83fc95e3 0x13c00c862695e7)) (q (w 0x6ba57ac40107fa 0xd842a24af785c2 0x120c2238af495f3 0x1b84350836308fa) (w 0xf5257dc4e70dbe 0xb0c1504afd87d2 0x16d411c860695ff 0x170c15581af0b2e))))) (q (q (q (q (w 0x155c35286f50386 0x1ca42e58ae30bde 0x28bc48f87531112 0x17ba571c61912d2) (w 0x2b8a580c5b10bfe 0x16d2581c7d30ace 0x2c1e2c68b058686 0x18644b48b030fc2)) (q (w 0x137c26d8b010a9e 0x18644b487531112 0x107446088e10a1a 0x2c0e1f28b049603) (w 0x10743e9819115f6 0x25a435e87530d9a 0x2304470850d0c32 0x1f5c4b68b01083a))) (q (q (w 0x139a57dc6db0fc6 0x151236fc6a10dbe 0xd842a685c10a32 0x11a423e8a2d0bde) (w 0x1ca44448afb08c2 0x1f5c4b687530d9a 0x2fc2254afb8fc6 0x2a3a580c5c30b82)) (q (w 0x2c2626084c507a2 0x131c229814512a1 0x13c1de4b0b8982 0x2b8a586c40107fa) (w 0x10742868891160e 0x1f4c26f84db0b96 0x23843a988890fc6 0x2b8e30c89691182)))) (q (q (q (w 0x155c0c88b030dbd 0x1d4c44487d30bde 0x2384286861912d2 0x1ab452c48899182) (w 0xf7413f81af0a9e 0x15642ab81910dbe 0x29cc2c585b10b6a 0x1af43e988890b9e)) (q (w 0x1074286861912d2 0x2c12444c8c111c2 0x222422e82bb0b16 0x11cc3f1841d0a1a) (w 0x25a446088e115f6 0x1b6c57187e50c32 0x1ed40818a2a9113 0x25441be88c48f6b))) (q (q (w 0x1f741e283d106be 0xea45778b0a9457 0x11cc3e987df15be 0x2b8e254877f0942) (w 0x2314577c45312a1 0x2c2a581c3d11612 0xd842478b030206 0x2b8c28d87e1161a)) (q (w 0x1f4c35086b50a02 0x12a43bf84a50942 0x138c3cd84df0fb2 0x230439486bd1602) (w 0x172c49186c30ea6 0x129423987d309be 0x41ba4ae38942 0x1aac35a83bd161a))))))) (q (q (q (q (q (q (w 0x129432a86a115be 0x2c2a350c5010942 0x2bcc3cd8361118a 0x114c51586a109c2) (w 0x11cc3e985671612 0x1f7c55c84a90efe 0x38c0b946a18fb2 0x171c2b78a3e9457)) (q (w 0x1f445528af5053e 0xd841c389510296 0x114c0938a2b091e 0xea426084c7087a) (w 0x11cc3e986a715be 0x140428184a1094a 0x1d4c3948657116e 0x15be3ef88c10d7a))) (q (q (w 0x198c0d782970439 0x1ab402682330b8a 0x10f42f485590d56 0x16d41ff8a590aea) (w 0xf941ee8a0f0b62 0x1a843f0856f07b2 0x1404252847307e6 0x28bc38487530e52)) (q (w 0x18644b488c10d7a 0x1f6457d87e31112 0xf94535456f8db6 0x153c331c5b10b6e) (w 0x1f8c3e985670d43 0x29ae1b0848e94b3 0x2b7e1f283dd0ae1 0x16c42db859115a5)))) (q (q (q (w 0x2c042e785e90a6e 0x2b7c35289230d86 0x15bc52c87e10a36 0x1bec394870912d2) (w 0x2b8c3a98a2f0c32 0x1b6c57d84730fa6 0x222428084a1094a 0x18a4382456f8fc6)) (q (w 0x2c0405f86c68d87 0x17a40e885c10b86 0x1f3c29a853b008e 0x1a6c082836112a2) (w 0x1f4c537848d0912 0x12a43bf84a10932 0xd7c2a68aea817f 0x15fc2c5859d0b62))) (q (q (w 0xd8426b886c8d8f 0x15bc56b44d78912 0x1b6e1e884c68adf 0xe7c2a347058296) (w 0xbf430948898a96 0x238e18488e294b3 0x51c3cd84e314d9 0x2b4e1c3848e94db)) (q (w 0x5ca571c37f06bd 0x3fc4a84afb8cf2 0x34422b4b018206 0xf145308b05898e) (w 0xc2c43f4b0786b2 0x2c3e07a8a0a9613 0x1822588c36908f9 0x4d45874b138bd6))))) (q (q (q (q (w 0x2c3e25c8485096e 0x1d843cd818f128d 0xb844d9418f9546 0x182c30485d70baa) (w 0x63e555818e8bab 0x175e20b85950b61 0x195c34c818f0a21 0x63e3f1856f0fb6)) (q (w 0x251e1aa839d15b1 0x1712551c0e3159d 0x2c562628aab887a 0xaea58bc3a9098d) (w 0xaea58cc3ed06b2 0x1f6c0c78b1b949e 0x1f6c09883590ade 0x25a453f4b1d8ade))) (q (q (w 0x143c20984350c32 0x1f6c0c782bb0b16 0x63e58e83550ade 0x3406883d5098d) (w 0x16da1eaca0f08ae 0x2a8c25c456f8506 0x2c762ae85f894ff 0x2c7e3288665043d)) (q (w 0x248a450c8a10a15 0xda41ee8b0d0d62 0x119420e8a69092e 0x2c8e14f85c49643) (w 0x137c559cab30ab5 0x14340fc839b09b6 0x23842d885b50a16 0x2c9630c88c112d2)))) (q (q (q (w 0xc4428586e70c15 0xea44d546e789c6 0x26ae26284c7087a 0x1f3a593c41d0a15) (w 0x25442e381e5053a 0x186c0e180b3088e 0x1f5c1b189230d3e 0x21422e8ab90a96)) (q (w 0xffc1af8361003a 0xea41e283d110da 0x16c42eb858b0afe 0x1f742fc854d0aba) (w 0x107429585670fa6 0x28d414f87d09653 0x186c22380ef0b8e 0x74042845d1246))) (q (q (w 0x21b41ff835f06c6 0x12241d483c50fae 0x1f4c3ee84c1098a 0x17fc56a4a35883a) (w 0x175c51a843d0b82 0x15342ae853d0b62 0x23943a98729031e 0x2384318861912d2)) (q (w 0x17e428c841d1182 0x1ca43f2818f1652 0x18644b488e50ea6 0x3bc2424a358fb6) (w 0x2c842854b29888e 0x2a04200816d0a1a 0x1864472856706d2 0x2a0620e88c111c2)))))) (q (q (q (q (q (w 0x248c2e2829d0c35 0x42425185ff0f9e 0x1ed44a8850d0a16 0x123c3bf843d08a6) (w 0xd940428b030912 0x21b41ff836106da 0x162c2bf83a907a2 0x17e42a685b10bae)) (q (w 0x1f5c20e87e50fa6 0x28d43ef851f1502 0x1ca4472896911c2 0x1f4c3a986191182) (w 0x28d63ec87db031e 0x1684590c0630459 0x1512595c57f0b12 0x15745754b2d8aba))) (q (q (w 0x2cbe0848ad295d7 0x25441be84530911 0x1f741e283d106be 0x2c8617f8b209663) (w 0xd7a599c12d05ed 0x130259ac3c5163a 0x1f7459a8b05960a 0x15740188548966b)) (q (w 0x2cc41af8ad3070e 0x1702598c7dd078a 0x1b1c59bc51915a2 0x2cd426b843d1662) (w 0x1b1e20e8ab50fba 0x25c62cf89710c25 0x119424b89df0cc5 0x17f43e9850b0a1a)))) (q (q (q (w 0x23944b486c69663 0x63c3a986190e52 0x2cd62ce835e8d8f 0x15342968ab10be1) (w 0x143428584a30cc6 0x123c3bf843d0f6a 0xd841b28b030912 0x1f4c1d483d107fa)) (q (w 0x1622296c41d0ace 0x2c0e26389711642 0x1f4c54087d70a5a 0x23943a987290bfa) (w 0x2304470861912d2 0x1f7c28f818f0fb2 0x28d43ec87db0d8e 0x1f4c0c68b248a5b))) (q (q (w 0x1222363c52b0bce 0x7e45594a3595de 0x7e62d885b50736 0x63c3f2841d0d8d) (w 0x114c0a084c49503 0x2c2c1e389511567 0x1f942c68a8095df 0x2c8618583449503)) (q (w 0x283a540ca810fc1 0xa5c2e14b2588d6 0x19a4314821d0ba6 0x136c2e886049673) (w 0x8cc2a98b390d4e 0x1c842b985b10b6a 0x10742c683b5075a 0x1c6428d87d314f6))))) (q (q (q (q (w 0x1d4c39488990e8e 0x1f7c3f08a2f0e12 0x14b43ed87e51502 0x2ce64ef85349503) (w 0x277429a4b3b86d2 0x123c21e83610b82 0x49c55280e3091a 0x63c59d87d71356)) (q (w 0x1c243a987290df6 0x1f7c0c6851b145e 0x1f4423c8a009677 0x2a4c1d4832510da) (w 0x1b7c2ed85dd160a 0x162c2c7860d0c26 0x1f4c2a6855f0b62 0x119420e87d90bfa))) (q (q (w 0x1f842fc87d7092e 0x18c438c87db031e 0x143428588c10d7a 0x22643728a81083a) (w 0x1f4259ec7db0a5a 0xcac192879b1666 0xc0c2e08a930ad6 0x183430985c90bba)) (q (w 0x15342af85b10b16 0x2cf426b843d0bf2 0x230435e88990e32 0x28bc47887530e52) (w 0x14b43f08a81083a 0x6340c787db0fb2 0x1f843ed8b3b0fb6 0x135e3ec8a810a5a)))) (q (q (q (w 0x130426283c7151d 0x15ae14f89868a5b 0x197a540c2910599 0x288259dc1d30c4a) (w 0xc843084b3d878a 0x15342d84b3f8bba 0x27cc2ce8a589683 0x2d161d185f89687)) (q (w 0xc6c4a185af0c15 0x2d1e0bd88990e8e 0x2d2631186610439 0x2c125a0c58d1681) (w 0x10cc1f387610d76 0x104c288817b06b2 0x1aee26b87d90a1e 0x2d2e3a987290b81))) (q (q (w 0x143c35d8b450261 0x151226bc4d7031e 0x133c56b46bb8a9a 0x2d3626b87db0fca) (w 0x184a53fca7f02e5 0x2a4a5a7c59f0656 0x17d45a8c5dd14a6 0x2b74268879b169e)) (q (w 0x2d3420e818f09ae 0x277c2d84b538fb6 0x87c17b4b558b16 0x1c3c1d984b30cc2) (w 0x16c41b2859b10da 0x9fc2fc854d0cc6 0x132c26687d3068a 0xfc0914663883a))))))))) (q (q (q (q (q (q (q (q (w 0xc0c0c6866296af 0x2d5451986130fa2 0x17f43ed8567083a 0x1c643488b4d031e) (w 0x23c446086bd1132 0x2d4c3ef84d7145e 0x4c2331c7db15ae 0x2bd256bc35506b2)) (q (w 0x1a941b18485016e 0x2cea5a9c6f50dee 0x7c400f82c70766 0x121429c83fd016e) (w 0x17145a981c306d2 0x16dc2d885ff0b82 0x134c26c879b14ca 0x7c62eb84430fa6))) (q (q (w 0x145c5328b470f35 0x1c642c583ed0b62 0xfd458745179132 0xfd622184b70836) (w 0xd8c24280190801 0x9fc31189b30c36 0xfd42db85b10502 0x171c2e885d30176)) (q (w 0x1f4c2bf85190b82 0x12dc1d484b900a6 0x2c7409885170886 0x1bec39481f10db2) (w 0x230435e86cf0ea6 0x17e42a688990e32 0x159c331818f0fca 0x106c50543f589ae)))) (q (q (q (w 0x1b2c30285b10ba2 0x121429c80b5003e 0xfd43ef851f06d2 0x7c425c84b70752) (w 0x1b3c36c86fb0e52 0x1d4c38c87470d7a 0x17e42a688991182 0x1f94331818f0ace)) (q (w 0x143a0f8c4d70886 0x2a342db43f587ce 0xfd429e857e8a2f 0x2b641cf8131149e) (w 0x2b5c2fc84d7095a 0x198c0c781f10fae 0x158c0dc85e48d97 0xe7c3658a658bea))) (q (q (w 0x7c43eb85f915b2 0x2b5c0c784d7095a 0x14642c041f18cc6 0x17245a885c10486) (w 0x4c42ce86130c1a 0x167c28c8a708d97 0x17c42e48b510b82 0x1ca436583530aba)) (q (w 0x198c25683f30ea6 0x135c22181f1031e 0x2a362ee85f48d97 0x167c09885611525) (w 0xb1c3ac4b0f8b3a 0x38c2e485c50522 0x2a34587860d038a 0x17e42a685390886))))) (q (q (q (q (w 0x1b3c37d8729090a 0x1f7c1b488c10ea6 0x198c26b84430d96 0x15ba0f8c1f1031e) (w 0x10cc3b088990e32 0xe7c098850f0826 0x135c2568ad90a9a 0x7c43eb866315ae)) (q (w 0x15be2fc818e83e3 0x172457341f183e2 0xcac54946638be2 0x1e6c30986cb8652) (w 0xe4c53a475989a2 0x1d6450389fb0886 0x107443685b10b16 0x63c3e9852b0abe))) (q (q (w 0x15345a687db0762 0x1b6435e88990e32 0x135c0f887e11182 0x86c22486268eb3) (w 0x28cc35387d11222 0x15dc3e984cd0996 0x281a488c5710b16 0xd943eb891115da)) (q (w 0x14d41b0836906da 0x1c243ac87df0a36 0x28bc36c86fb0e52 0x1f841d888c10ea6) (w 0x2d343ed84d703e2 0x1f5a1b2c56f0a9a 0x15be1b0836915b2 0x21aa3acc4130a1d)))) (q (q (q (w 0x1d642db850f0866 0x226438c83650262 0x17e40c7854d0aba 0x16ac2b84131831e) (w 0x1bec38483fd0a6a 0x23043a98a2f0d7a 0x4c43ef851b0ade 0x1f841d8836515ae)) (q (w 0x4c626b84ad03e2 0x63e3ab84431621 0x28a20f8c58b0c1d 0x3a40b943658d96) (w 0x15be1f484c089af 0x7c24fdc41d1579 0x1c6428585b106ca 0xea43af4a298dca))) (q (q (w 0x2b341ac8b048ebf 0x2924204853d1467 0x49c0ba4a758796 0x11f421e84c91527) (w 0x1bc437288b70d92 0xd840c680790a12 0x4c43ea8409081a 0x2c3e1c0854495cf)) (q (w 0x1d7a4e2c0551389 0x141c23e84b70826 0x230437286cf0db2 0x110c09887d51132) (w 0x2c4603c81748ebf 0xdca59dc3bf1609 0x189c50f86af069e 0x12e40108053016a)))))) (q (q (q (q (q (w 0x23b4240847d096e 0xd3e28386e50d92 0x14d25a3c2470459 0x2d361b087df0a36) (w 0x12225a8c40911fa 0x2d3621e8a77169a 0x2d4e5a883a91412 0x25425aac18d142d)) (q (w 0x16243bf822b12c6 0x1e428f835f11b2 0x103401788fd06ee 0xaca5acc7dd0812) (w 0x147c1ec857f0b16 0x1f4c47e8b590fbe 0x123458089ec8567 0xea41e78a09087a))) (q (q (w 0x1f4419a87cf0566 0x142c53f83970276 0x1f545a987e1031a 0x1b945aa854d0262) (w 0x230436c86311132 0x17d2159c7530df6 0x22bc24749ed8bbe 0xacc3f248af8706)) (q (w 0x2ad41af42b38bf2 0x147c2bf859d14ff 0x2d4e20488fd06ee 0x10f4244837714fd) (w 0x2d4c1d483c1096e 0x2d3425b4a7f8fba 0x277c5a6cb510752 0x4c43ea8a7f0fc2)))) (q (q (q (w 0x1bec46086d90566 0x24c20842b38ea6 0xacc2098adc94ff 0x2ad456c42b38fb6) (w 0x28825aac38115bb 0x251c56c835f080a 0x123c574854a928f 0x28861c08b0f0abe)) (q (w 0x2ba604b809312a1 0x2d6649186b10775 0x159c5ac83db15a9 0x2a1a5adc0530fa6) (w 0x1f4c206818d00f2 0x17e2543c1310faa 0xdbc29a4b419682 0x2ec2f8861b0a9a))) (q (q (w 0x146c2e085c70b92 0x171c15685d896bb 0x15a40fc4b5f8b82 0x104c5ae8b4116be) (w 0x1a9c1a88735150e 0x2d6c3f083af1246 0x125c2f381310fa6 0x226438c86e50926)) (q (w 0x1d4c39486fb0c62 0x12e402983a90ebe 0x110c46086d9096e 0x7e63ed82b30fae) (w 0x1d840c588970a15 0x1044209807915d2 0x4c43ea83cb0812 0x28f45a842b381c6))))) (q (q (q (q (w 0x1b9437d8195077e 0x1d4c3bf835f0a9a 0x28845758b0f1132 0x123c15987e10a3a) (w 0x29dc1c08453089a 0x4c43ea87dd0fae 0xebe55a8b0486a3 0x17e22b4c46b1155)) (q (w 0x10241bc83af14ea 0x14f420848978796 0x25d456685f115d2 0x2c141ac846b08a2) (w 0xf2c44b83af1156 0xd4423981310faa 0xebe3ed81f90fb2 0x174c44bc2810c51))) (q (q (w 0x16cc30286a70472 0x15343a4858d0842 0x1f4c24b84930bf2 0x226438c8b410e8e) (w 0xd042d94a218fc2 0x17e42a687490b1a 0x226438c8a211406 0x2afc1af43418fc2)) (q (w 0x28861ac8b3a8e93 0x28f62fc855d0e92 0xebc51e83410fc9 0x1f543ee835108e6) (w 0x7e43ec87db0262 0x114c17f84c88683 0x103402f8951045a 0x2c0c4b94351915e)))) (q (q (q (w 0x16241238351075f 0x1f821a8c3cb0afe 0x28d2331c7e50cc6 0x2d4429a83cd06c2) (w 0xd7a51ac8af0a36 0x10f424483770a5a 0x198c2e485db0b82 0x1f7451a854d0be2)) (q (w 0x189a296c7e10a36 0x171c3e78047053a 0x10f408287b50d5e 0x8c244848f06e2) (w 0x14d429b83610726 0x280a53ac7d70fa6 0x104c2964a878f6a 0x1d1c37d872915aa))) (q (q (w 0xd4444c87530dca 0x1f6409887d50fae 0x29241aa8b0486a3 0x162412383af0796) (w 0xebe28f83cb0afe 0xd8420483a914f5 0x1f94331854d0a6a 0x1d1c28d81310faa)) (q (w 0x1f843a986fb1132 0x198e565835e8a5b 0x16bc18183650689 0x162c3488a290c1e) (w 0x189c028817886cb 0x10fc223847b0d4e 0x163c1b285c90b82 0x15dc2c586630ac2))))))) (q (q (q (q (q (q (w 0xea41df80790ae2 0xdbc1b38409081e 0x1f742a6853506c2 0x146c09887d50fa6) (w 0x1ca437d88c10c62 0x226451787090ea6 0xebc3f0852d0bf2 0x1f7c28f835108e6)) (q (w 0xd4609887d50fb2 0x1b941a8841315a9 0x1f6c0fc83411132 0x22bc55b840e83f3) (w 0x114c1a0c38111fa 0xf2c519435194ee 0xcc014812086cb 0x841b94029871a))) (q (q (w 0x123a1d7c48108fa 0x29dc1c08341019a 0x1f5c4b6875e8683 0x7e43ed83410a5b) (w 0x5da331c1310faa 0xaea3afc07901c6 0x2872514c35f0b3a 0x10441d4857914e6)) (q (w 0x25d4227851915d2 0x2b9421e8ad9115a 0x1f8c3ee8a770702 0x110c1a74a1d8fb2) (w 0x104c50e87d712da 0x1f543e9852b0cc6 0x159c0fc87db0262 0x113c59a434f8fb2)))) (q (q (q (w 0x2b844a8848d0fca 0x6341bb805f0ebe 0x1024206857f0b12 0x4c43ea88af0fba) (w 0x12345378a868cc7 0xf3c25b8951087a 0x1f5445786630752 0x230436c86310262)) (q (w 0xf3c3da848e8cc7 0x16c42c5857f080a 0x1f5433184130a16 0x25a446088e10262) (w 0x147c2a7852d0c32 0x1f8c3ed834f0fbe 0x1d321a7c7d903f2 0xddc56c452d8826))) (q (q (w 0x17c206466386aa 0x1d7e1e785890e9b 0xd4428f8ae10afd 0xd4609887d50796) (w 0x29dc24784530565 0xace09887d50702 0x147c2a78a570afd 0xd4420982b30fbe)) (q (w 0x1f541e587e30b96 0x147c58143518262 0xf2c1a887e50566 0x1f5a159c1310faa) (w 0xf2c4b6852d15ce 0x1f6c0fc81310faa 0xd3c0fc87db0566 0x113c57489748567))))) (q (q (q (q (w 0xd3e1c08a7715b2 0x12a42478b010efd 0x14b60688a9486a3 0x1ed61e588ab098e) (w 0x22ac263843d153d 0xd043ea4a1d8796 0x7e451b4a338262 0x14745878a330746)) (q (w 0x1f7409887d50566 0x28de2268a769467 0x352524c18d1405 0x25b452440d581b2) (w 0x3660fc87db1466 0x195401186ab06e1 0x108c21085cd0a6e 0x1f4c37e8a2d0a9e))) (q (q (w 0x1d4c37d87df0262 0x124621e84909467 0x1b9428d8a330a0d 0x11cc3f187df1132) (w 0x1f542a78b4c9493 0x1bec46086d90262 0x1f8c3ec87df0ea6 0x17042f48a3494af)) (q (w 0x12b452480bf087a 0x146c09887d514ae 0x1f7c3a987290df6 0x153c53a40bf8fc6) (w 0x141c28584a90efe 0x4c423980bf0826 0x1bec44c86e50a36 0x1f8c3ef87530e52)))) (q (q (q (w 0x16cc1198572817f 0x1a940f981af0b22 0x10842e685cf0a6e 0x1f4c516854f0846) (w 0x1bec44c87190a36 0x1f7c51787090ea6 0x2fc4b68507146b 0x1f843f188990dca)) (q (w 0x292632a86aa817f 0x1f6c15980d9017d 0x9fc44b40bf83f2 0x7e607b817681b3) (w 0xdca159c3a90819 0xf3c2064897803a 0x29be574895114af 0x1022442c3c11109))) (q (q (w 0x290c2074a738782 0x2202521c38111fa 0x19d41504a7581ee 0x19d614885c68543) (w 0x2712543c6ed0a19 0x1c244b485730e42 0x146c517861914f6 0x1f842c681310fa6)) (q (w 0x120c44b8966938b 0x5d244bc7530d9a 0x86c09b8575009e 0x1a8c542889694f7) (w 0x140421186a71246 0x2b3244bc4df09b6 0xac569851f1656 0x2c2c0a383830822)))))) (q (q (q (q (q (w 0xd7a542c3cb098e 0x152c1d1803115de 0x2c3c55c8341091e 0x14744e287df0702) (w 0x137c26d87dd150a 0x133c3ec84e30f36 0x1f543ed80bf0fca 0xe142084a858262)) (q (w 0x25d44a88ae9152b 0x2c1428f80d1028a 0x22ac1e58365098e 0x29b454d4a9f8f6a) (w 0x1a8c1b987d108fa 0x225c491800114f6 0x136c3e9850d0846 0x2fc26787d909be))) (q (q (w 0x1b942c681310fb6 0x230436786311132 0x25b2000ca2f0e12 0x1f7c00085010d8e) (w 0x2a7c3f089c50b1a 0x4c43ea8a850fae 0x133c3ec84df09b6 0x1f6c05f84e30f36)) (q (w 0x1b2450e40018fca 0x143437886e5116e 0x1f543da84130fb6 0x86c2bb46c78262) (w 0x1ed60f28a5a8d93 0x1f960f283850a91 0xe041e7834f0821 0x28c430a48978682)))) (q (q (q (w 0x38c235857902e6 0x123c34d8ad9115a 0x2d543ee84110cc6 0x1f641c086f1116e) (w 0x185609887d50002 0x101c4ba845913b1 0x225c4a8861515d2 0x185609887d50682)) (q (w 0x16e646388d90b71 0xe0424780cd14ed 0x1f543eb8615112f 0x104c1a046158262) (w 0x1f543eb86150a1a 0x184a30ac7db0262 0x104c47e8a4307d2 0x80c37286cb0a1a))) (q (q (w 0x14742a585451132 0x1f64268879b0c2a 0xe0405f80010fb6 0x18563eb81310faa) (w 0x1d3e5378ae90e9d 0x28c406b819702c1 0x1e42dc81750efe 0x28b42e484708b73)) (q (w 0x113c06d8ab50fc6 0x103c1e0837706be 0x1f743a785b9081a 0x2fc268879b0002) (w 0x230431881310faa 0x27bc3b0850d0826 0x36e3ed88990dca 0x16ac29b80230a69))))) (q (q (q (q (w 0x2d7c25785711222 0x1f7c2fe851b146a 0x1c9c38488c10db2 0x1cdc3a986fb145e) (w 0x132c3e984230d4a 0x11c605f87db099a 0x2ad42df8a330fc5 0x13425e835f05f2)) (q (w 0x189c1d483c106ee 0x1e400c840d081e 0x49c3e881751102 0x1d3c06d80b3027e) (w 0x1d8435384710fc2 0x14344f784130846 0x1b9431886d911e2 0x1f7444c88c1145e))) (q (q (w 0x132c26680010fa6 0x1f6c05f84d10f36 0x185409887d50fae 0xf3c1a840db8fb2) (w 0xd3c55a84110fc6 0x1f6c1c0834115b2 0x140425286a0869f 0x251c1e08b5286a3)) (q (w 0x1f8c55a866306be 0x147c44c871906a2 0x1f742b3834f0fbe 0x1f6426585fd0fa6) (w 0x4c43ea80bf0fb6 0x11ac2fa88ac869f 0xe0453b8ae515b2 0x28ac24643518fba)))) (q (q (q (w 0x17242e0843d0962 0x14d43f1854d0be2 0x18c428d80bf0dfa 0x1bec51787271182) (w 0x2d7a238c7df0ea6 0x8c29b854f15da 0x1a94351873706e2 0x11c41b083931246)) (q (w 0x133400085fd0fa6 0x1f5c3ed80bf0996 0x28bc393851b0262 0xd443ef87530df6) (w 0x36c1a787e10a3a 0x409887d50fae 0x1cf42f740db8fb2 0xd46374850c869f))) (q (q (w 0x1e45748a930b71 0xd843ab847c88e3 0xd84238840e895f 0x27bc23e84130ec2) (w 0x1b9431886cf0a1a 0x4c43ea88991182 0x2fc268879b0002 0x1f6406d84430fb6)) (q (w 0x1c644e085b088e3 0x1b2c2fc854d1132 0x2fc268879b14a6 0x1c6459845b98fb6) (w 0x42b388990dca 0x1c9c5af46158fb6 0x18543f0851b145e 0x1a9439b85b90fbe)))))))) (q (q (q (q (q (q (q (w 0x140424c896d092e 0x36c239844308e2 0x1f4c3ec84cd0996 0x42fe80bf0fb6) (w 0x25440158ad281b7 0x114c263841100ba 0x1f541c088ab0796 0x17420844718262)) (q (w 0xc41df88ff12a2 0x2ae444b848f06be 0x2c3c2a583410746 0x1f741c084710a3a) (w 0xd0609887d501b6 0x1b1c5828ab512d9 0x4c43ea87db0796 0xd043eb800101b6))) (q (q (w 0x16e61bc8b2c88e3 0xc2417b46158e92 0xcd431387d10436 0x14840b987cf01ea) (w 0xf8421186a70dbe 0x1b9431888f10a1a 0x1f4c44c88c1145e 0x1f8425685fd0fb6)) (q (w 0x1f5c223843f08e2 0x10f426281270682 0x1b1e00080db017e 0x26da365c1271621) (w 0xaec2f785a7049e 0x22b444c83550e7a 0x18543f185450a9a 0x11c428e80010fba)))) (q (q (q (w 0x4c43ea8409077e 0xd043eb84af01b6 0x104c45144af8d8e 0x25b2257c7db095e) (w 0xd0423884af147a 0x36c00087db0fba 0x14d21a0c1310faa 0x104c20783610b56)) (q (w 0x1bec28686cb0ae2 0x1d4c37286310e12 0x146c44c88c1145e 0x131445583a90fc2) (w 0x4c43ea87db0982 0x11c61a087df01b6 0x14b2257c3cb1605 0x1c9c28689ab0826))) (q (q (w 0x226451786e50e12 0x1f6c25787e10a36 0x4c43ea80db0002 0x11c41a087df0a3e) (w 0x4c425787d488e3 0xd0428f800101b6 0xd8459c896c895f 0x14b44e9840f151e)) (q (w 0x24f4547452d8a36 0x1b1e1f6835e8c2b 0x10442e4839d0c1a 0x185421e84bf0b82) (w 0x2a9225fc7dd1572 0x1a9439b8b5f08ee 0x12fc3eb8499092e 0x17f43ed87d30a5a))))) (q (q (q (q (w 0x1d4c37d847108ca 0x26ac365812715be 0x1c9c000851b0e12 0x230431880bf145e) (w 0xd043ef84af0fc2 0x609887d501b6 0x16da05fc3590b4d 0xdec20740db8dda)) (q (w 0x1f6c0c680008683 0xdee22184808003 0x1452238c44308f9 0x54428744af82a2) (w 0x1f540008ad7097f 0xbda000c7dd0262 0xfac03a41318c66 0xc406681a480eb))) (q (q (w 0x18561c1848e8a5b 0x1b2e31186610441 0x26ca374c2e30ff1 0x2742376c5570ab2) (w 0x4dc31346fd8c5e 0x9d4311474f8266 0x236c590475784e2 0x4e431247618616)) (q (w 0x1344471477f826a 0x9c413a81ae8f37 0x1f3e1e0888684e3 0x1fcc008800f0f6d) (w 0x1f5617086288fa3 0x16223e8c00b0fa1 0x26c20847d98a3e 0x1f761f685848fb7)))) (q (q (q (w 0x287a3efc2b50c21 0x34426047e1809e 0xca43084887898e 0x236e49583fe91b3) (w 0x144a3e8c7f30fa1 0x30c0b345138862 0x92c30948e382c6 0x80c0f549118492)) (q (w 0x4bc27b8174928f 0x25b61bc835e92a3 0x254c465845313a9 0xe0c04b840e9357) (w 0x41c08487c2936f 0x12244a949c592a6 0x287637d853693b3 0x17e24eac9d50989))) (q (q (w 0x26042d84a2b94ca 0xd7c1f6875e9303 0x256c1c183770f86 0x26a44d3857f12a6) (w 0x28b632886b49353 0x6dc12481eb04d9 0x14b42474a31865a 0x26ac2624a338912)) (q (w 0x27641c187c31196 0x269c49e89a712a6 0xefc26049ab9196 0x19ce339826293b3) (w 0x22fe4e88217117d 0x28d63e1805d098d 0x28f624784110056 0x254c46589ab08a6)))))) (q (q (q (q (q (w 0x17e443d4a43934e 0x13c42c686f90a9a 0xce44d74a6592aa 0xbd410b829b136a) (w 0x1704397863305ee 0x183430985c90606 0x299442a89ab087a 0x131c093814b100a)) (q (w 0x1f0c4d489bb12b2 0xe041c189550a3e 0x104c1f68a4306c2 0x11341af8453134e) (w 0x256c46589531356 0x28d4206495589e2 0x114c4d38955115e 0x22be4a988cb1356))) (q (q (w 0x269c45783771479 0x232c4a989ab08a6 0x271416989ae915f 0x1f0c46289ad091e) (w 0xd7c1bb8453079a 0xefc4ad89ab089a 0x254c46589a7115e 0x22be50a88548f87)) (q (w 0x103a065c0cb0351 0x164c30341a992f6 0x232e11a8986918b 0x1bf614186fd1641) (w 0x15142a5820303cd 0x254e1c0848e83cf 0x1232336c66d05ed 0x9ec12f495581a2)))) (q (q (q (w 0x16245a3857e92b3 0x25ee1c0854a92b7 0x16224d3c38103cd 0x7244c349a98796) (w 0x146c2e041cf839e 0x26b62c585849357 0x16ca4d7c3a90815 0x17d42a685c91322)) (q (w 0x198431149918bf2 0xd1c5248370936b 0x271648a825e9377 0x148c2928b0f10ad) (w 0xb642fc8860946b 0x28f61e7851c85b3 0x1a2521c34d130d 0x26b2524c24704a2))) (q (q (w 0x16d24d6c5b5041a 0x104c1594a658826 0x29be0e6884e94db 0xe3253dc5110f85) (w 0x19740eb4a85873e 0xfa42c44a8f8c3e 0x1fc3b44a938b02 0x23c4b34a9f811e)) (q (w 0x29be53787f0956f 0x236e20e88db0a19 0x1e8a55cc0f70901 0x16ca565c7ff025a) (w 0x270c32b4ad584f6 0x199a56bc30b1387 0x1ee210ec21d0c4a 0x44403800f0016))))) (q (q (q (q (w 0x2b9e444838895c3 0x1602574c3610a95 0x1782576c2230b3e 0x13443d945e18c26) (w 0x12a43c54aef899e 0x34c1534b019092 0x2014268879e81a7 0x2c2e1d883fc9607)) (q (w 0x212a588c44f06bd 0x2bbe57787a709c6 0x25ba596c51b0fe9 0x10d41af496f95de) (w 0xf8444d44338866 0x16c411c81f7055e 0x10d62d986070c0a 0xf44302c145098d))) (q (q (w 0x2bbe2a785b29137 0x10408e4b3184f6 0xaac05b8afe966b 0x2ce6032814c95ff) (w 0x131259dc7290b8d 0x241c54b41828e 0x2aa25a3c45915b2 0x85c2b94aa98b1a)) (q (w 0x2d462af8546969b 0x10325a9c2cb091d 0x2642064b558796 0x6f41994b5b8862) (w 0x22a430c43318662 0xe8c2b243338a36 0x126424f878c9153 0x1e5424d885296bb)))) (q (q (q (w 0x12a43c44b5d96ba 0xae40694b61906a 0x2d8e22184bc81a7 0x2d865ae8b611079) (w 0x2d96244839f148d 0x10325b3c46b08b1 0x5f426b4b6982a2 0x135e1cf85f882fb)) (q (w 0x75a334c6690d6d 0x1c0432d86550006 0xe0fa855b0dfe 0x184a0fac9c10b69) (w 0x10743f546ff8b3a 0x1de02d807696d7 0x1e725b6c20d0b09 0xf9c3ee4b6f825a))) (q (q (w 0x2dc604787ea8fbb 0x298a03ac05b00e9 0x13dc5334a638a4a 0x1f2e00887ca94cf) (w 0xdea55cc4fb1571 0x148c39d437b89e6 0x2aee27b8aba8e77 0x231a53cc4fd14f1)) (q (w 0x13ec59448c789ee 0x7e627d81f89653 0x2d625b9c4f11181 0x13d40c74b598692) (w 0x28e61a98a38831f 0x4423ccc4fd0f31 0x11c2087c10f0012 0x13bc593411189e6))))))) (q (q (q (q (q (q (w 0x13ce275879a88e3 0x281a3cdc4ef11b5 0xc2443f48db89ea 0x188431c8090940f) (w 0x2b864038ae08c73 0x2c9e00380090299 0x23ea5bac2df0c45 0x146c29b4b77847e)) (q (w 0x2dee1e584c696f3 0x251e01a8541128d 0x15962a388890ac9 0x2df6431854f10d1) (w 0x16042bf80670459 0x2e0632e81d296ff 0x209a361c6c30ab5 0x16a25c1c76f083e))) (q (q (w 0x1c5a5c2c5811526 0x216c005800f0022 0x2b9e573854a970f 0x2e2600383cf0c39) (w 0x2e2e420837b1069 0x15da5c6c5cb107d 0x23dc3044b8f8762 0xe9402248f79576)) (q (w 0x216c2e5885c808b 0x3c00881aa874b 0x69255dc5230016 0x8d45a44b918022) (w 0x1a36329868c9727 0x189a54ac09d1529 0x189a5cac12b0252 0x51c2634b9781ce)))) (q (q (q (w 0x2e6e39d857e9733 0x178a5cec0d90d4d 0x2fe3088613017e 0x13225cfc64f1701) (w 0x1d2c4be44c98752 0x230435e84028e97 0x2e860bd851492fb 0x1e1a5d1c4f70f15)) (q (w 0x28343084ba589fa 0x4400581a6941b 0x3c00587bc974f 0x1faa5d4c8290022) (w 0x1e9a5d5c82b039a 0xec44204bad825a 0x4ec5d64baf904e 0x3dc0748788975b))) (q (q (w 0x1f9c10b87f69763 0x4400588f89767 0x4bc3cf4bb5801e 0x1e0c0758800976f) (w 0x1e0407587ec9773 0x61c3b74bbb9762 0x230c46341838306 0x21345da4bbd84c2)) (q (w 0x4400586e2976b 0xffa5dfc857001e 0x15d2473c26111ce 0x271432b4bc18752) (w 0x1fe40e68860938b 0x97c02688ca9787 0x166c2d94bc584c6 0x2f2613d8344978f))))) (q (q (q (q (w 0x87a14cc2990591 0x2f2e17982f500a2 0x6ba1f8c3f10b51 0x69a5e6c1f30562) (w 0x209a5e7c0ff0206 0xa6c56b4bd1811e 0x2e2e3678b8a97a7 0x23343fb81cd10bd)) (q (w 0x8141444bd584c6 0x1e42057c0af0156 0x136447b4205830a 0x1fc0ba42898636) (w 0x1a9247bc13b09b3 0xc545444bd789b6 0x2f662e5889c9513 0x2f6e49d8365120d))) (q (q (w 0x1a9a5eec04d0441 0x16225efc4df09b6 0x2f741314be187a2 0x12945134bdd84be) (w 0x2f5e26f8bd6944f 0x75a52dc1e314b5 0x75e12f82610036 0xd1418383050fa9)) (q (w 0x4fc46f47d584f6 0x188c32d81d697c7 0x75c234889097cb 0x2454250865b1406) (w 0xc1c32b86a70c46 0xb741a282170faa 0x10f42e041d785c2 0x2f9e04c8b548cb7)))) (q (q (q (w 0x25da5f4c079081d 0x1e41594977812e 0x22e61f288b88567 0x142a5f5c70b0ae5) (w 0xf2c4434bed899e 0x189c357837497df 0x128425289b297e3 0x27ae4f5869297e7)) (q (w 0xba5fac3cd0a59 0x2b0c2bb4bf78796 0x2b0e340870705ee 0x2d425fcc1370c35) (w 0x13c45e94b5183b2 0x2da25e9c20d0fda 0x24ec2b483cb04d6 0x24625fdc837120e))) (q (q (w 0x2fec56b4bfd8bea 0x2f4c41a829b17fa 0x2f4e41d820d0fda 0x532098c1310cad) (w 0x131c443819900c6 0x1f0c49d83a914f6 0x1c2c2c68ad70aea 0x83418582f30d0e)) (q (w 0xa6c16987891002 0x1a1e40087ed17a6 0x2f4e48383cb1275 0x22642e1851917b5) (w 0x1a145e54bfb8e4a 0x194428c86650b86 0x181c2c585970b02 0x17d42e48bfb0e8e)))))) (q (q (q (w 0x17f448c82d1059e 0x1fb414d883b0616 0xa0c3b5466584aa 0x2fee0c486fc9797) (w 0x2ffe20984310ed6 0x194c2e886c50895 0x4cc09d85c30b8e 0x2b5c37787270426)) (q (w 0x259a225c30b145e 0x290c07982c90036 0x19ec10d82130266 0x2b5c377844b031a) (w 0xc2c3e188350cae 0x144c483444b8536 0x1dac3a3819d1132 0x16344c882830c0e))) (q (w 0x1e2422585f50b92 0x246416882cf05a6 0xc2c3f686870cca 0x144441a444b9002) (w 0x332c17b031a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,297137347494770285183347638311),(2,1805979735667326982),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(20,8486466154191169724564),(23,114363102478471),(34,1049431082355728518),(58,111611974123661),(59,918845935957803149),(87,62870562861605474578579596),(95,9335169522660099391660),(101,98416425255046),(105,134704335896755),(106,64383048328715367900954771),(108,27447951409),(109,194070782279728),(135,117659959230615),(136,1540281106246066246),(152,423371354281426970),(167,119859250954395),(168,1026944424327389391),(190,10551960978765352484889),(193,123154966257689),(199,463920795304517711),(201,12986944728738331566097),(210,91819019944070),(211,94018043199622),(212,70730204160228680669446282),(213,124804368777350),(215,222104838832168),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,194620672491619),(231,255035597287485055050755227658),(235,281385834587934142130532893521301969512939227313463328),(240,1044962122311065775),(243,8523413684433464967302),(244,1035923583082487942),(245,1035927981128999046),(246,1035927981531652230),(248,139104597016685),(250,1657463763710378032),(252,1288077325875019790),(255,1035925232752582790),(258,126454038577185),(270,163425616307353245215308726278),(278,837765199746654346),(279,1053937981860438154),(312,222104838873135),(324,563013731203301405),(325,11879694480),(326,968389382633021643),(329,163425918870881067947998134278),(332,11437247068317056942099),(336,14757656497436332810258),(338,100067639189650),(339,102266662445202),(345,114363101437967),(349,139104865845460),(364,1044961564232704025),(408,138551150198940),(409,481941791286280230),(416,936862535436583047),(423,1855549574715605080),(424,299616552193190518950048956448),(434,9298217483321558614223),(440,12027664488512367419398),(441,12027736546106405347334),(442,12027736550504451858438),(445,1540281106246066198),(466,138555109974133),(471,6937391252185562137352696987500616),(476,12175256455500821782538),(477,12175328513094859710474),(478,12175328519691929477130),(490,8634062632476437233868),(504,138554371309709),(506,15101173963),(537,1026944424327389329),(538,7708226811039760795010483903692866),(549,7896044233145682206806),(568,1585320401323024416),(584,118210788769875),(599,1026944424327372960),(607,125359426797775),(612,120410617364555),(619,16711753927),(620,10551960974367507300369),(630,29319698144468883111936022),(633,3579078226248215167005),(649,123708950970513),(651,4612154436773059362848),(654,1917155),(655,1884387),(656,1288077325875019802),(662,116009685147786),(689,128108541313192),(690,1117019716348870822),(692,1103511116020621519),(693,163425918760200603505740824582),(695,130306826453197),(722,138554371817676),(723,130307833036972),(724,138554371571884),(732,1121523315976560841),(746,114852565094394336264077372),(747,1657393389329047629),(752,1117027413601517748),(753,136355885252788),(754,138554908508340),(761,2040037),(770,120410080518283),(778,118211392749703),(780,3473502),(781,1751936540138881030),(782,8486466158039661658246),(783,1769950938648363014),(784,1787965337157844998),(785,213308745809960),(786,1823994134176808966),(787,1842008532686290950),(788,224853617901608),(789,229255959691314),(790,3449143),(791,3023169),(792,3514655),(793,3547451),(794,309517654286876930768894509116),(796,193138595101724492637317185542),(797,3514641),(801,3383583),(803,2810143),(805,136354475720800),(806,2351198),(807,216057524879400),(808,218256548134952),(809,220455571390504),(810,1769960838145835074),(811,3539038),(812,120406859243667),(813,203423812059234),(816,3186987),(817,119861197529289),(818,14362001441),(820,2711851),(821,2213825487468602064910),(822,1364623676401860634),(823,2482270),(825,3837283081693209870350),(826,203421664428114),(828,10588867999156358742048),(829,3547447),(832,3383611),(833,16644243511),(834,3039547),(837,13208332681418425950255),(838,174276083023912),(839,80273610948675),(844,3547457),(845,14430126215),(846,25390246441301874783109126),(847,3187043),(848,61147003124510512802437668565143846978),(849,3187015),(850,1824004033674281026),(851,1837514832556392514),(852,3219787),(854,3318087),(856,3187019),(857,3252597),(860,3383631),(861,127008761233513),(862,3514703),(865,36271648864101102147436584),(867,1067478470241165512),(868,13355924648406880313355),(869,32038674276311596202786826),(870,3449175),(871,3514711),(874,9002979499001490104468),(875,2842911),(876,3514715),(877,129207314366603),(879,307037240588872625725987373084),(881,1035908187906162790),(883,309517654397566396361548759069),(884,136351656099865),(886,37783396465973088802586676),(887,423371354281492506),(889,702641815480746012),(892,3984965150913935835206),(893,3449191),(894,4612167947571941343249),(895,139103993176252),(898,129207314636939),(899,3383659),(900,3416427),(901,3481963),(907,1116972981198831736),(910,16980541501),(911,134702658117778),(912,1657384043413250121),(914,3383667),(915,3416435),(916,3449203),(921,1053922586415644778),(925,129757607059595),(927,1585320401054597152),(928,1040449725315760270),(929,48384350666807),(930,74961665921324610918760480),(932,9335174026262411313352),(933,563016480183779388),(934,936862535503929483),(935,1842008535437893638),(936,563013732344250460),(937,3440734),(938,14942407684193755168834),(939,213308745850927),(940,1843281),(943,1058470171206344843),(944,4611951757196500664346),(958,684627416971264024),(959,1824007881293520902),(972,3357699279667998572614),(973,3579064710502537232398),(986,1040455772629557383),(987,819735405792378934),(988,837749804301860922),(989,14697521227),(990,927821796849270862),(991,963869287847886934),(992,981864992377716826),(993,1835103),(994,125903880405126),(995,563013732344332382),(996,1035923583082487945),(997,1026919683100868776),(998,1134987379708313724),(999,1058459725644292241),(1000,819754099772031030),(1002,15090877870699585069088),(1004,129208052957354),(1005,932356186829086859),(1006,129206643695786),(1007,139104596959411),(1008,32039412254177976394047494),(1010,1044962121035997319),(1077,11678122033),(1078,1504255607157899334),(1079,196819561537603),(1080,113813010628689),(1081,113813011112078),(1082,13577587343758350671952),(1083,1360113478899417105),(1084,157783945510944),(1085,1117019166458323040),(1086,9150621011629736509529),(1087,51681073430560),(1088,1288079525166710806),(1089,86447346669393527331102742),(1090,1058459725644046478),(1091,14698496147),(1092,127008761258150),(1093,1008908577555570715),(1094,3383599),(1095,193520556769360),(1096,1693419988130259032),(1097,1035947773545725979),(1098,3579064711049474424854),(1099,127008023109779),(1100,3383390),(1101,129207314391179),(1102,544999333499224152),(1103,563003285842821152),(1104,436900847076114464),(1105,436900846807679008),(1106,1035907085978312785),(1107,3481959),(1108,136355079921832),(1109,129207314825423),(1110,9150625517433353994438),(1111,109417084843002236905455690),(1112,1364642366287462414),(1113,3022942),(1114,1026937277300465809),(1115,3547423),(1116,307042076882487431396084695084),(1117,37480722275684918531293224),(1118,11142297321521979711530),(1119,37782879826509344557883406),(1120,3506270),(1121,2482463),(1122,14020088509751536091181),(1123,1288079525166710798),(1124,1288082825849298958),(1125,163426523223074379822809563142),(1126,11142315338119512449038),(1127,15033565217),(1128,2629726),(1129,1657391189299167280),(1130,124523823969273488976773152),(1131,118211527385238),(1132,139104596959389),(1133,481935743771099215),(1134,237712598388891330331636416540),(1135,963850593868234838),(1136,3514721),(1137,846764701413171340),(1138,3481935),(1139,232756908816962640674497576974),(1140,14430027799),(1141,707150362641645626),(1142,3383643),(1143,2892123),(1144,3416379),(1145,1292566082363932698),(1146,8264992611671437213754),(1147,86441664500191848225308689),(1148,1008886590141939808),(1149,25390246441301877065089064),(1150,1040449725382910154),(1151,120410416455834),(1152,3481903),(1153,2213825487468333629454),(1154,138552827412575),(1155,14362984543),(1156,7822338331537795268742),(1157,2072805),(1158,28413003779752411122581526),(1159,119860996235419),(1160,16979992749),(1161,423364756406321166),(1162,3547439),(1163,136353803845687),(1164,136353804632150),(1165,1396148323769171990),(1166,2892119),(1167,3416445),(1168,4427461800660425834520),(1169,1747442840008982594),(1170,563008783602286640),(1171,120410952876179),(1172,1414163272303042586),(1173,2892111),(1174,3416411),(1175,968388282987126926),(1176,2744607),(1177,117659421892654),(1178,7674777888649368436870),(1179,15369683039),(1180,113261375381550),(1181,14631485535),(1182,120410617798795),(1183,1035947767908458579),(1184,138548934582331),(1185,563001633689305117),(1186,1035930179346415677),(1187,128106460790951),(1188,136354072559711),(1189,1612355193964904486),(1190,136353267253343),(1191,136353804124255),(1192,1288079523354746894),(1193,127008023109782),(1194,118207903088787),(1195,1053965465020031072),(1196,166029410254886),(1197,8670987639222433071242),(1198,1008926173768187931),(1199,28411527860064937077555214),(1200,118211795402899),(1201,118211795427475),(1202,1035930179346415643),(1203,51679194169358),(1204,3481969),(1205,486432744248049696),(1206,8523422699330979070151),(1207,1135030266030686301),(1208,139103993151661),(1209,138554371612844),(1210,123159598211216),(1211,1040445877024596103),(1212,94905289007684416478355482),(1213,1040455773166624934),(1214,423381800648753166),(1215,8486484158686758821927),(1216,203966655561808),(1217,113812742193233),(1218,1049464071731683532),(1219,19949194683205422220918790),(1220,264939117601768096700259516422),(1221,11142315338119445266446),(1222,136355146186807),(1223,1441220603456782365),(1225,936862532081139847),(1226,1666400589724663858),(1227,173177108299808),(1228,1630361895893024810),(1229,9150422825756194070571),(1230,139102516830396),(1231,129207784136843),(1232,1058466322848465038),(1233,129207784038539),(1234,1657381843986931729),(1235,69823804979453883109982342),(1236,1058470171944542378),(1237,1666395640982986834),(1238,13577862095218705563691),(1239,936862535235256395),(1240,1666385743700254775),(1241,37782953631507185939152936),(1242,164380478373928),(1243,968388282986668167),(1244,120410617634963),(1245,25995004526041467670028294),(1246,16980476085),(1247,134704537428114),(1248,16980082797),(1249,423371354281492522),(1250,423364756406353958),(1251,1135020363916157006),(1252,139104932765884),(1253,1711436585058926652),(1254,1040445877025054862),(1255,118211393167510),(1256,1657393389530382384),(1257,114363102093451),(1258,120410953367699),(1259,99517681959056),(1260,120410617798861),(1261,16712007797),(1262,16711065705),(1263,2039913),(1264,3837386682078369021990),(1265,1058466323049431179),(1266,1135036313881944266),(1267,1914056233065988110),(1268,16980475965),(1269,1445724207648178236),(1270,16711852213),(1271,12986944728738331623441),(1272,932353984919879819),(1273,129207314784410),(1274,1058466322915647686),(1275,819734300642893839),(1276,819750799357165583),(1277,13577366647034503503951),(1278,1288077324331466777),(1279,15235342503),(1280,10551960980964577091606),(1281,436900847076180000),(1282,423388948615282714),(1283,423370803787333661),(1284,563003285842837578),(1285,27506161805062804009533446),(1286,16980541613),(1287,1053962723422486732),(1288,123709354000541),(1289,916185040805901156987932467227),(1290,1630371791766306890),(1291,563003285842886688),(1292,564565645462391544464620978314),(1293,12765709902292852490266),(1294,1896072624640639014),(1295,32039412254177976394006534),(1296,120410886234317),(1297,1139539913509298381),(1298,1657384043480358991),(1299,106389936675054051289276448),(1300,9335169523212539822280),(1301,1135044010731798728),(1302,181972664418344),(1303,3407966),(1304,38219138714800128892264596842663231622),(1305,118210788909194),(1306,125908511481958),(1307,1040451924875976911),(1308,8486488679886492393677),(1309,1855551773738893372),(1310,124808462950539),(1311,423370803921633306),(1312,932356186828890247),(1313,29922832695026112912244742),(1314,1950088878576943126),(1315,1035946125889749192),(1316,8744666513181148037259),(1317,1657384043010449456),(1318,8634058125577939419334),(1319,15906644173),(1320,1612355193965133894),(1321,16711999657),(1322,1121523315976364201),(1323,1058460275534053515),(1324,139104060137627),(1325,1040455772629491847),(1326,936862535235461255),(1327,1414180314733232170),(1328,129207314825421),(1329,128108541313191),(1330,202324166148144),(1331,1558296054712582203),(1332,12322888965331752706122),(1333,14429634631),(1334,113808983597131),(1335,8486511180284925698087),(1336,8707921672962785788108),(1337,1058460275534569670),(1338,10551947485560669921312),(1339,127008023134415),(1340,1288072926284955665),(1341,1310815),(1342,139104597393612),(1343,932356186828841099),(1344,100616455241779),(1345,15089828501747421757446),(1346,1049465171377447046),(1347,13614134027244456771616),(1348,224858516987944),(1349,215426957192795951299997876234),(1350,16980582581),(1351,252559717282669742848215171078),(1352,123709018054801),(1353,129207784546474),(1354,1040445326933483655),(1355,2170425824489575880343121924808744),(1356,14698496027),(1357,14698102867),(1358,14697521179),(1359,113259361722383),(1360,120410617815245),(1361,14429085719),(1362,51679194202134),(1363,1135036313881903306),(1364,563008784273490000),(1365,203423812059186),(1366,15100805201),(1367,103910157451296),(1368,203426093613138),(1369,120410952933523),(1370,16980582613),(1371,423381798836502550),(1372,1540279456911474743),(1373,124806650757288),(1374,1657393389530579024),(1375,1139547610627612876),(1376,202326850273328),(1377,124829671031053787297439786),(1378,252563344724350999821138608134),(1379,16711852243),(1380,1121525514530103503),(1381,927843788289327131),(1382,9298217483321558556876),(1383,14429634643),(1384,2039925),(1385,127008022642823),(1386,202317388120111),(1387,563001634427650090),(1388,119861197570246),(1389,203424885522482),(1390,1139547609553887430),(1391,1630361895557636173),(1392,837768498281513018),(1393,8412683688093364576391),(1394,127008224501961),(1395,8523413693231168536710),(1396,127008760971335),(1397,1121523315976626377),(1398,1139539913509036205),(1399,1657391190574424112),(1400,118210789040281),(1401,12322848430735546228806),(1402,8296332500252484433236495423430674),(1403,222109469409324),(1404,127558852821063),(1405,29319919527915763213221910),(1406,1067481768373346442),(1407,168229171781655),(1408,9150566928848098377817),(1409,8264979100320718872634),(1410,120410886275274),(1411,129207314858189),(1412,563001634427633696),(1413,100949253964441708053258310),(1414,6775141880085588885621298107613254),(1415,1044962122311327951),(1416,8412683687543608770707),(1417,14020088512499308765244),(1418,1666452268986040370),(1419,14698102859),(1420,139104865624269),(1421,1139547060267811021),(1422,16711999689),(1423,32038452888361113923944458),(1424,1441220604195110944),(1425,1666395639304904723),(1426,9039958558841304105164),(1427,102265051635847),(1428,188022327394323),(1429,71032730754029767500349595),(1430,1035927977034801206),(1431,127008022913159),(1432,1657391190574424111),(1433,1414163272302936093),(1434,7416311777694326096017),(1435,203426363105362),(1436,914332989407846546),(1437,231453774987314),(1438,1139539913509396685),(1439,139104932552885),(1440,120410617634973),(1441,1139539913039519931),(1442,16711819465),(1443,69521278376647797188968648),(1444,17531343052985563827470346),(1445,63778251849810),(1446,13355929156955920621615),(1447,139103992914077),(1448,1121523315976298665),(1449,118210789040295),(1450,1058466322915647630),(1451,761196308224721041),(1452,32039633624114613744893962),(1453,1013423729169260689),(1454,1117015863091470423),(1455,112443752373287389384835154),(1456,1117015867252736089),(1457,12765570287405600686106),(1458,1049465171444646094),(1459,134704805863570),(1460,8412728724089839632526),(1461,927841585306673206),(1462,129758144315435),(1463,819740898048262171),(1464,927841582420713487),(1465,3506273),(1466,213308745809945),(1467,269896318810654201805678215208),(1468,1612347497450889254),(1469,129207314800794),(1470,1135043460975263849),(1471,8707921672960638042284),(1472,14462490573459618586630),(1473,1008919575893114961),(1474,1135036313881641130),(1475,1116991675178483832),(1476,8671005660219421343883),(1477,129665559276916373820473366),(1478,1135024761962668118),(1479,13355924648408021327914),(1480,68915413320611904489603206),(1481,18438258805648117498970122),(1482,1842008533424627718),(1483,15089733903615258673162),(1484,120410080764061),(1485,1062978718232961163),(1486,3099395317541733040177),(1487,16322417233370934451429382),(1488,15101198369),(1489,119856968753176),(1490,113259898986520),(1491,8412526040113959207050),(1492,927840490828922958),(1493,8486430115490425069607),(1494,119857236893723),(1495,8265123242997524987979),(1496,117657945169943),(1497,8633913996085943459883),(1498,1008905284121591904),(1499,837755298705260571),(1500,963872585039691799),(1501,117659959230487),(1502,27505239328232134907527182),(1503,1035926881885814886),(1504,1630414672786972714),(1505,9150620988537844391975),(1506,50179695630958817811937203012518428678),(1507,911233885738894782600829075500),(1508,175925887361056),(1509,117657408553009),(1510,222109200908327),(1511,968367938397724810),(1512,1008919572671488015),(1513,129206979223647),(1514,747786514375139103323181146126),(1515,14942425702990713782338),(1516,563016480787775576),(1517,1135036313881985119),(1518,747805852612901954708832616486),(1519,15053106167432971092034),(1520,1058470171944239243),(1521,64684431138816591129526358),(1522,6125540256393235927987932551790632),(1523,8670956117324985655441),(1524,114363102445583),(1525,1914089222441812010),(1526,106390084249006641771053088),(1527,129207314800787),(1528,252565762575990229079488020486),(1529,309521583849215517422550155304),(1530,8080624277619236724887),(1531,1058466322915647623),(1532,14351864159358842716166),(1533,563008782662590481),(1534,134154781376598),(1535,557137702921441843025569038395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2499601,get4 s2499601 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2499601 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20cc49d813b0ddd 0x1b162148a388d0f 0x186a4c8c42517d9 0x8341364a3981e6) (w 0x4ec2678afa97db 0xcac3df4c0189e2 0x10845ce4c038652 0x4ec2638832973b)) (q (w 0x118c2ec4c05824e 0x3cc026861a88c7 0x22044638a3f01da 0x6642884c078276) (w 0x2c52605c7c31813 0x28bc3778727024e 0xa6c5fe85c90d0e 0x1a1e60588010fda))) (q (q (w 0x301c58ac2d10c45 0x290a5fec8c10c62 0x3b4079804d05a2 0x49c5528a3f02ea) (w 0x10f45fe8833098a 0x1c9c31885c30b8a 0xa6c4098a2f1182 0xc1c18286110b92)) (q (w 0x200460586870606 0x112e225883f0fda 0x1f0c288819d1795 0x1a444788a2f068a) (w 0xa6c09682f50d02 0x112c3d283090fda 0x1724555444b9002 0x112c16987888d0f)))) (q (q (q (w 0x24a2225c6650fda 0xa6c3774aab824e 0x17ee2b085fa9797 0x2c22225c44b0675) (w 0x5bc1644bfd84f6 0x4cc5fc4c0784ca 0x28e2605c62317f3 0x85c4e14a3981da)) (q (w 0x303613d82629387 0x118e2e184630b8d 0x1a7c607c7390386 0x170a34fc6230c52) (w 0x1bd40d781c30b9e 0x22404186248b9f 0x3046107825e8deb 0x156a607c6f7181d))) (q (q (w 0x8fc2da85b30732 0x230c1304c138472 0x162403184c69187 0x305e19c844a982b) (w 0x306632a86d30955 0x306e120824b0b09 0x307622583390fad 0x200441f87c31611)) (q (w 0x200260fcc1d04f6 0x63460f4c2197fa 0x146c2e34c1f906a 0x309607e88de9847) (w 0x1084613c2e11175 0x2354183830515de 0x30a644c887f0e32 0xb32615c0410241))))) (q (q (q (q (w 0x1f0c43f4c2d838a 0x9ec6144c2f8606 0x20e440085fd0ace 0x20d460f8c1d107a) (w 0x11842844c298f86 0x70c2e684a11696 0x108421186f70d4e 0x1a4437288d50faa)) (q (w 0x9ec614852b1132 0x1f0c40088130ace 0x1f5641e8c1d106a 0x2354210842303ad) (w 0x9ec44c86910e7a 0x204c41e87d51076 0x1f0c22582bf1002 0x30ba0ebcc1d106a))) (q (q (w 0x16ca3eacc1d04f6 0x2dfc614c58b13be 0x1f0c28f88990e32 0x30c62cf8612985f) (w 0x30be13d8255185e 0x183c2ee8a530f7d 0x30ce4e4835e8c1f 0x183c2ce85f90aba)) (q (w 0x1f546178c31106e 0x183e60e8c1f03ae 0x118a3eac27b155d 0x73c314829f0e72) (w 0x233412f81f3009e 0x1c2439389010aee 0x204c28d8a2f0c32 0xc1c1828aaf842e)))) (q (q (q (w 0x179c2fe883910fe 0x1842617c83b04f6 0x29543df8c318bba 0x112c3ea8c2f0a3a) (w 0x21fa61ac8010f86 0x22246194c3784f6 0x168c337825f038a 0x30bc61a851d0c26)) (q (w 0x183c41d82170faa 0x20dc60e81d704f6 0x75e60f87c31002 0x146c51787090aed) (w 0x20d40c681d68c1f 0x3074610883e83af 0x307e20288ac8fab 0x2f4c28c865b0981))) (q (q (w 0x1a44392893b17b6 0x200441f827b1642 0x20f45c687d5183a 0x2f6e0ce85148cb7) (w 0x9ec2c689eb1641 0x30745c6865b1076 0x200441f830b107a 0x27ae04788c68cb7)) (q (w 0x208c548c4311521 0x5d447b808f0ed6 0x13643b548f78276 0xf2c2878431180a) (w 0x301440044d99002 0x16cc4ee8606971b 0x247c4b485850b16 0x1d843498695041a)))))) (q (q (q (q (q (w 0x2e34185827b1642 0x305c3eb87d517a6 0x196e32d8801107e 0x20ec41f8bff0a1d) (w 0x200432d87d5120e 0x30243c4465b83ae 0xd1418482e30f4a 0x75c13d88d10ec3)) (q (w 0x200460b87d7107a 0x234637a82708fab 0x1dac5ffc4310a1d 0x1f5c047807f1046) (w 0x112c4008339118e 0x30160eb88330c86 0xffc0ba83a91719 0x143c4118413011e))) (q (q (w 0x112c19c87d709b2 0x162c5e08b0489b3 0x2e3630886130bb6 0x1e9441c8a551805) (w 0xbdc561812d0a36 0x85c28e8b8d0606 0xce43eb84d91076 0x1a0435c8707180a)) (q (w 0x196c0eb88010c86 0x143a26cc44b0faa 0x272437f835f168a 0x9ec41b83450606) (w 0x196c0eb83390fae 0x193447b4ac38896 0x75c5e483090f4a 0x200460b87d71066)))) (q (q (q (w 0x2f2247bc4d90d22 0xce43eb84d90d22 0xe643614c038896 0x97c2d985b503e6) (w 0x162c13d8915155e 0xc145c686130e1a 0x17f46018303060e 0x1f5c10b87190bce)) (q (w 0x112c32d88f70672 0x1a44561883b1002 0x24ec26cc7d509b2 0x18342b482ba8e1b) (w 0x5c417b47d5920e 0x1f5441d8217119a 0x223434086130606 0xc0c13d83450d22))) (q (q (w 0x305c3eb870d0c26 0x5c626c865b1002 0x16d2159c2b30ae9 0x1a544b4870d8eb2) (w 0x162c41e88010ec2 0x1f5c13d81d702e2 0x2ad425f4171982e 0x17d23eac8370ec3)) (q (w 0x1f5448348f7937e 0x75c32d84d902e2 0x75e0ce851082e3 0x23320b8c66502e1) (w 0x1e7226cc2170cda 0x133c424465b85aa 0xd842a4466d90d2 0x1884320813c8fab))))) (q (q (q (q (w 0x1a941f1860a827b 0x1212138c2cf04e2 0x102a320c3470696 0x1a3418e4aaf86c2) (w 0x18262678608863b 0x188a2d0c5a10b09 0x22c09e468d859e 0x15842fc4ac3810a)) (q (w 0x1064276456186be 0x1da2276c363092e 0x15225c6c425083a 0x2243bf4c038abe) (w 0x305e0408966980b 0x1a0e34186e90f01 0x5da374c1c50fa9 0x3c5d347d5811e))) (q (q (w 0x1b6423b84b8974f 0x22ce45985b6983b 0x244a610c3dd143d 0x1aac1b94913839a) (w 0x30ce18b8628985f 0x280c4608c1d1549 0x1b3c2588480983b 0x12c64608a03154a)) (q (w 0xcca61ac4210d39 0x1d8a61cc1cd06d2 0x2bf261dc77705aa 0x292a2bdc0670af6) (w 0xf442c24a4b84f6 0x30c23780e095fb 0x1de4267876c8187 0x138426e86a681c3)))) (q (q (q (w 0x138609d8c1c89bb 0xb9261ec13b1549 0x9644634c3f8cfa 0x230458481310c62) (w 0xbda620c13b0616 0x1a5c344834504b2 0x310e28084b88d13 0x311641980f70fdd)) (q (w 0x2542623c1350d39 0x7ec3114c498c62 0x4d461a41fb8c36 0x124c24b8c1d1142) (w 0x312e1c98372986b 0x228449683db0975 0x2f8a1edc4cd145e 0x104c0554be38286))) (q (q (w 0x313e0378162989b 0x54a628ca8917bd 0x1f9a629c0070012 0x1c40af4c558276) (w 0x31661958c4e98af 0x46a62dc0df02bd 0xca40b04c5d81ba 0x133447d4c5f81ba)) (q (w 0x318e4cd886498c3 0x3ea632c3870a91 0xaac490463d8c7a 0x2ba628c8ae89243) (w 0x1efa633c58d1059 0x196c3d84c69863e 0x1fac16a882e8cb7 0x1f4416a8b8698d7))))))) (q (q (q (q (q (q (w 0xcac1948ae098db 0x31c606f811e98df 0x31ce14d84430b8d 0x23ea503c191140d) (w 0x132c3534c75902a 0x80610087c898ef 0x936197824d02bd 0x2892125c24b0151)) (q (w 0x158235dc3610d76 0x30d45014561956a 0x30d621f869c8f93 0x12f252fc21714bd) (w 0x2de21dbc139076e 0x19e44a84c79839a 0x22fc3bc467989a2 0x203a45fc7650eea))) (q (q (w 0x23c3ff4951918e 0x31f60c08a0098f7 0x12c263fc3d10361 0x1f02258c49b01d6) (w 0x3206008800f0016 0x16dc1318559151d 0x210c6404a8f84fa 0x320e254880c9903)) (q (w 0x32163cb84a910d1 0x1d6a641cc830f05 0x20c2643c18b030e 0x319c3054c8998ce) (w 0xf2c4ad4c8b9062 0x2adc5658aa4991b 0x32464d18b88991f 0x5dc0b9808f1595)))) (q (q (q (w 0x324e20e88a29597 0x152a4a8c9511095 0x4ec4254c95890e 0x4ec3b24c97901e) (w 0x5dc0b9807f0eda 0x41c08481aa9933 0x1e6e047879a9937 0x3276407821710cd)) (q (w 0x23f253fc3cf14fd 0x22a453b8ae517ea 0xe0451a8b0f115a 0x2b625fac5650a56) (w 0x327e1c08a7708d6 0x20346318b330f61 0x3c0058b909667 0x31ec09d88249723))) (q (q (w 0x32860bb8173011e 0x184c2f185a31649 0x2c0c40145e38c22 0x328e0978802964b) (w 0x50438b4ca58f3e 0x2a3e00f8a8e994f 0x7a24d2c54f1349 0x153c4594ca9806a)) (q (w 0x32ae21289d09167 0x98c09b8133151d 0x9f4212896702ea 0x2304318818b00fe) (w 0x195c38c8915134a 0x22043d349a59132 0x16343a84a8f9402 0x32be0d38588995b))))) (q (q (q (q (w 0x2002458c8b104c1 0x112658c7830936 0x9441f840458412 0x30e15e80c28413) (w 0x2c2a128c32718dd 0x13c463e42bd89ea 0xede27b83b687e3 0x2642277c4ef144d)) (q (w 0x65c289499189d6 0x2c2e0cb8510944f 0x304a278c4f115f5 0x13f455b41ad835a) (w 0x13e627c8c38956f 0x25f2275c4eb0cf1 0x60427544f589ea 0x19e61238ba689d7))) (q (q (w 0x2142120c241045d 0x127c3ad497d8b1a 0x3ac500449f8eee 0x1906320881295f7) (w 0x2012609c24f1709 0xa8261cc8010932 0x2bec3d842a1800a 0x2bee41e8795101a)) (q (w 0x31be42a8499107d 0x31f629b80231375 0xdc2474c36111d1 0x26cc21a4cb38d5e) (w 0x254c1018bf4886b 0xbd2101cb0f12f6 0x235c21c4b0f825a 0x32d60f88aee97eb)))) (q (q (q (w 0x1efc5c384991769 0x19363268afa970f 0x202257dcc391019 0x2e125ecc80f17b2) (w 0x41c4934c39834e 0x32e60ca8782996f 0x23ea65dc413155d 0x2a2435348fb9042)) (q (w 0x15642ca874b1036 0x16dc2da854f16fa 0x140e281850504f6 0x6bc44e85cd0d49) (w 0x218c2108423060e 0x2ff44518c371042 0x2f6417082dd031a 0x26ca282c3350002))) (q (q (w 0x8fc47d830b0ffa 0xb7446a85b30842 0x1c6461b85ed05c2 0x9ec25284a11132) (w 0x128444c87190a06 0xcd40008505094a 0x24c5c445038672 0x23ee1e684c68a0b)) (q (w 0x13342118089188d 0x228c4b38aa50b9a 0x5da4d9c89d1406 0x107404788d50c86) (w 0x1e144d94b8984f6 0x7c459849b38f16 0xddc47f835e83e3 0x1c642e481f097b3)))))) (q (q (q (q (q (w 0x7c61818899113a 0x26ca612c1051849 0x30f442249b385c6 0x30f45804cbd9012) (w 0x26ce65e89b31906 0xb8c47d8b890f0d 0xcd400089b301c6 0x30da4d9c0e3008e)) (q (w 0x30f441241f183e2 0x7c465e4b898ffe 0x12640f84cbd8932 0x32fc649882a997f) (w 0x126465e84c7079a 0x38c4d9810502e2 0x26ce19a80010a06 0x189c63bc42318ed))) (q (q (w 0x12a4072850d0a12 0x32fe62c80ae997b 0x2660c19700d6 0x1b646214cc383e2) (w 0x2264460843d11aa 0x2d84580848d0276 0x9ec27f8cc31906 0xb8c3c84b018002)) (q (w 0x2a1c2db4b019602 0x295e0498a56950f 0x21bc17082dd16ed 0x235437d8b310842) (w 0x22643a98c370e32 0x1294437c54f04f6 0x33020f8c1f10942 0x104c4158b778126)))) (q (q (q (w 0x26944518c930ee6 0x22924d2c81b0002 0x1eb25bbc41316ee 0x413d84f3134a) (w 0x1b6434484d889e7 0x295c25c894510be 0x104c28088a516ee 0x226446a44d99012)) (q (w 0x1364415468984f6 0x123421e8689083a 0x4ec279849902e2 0x2c040f88809108a) (w 0x26cc00082bf04f6 0x226cc503066a 0x1e6c41541f183e2 0x13ce26383a9079a))) (q (q (w 0x2f64415841d0d11 0x5c4246848f089a 0x7c442b84f30932 0x428189b309b2) (w 0x316c1af41f1866a 0x24c65f842f0856 0x6340f844d980d6 0x138463b850c83e3)) (q (w 0x1431f80fb0932 0x2240418cbd0c4e 0xf6c3728631118e 0x4ec61e88991182) (w 0x3ee0828926800b 0x21bc25085cd1139 0x13ce13d88b30846 0x140e06b81970235))))) (q (q (q (q (w 0x12286c4f30001 0x2cc404881b057e 0x251461b4005908a 0xb8c0cb87908c7f) (w 0xc0c4a288a502c2 0x13140638c371146 0x21f407d817090df 0x13fc002886f0932)) (q (w 0x7c419a850d0dc6 0xca400840058002 0x35c01f8c5902c2 0x160c6800481f7) (w 0x7c624c848d02e1 0x132c21186a515ed 0x228c1ed8307060a 0x20aa194cc371406))) (q (q (w 0x1a24209841d13a6 0x1436002800109e6 0x13cc404881b0651 0x50431f43298002) (w 0x3440f88329108a 0x49c27986e30192 0x14340008335000a 0x65c26c4005831a)) (q (w 0xca60cb8c5883e3 0x1226cc22917c1 0x235c1c540058672 0x14360278b6289e7) (w 0x318231fcbfd10d1 0x228423285530aa2 0x1b9421289ef0b6e 0x2f12344c8990e32)))) (q (q (q (w 0x1e5407282df039e 0x23c044882f03e2 0x216c40f8883118e 0xc1c02387e304f6) (w 0x1ddc424880d060a 0x18c440f88490d12 0xc1c32b89151182 0x281c3d88c37060a)) (q (w 0x7c63f1827b101a 0x21b42bb85331389 0xf44417886518c6 0x7c426383a9079a) (w 0x230451786bd0e12 0x218431f87e304f6 0x1419a880d0fc6 0x154c4cd8bc683e3))) (q (q (w 0x73c38981af04be 0x231c1ed80830dea 0x2ff4059881f0276 0x230431888990e32) (w 0xc141838657122a 0x1f8c13d880d186e 0x2194631860e8a67 0x20f4534882f0796)) (q (w 0x221c26283a908a6 0x230435e85331092 0x218419a81f10e2e 0xc1c31441f1800a) (w 0x1b6456784b88a67 0x22c505463f9182 0x7c619c81f08d13 0x20f455280f50f91)))))))) (q (q (q (q (q (q (q (w 0x38c31f4713903e 0x1344389863f954a 0x50c0a587b11092 0x7c40238127000a) (w 0x108c24b88a28e27 0x9fc14089208f93 0xc1405b81ce90df 0x30dc52f89c5060e)) (q (w 0x207c3f18c6304f6 0x203432b8633187a 0x147c2c4833910ca 0x18c032804710c2) (w 0x140f888490e26 0x2ccc13d899690fb 0x20343d883090fc6 0x21f40a287d90672))) (q (q (w 0x1403280630e26 0x307441e471383e2 0x2124268863f0fb3 0x49c09f81490f62) (w 0x7c400287130e2e 0x1a9c286862689a3 0x1f6446380f50996 0x1f2431886d91106)) (q (w 0x207c41e88c107b6 0x212440680b3024e 0x143406489548a1b 0x134400287130e2e) (w 0x454437450d83e2 0xc243268a070dde 0x504246880d0f62 0x32406884d10a1a)))) (q (q (q (w 0x1415f87130e2e 0x160c681f1024e 0x308a033c0670e99 0xae43ef41158886) (w 0x482268c2a703e3 0x17430e43a18742 0xe841c6450d80ca 0xe862238c34871b)) (q (w 0x18fe27d833502e1 0x13ec0b8464d965e 0x28ac52786128e27 0x2c9a3a6c7c306be) (w 0x17cc3a68157066a 0x123c226837f0a22 0x1f0c31f8109091a 0xcd4629464d8c9a))) (q (q (w 0x13ec41d464d8c9a 0xd7c1fa84c68f93 0x123c2f9844d06fe 0x1f0c31f8109091a) (w 0x1f6649d864d8c9a 0x1f7e27b84fd1049 0x4243f1c48f0706 0x147a326c64d0fb2)) (q (w 0xf2c4d0895b070a 0x55c30847d9800e 0x21be0848614907b 0x10cc21c487d8c7e) (w 0x123c287844d06fe 0x2c6a1bfc7c3141e 0x242c43e837f06b2 0x18fc084864d0f86))))) (q (q (q (q (w 0x193627e882886ff 0x1a6c247844d15c5 0x229627e882a9053 0x20b43ff86fd1061) (w 0x2a7c13d84fd117e 0x143c0bd84130866 0xd6432687c30a22 0x193441483391272)) (q (w 0x18fc084837f10fa 0xf2c2c3437f866a 0x6fc293864d045a 0x27cc1e28b2a8b0f) (w 0x147c00385871052 0xcd431f810906fe 0xdfe31f8b2f0672 0x13dc42245879276))) (q (q (w 0x21f627b884a9053 0x161c084837f0fc5 0xdfe27b88428213 0x20c22c3c4fd0f79) (w 0x13dc3e047bd89fa 0x22fe28787c28fc7 0x237a46bc4f71005 0x13ec41c492189f6)) (q (w 0x24f44df8a7c924f 0x3449d89071442 0x265e0a584c692ab 0x266e4e78b110919) (w 0x41c4cd84290a1d 0x18fc3e1837f0fbe 0xa3426047e38fc6 0x266e0a8844d051b)))) (q (q (q (w 0x161c4d2c7c30a1e 0x32dc31f81090f8a 0x146c52847c58c7e 0x27be27b88469367) (w 0x1f163e281090fc5 0x131c226805d16d1 0x1f0c48583cd127a 0x6f412785e28fc7)) (q (w 0x283c22682bb0b4e 0x1f0c2878b19049f 0x131c0a2819e8b4f 0x17e41d18749078e) (w 0x2ad428785110866 0x1f0c48581050b4e 0x169e31f87c50fc6 0x123a127cb1b049d))) (q (q (w 0x1f8c2d3850f09e6 0x1f1431f81090f86 0x21745fd880689e7 0x10c40a8877110b2) (w 0x52c3e189d30826 0x18fc49e84c7089a 0x169e3e283cd09e6 0x28522f1c3c70981)) (q (w 0x16c438c87070a36 0x13f441647718b1a 0x1c9421e89aa8fc7 0x16c41d487190982) (w 0x16342a785cb0ee2 0x113452347258fc6 0x25345a28a699456 0x1f0c28784130e4a)))))) (q (q (q (q (q (w 0x18fc392c7bd114a 0x3052279c5a709e6 0x1f1427983d10a3e 0x1234181899c89e7) (w 0x2e8c34c8105068a 0x21ac43a82e30e46 0x5ec209843102a2 0xdfc41485110a1e)) (q (w 0x1f0c31f87df0672 0x1e9a2d3c4f31292 0x2e8c18d819909ee 0x1a6443582e3068a) (w 0x10c40bd85b10e46 0xce428785110826 0x16342a787df0f86 0x2b3e236811c933b))) (q (q (w 0x21f4414899d1291 0x169e27989ef0b4e 0x1f0c55a8151117d 0xd844ef86f8933b) (w 0x143c24484130df3 0x21f4515858d08d6 0x146c2d385f5133a 0x198c1bf882913de)) (q (w 0x13cc3e1863f0fbe 0x123406986108b4f 0xd1408282cd0606 0x278434c8ba3038a) (w 0x21ac2a7872305c6 0x14444a4817b10ea 0x8ac1b085a9156a 0x10a40a88a490452)))) (q (q (q (w 0x162420884130862 0x1d7c4d1899f0afe 0x1f7c1bf85a7079e 0x18fc3e284f31052) (w 0x26aa115c51f0f86 0x2c12279c58d1302 0x10e21f4c35907d2 0xcd446b4439968a)) (q (w 0x1d7e1e389968b4f 0x225c51981ab12f5 0x114c4dc47c58702 0x1ffa3afc75f0b0e) (w 0x178c507487589fa 0x225e5a985488bc7 0x130246bc4fd0ed1 0x17d24c0ca0f07a2))) (q (q (w 0x2e6c26349ab8e3e 0x16d43f1858b07a2 0x1a542c3896913a2 0x4240bd8b21196e) (w 0x1f7c48388bf0826 0x24e413d833510ea 0x26e63e185110672 0x2234181871903e9)) (q (w 0x10cc54f88cd0cd6 0x1f8c2f18217089a 0x193448384130f86 0x2fd20fac27b0fbe) (w 0x16140cf8a4f020a 0x113403181450866 0x7d41e884c1098e 0x1f0c0bd8cb70b0e))))) (q (q (q (q (w 0x1f7c3268907117e 0x24e419a88750212 0x14444dc87bd0672 0xe8c44b41f58f86) (w 0x11340a8466b86fa 0x26e627d876a9273 0x13ec40049e184fa 0x22fc51b81509003)) (q (w 0x8ac2958a350f86 0x15242a685169457 0x169c165886b02f6 0x21f424783390a22) (w 0x8ac20983811456 0x1f0c45f81f50862 0x28d60bd8a7a8b4f 0x7d22d3c5a70c7d))) (q (q (w 0xc0c4b5463f9456 0x18444358a2b8b16 0x327c0bd83390c1a 0x104c115863f0a22) (w 0x169c45f81f50862 0x1014443463f8f86 0x1d244aa88ad1242 0x10b411581090a3a)) (q (w 0x1f0c45f81f50852 0x169c31f893b126e 0x1844515860c8213 0x21ac51a81090ad2) (w 0x24ec49b81510672 0x10c420985a70c7e 0x4263e188bf03ea 0x7d608484fd0fd5)))) (q (q (q (w 0xd4c3af83871159 0x283a115c64d120e 0x104c37e44fd9542 0x113421988d70fc6) (w 0x1f0c326890709fa 0x93c3e145a782f6 0x17143428928849f 0x184c09385c90606)) (q (w 0xf9c52784c70c1a 0xa6c3e18aeb06be 0x131c1818aaa8b8b 0x18fe1a983e70e9a) (w 0x18fc37ecb4506bd 0x146c2e3872f0c66 0x1ef412785c5114a 0x7d414d85110b4e))) (q (q (w 0x113421e851d0fc6 0x22fc3e1890709fa 0xe8c2a245a78c9a 0x241c115835f06fa) (w 0xc42a5422b8c9a 0x10e43af8ad3070e 0x14742fe87250456 0x241c27e844d0866)) (q (w 0x21d43e188bf0c9a 0x2964263422b8b4e 0x2bac1af83e7149e 0x171632689070f86) (w 0x2c081803d0241 0xc9c19280c3033e 0x1d7c3a685f5098e 0x1444219835307ce))))))) (q (q (q (q (q (q (w 0x1f0c483864d117e 0x93c2e286fd167e 0x169c43a822b0f7a 0x241c27e844d0a3a) (w 0x161a061c8bf0c9a 0x298426289810192 0x8ae483869b091a 0x93e4a682d503e9)) (q (w 0x5340cc82d31749 0x27cc2c2806305fe 0x93c21c83e7149e 0x8ac229844d0866) (w 0x193448387c30a22 0x30e06188bf03ea 0x7d608484fb0fd9 0x8ae061828d117d))) (q (q (w 0x216442b854f09e5 0x54442e885b074a 0x80c115843d089a 0x1f0c45f84130a3a) (w 0x148c0a8422b8186 0x10a44558acd089a 0x8ac2f989a4849f 0x1f0c06188bf049e)) (q (w 0x8ac485899a8457 0x8ae3e180c3117e 0x1302127c5cb1209 0x147449b842d183e) (w 0x30c3e188bf0456 0x10144cb8920851b 0xf344cb42ff870a 0x114417f88ac864b)))) (q (q (q (w 0x24dc0a8842d051a 0x8ac3e188bf0a3a 0x1eec279428d8186 0x22fc209854f0ee2) (w 0x1f244a7824f120a 0xa3438943a58456 0xa3611583a5124e 0x24544b489ad04c1)) (q (w 0x27842e0872f0e56 0x268403c809d1266 0x1c4c38282ff0356 0x1f0c45f84310826) (w 0x10f41158bd3110e 0x147c28c80c31156 0x253c127828d06ca 0x2a127c22b0186))) (q (q (w 0x79c145825313da 0x51c19b82fd00e6 0x1c1c2ba820d0e26 0x15142a685b10e32) (w 0x131426083a9080a 0x10c42098109127a 0x294c2c681510852 0x23da039c7c3126e)) (q (w 0x544039828b88a2 0x14741278937120a 0x10a42d2822b0f92 0x1ce06187c3117e) (w 0x1c1c38c828313a1 0x13041d4851b142a 0x241421889b90826 0x1f243e180c3117e))))) (q (q (q (q (w 0xa2c1158073124e 0x24dc06188bf02a2 0x2b243e1824f0456 0x8ac49b8151049e) (w 0x1ce06187c3117e 0x8ac4a782d503e9 0x24a434285c6849f 0x5344cf85190536)) (q (w 0xbf409381f51002 0x10f4308830302ae 0x2f4c4558887098e 0x93c53d87490bb6) (w 0x8ac49b815100e6 0x30c45f842d0852 0x13dc3f740738f86 0x1cc4a482d50212))) (q (q (w 0x1f7c64f85f48187 0x1be424441099276 0x20a42fa851b08d6 0x21f44f7858d0212) (w 0xdfc49d81510826 0x27920fac7df0f86 0x17d42358489080a 0x5440fa81090a3e)) (q (w 0x24ec3e180c30a1e 0x426039837f0fbe 0xdfc3ef899d0185 0x30e2039c0730212) (w 0x1f9a061c1ab0366 0x4263fb879d12f2 0x1f9a0fac5630bf1 0x15fa115c7fb0a2e)))) (q (q (q (w 0x5fc3ae424f87da 0x2043b6428b8312 0x2e240398c3d12ce 0x4ec25c428d80e6) (w 0xb4c3c142ff80e6 0xbfa1d2c19906ff 0x1e32279c8810dae 0x209a0c1cc870306)) (q (w 0x63442844f7831a 0x13f60bf87a689f7 0x2c4a2a2c1850ef5 0x1cc5178a03123e) (w 0x73433782648aeb 0x634420426580e6 0x15160bf85448b0f 0x21022d3c41d1049))) (q (q (w 0x6243b445c593d6 0x6340bf87a88c7f 0x35c07f811c8c9b 0x1dcc0e687628cdf) (w 0x1be60ec8c028d0b 0x78e1c381e30a95 0x214a37ec97d10a9 0x6343f84705831a)) (q (w 0x1c4e0398a048e0f 0x5ca392c9c7105d 0x1cc0bb417380e6 0x11f6039847c82ef) (w 0x5d2284c0730a11 0x1cc0bc417580e6 0x64e039819282f3 0x12e225dc0730975)))))) (q (q (q (q (q (w 0x1cc25b44b980e6 0x142e039850a896f 0x120a283c0730a0d 0x1cc242448380e6) (w 0x12060398480890b 0x11fa25ec0730979 0x1cc46a447f80e6 0xffe03983fe8e57)) (q (w 0xff2200c0730801 0x1cc20143fd80e6 0x1d3603989668807 0x250a3afc07312bd) (w 0x1cc31a477180e6 0x1eee0398a028c6b 0x22623dec0731401 0x1cc3e347c380e6))) (q (q (w 0x195e03986568f8f 0x28ba3a9c0730ea5 0x1cc46047c980e6 0x186603986188fbf) (w 0x2bd23f1c0731619 0x1cc51f480180e6 0x215e0398aa49053 0x1b9a43ac07315e5)) (q (w 0x1cc00046e780e6 0xebe03983ae8003 0x228a43ec0731611 0x1cc56b489980e6) (w 0x22960398aa89147 0x2d2a199c0730665 0x1cc1a848ad80e6 0x228603988a086a3)))) (q (q (q (w 0x5f244ec0731139 0x1cc473417d80e6 0x1d460398750917f 0x1bba3a5c0730e95) (w 0x1cc4e146ef80e6 0x235603989249183 0x21fa46bc07317f9 0x1cc307487f80e6)) (q (w 0x239e03989c48c1f 0x244a270c07309c1 0x1cc1ed490580e6 0x4c6039813087b7) (w 0x281a483c073182d 0x1cc620491380e6 0x12c603984b09243 0x2f2a492c073186d))) (q (q (w 0x1cc458492780e6 0x24ce0398cac9163 0x326249bc073151d 0x1cc647493b80e6) (w 0x25260398aca9287 0x19024a6c0731941 0x1cc543464180e6 0x160398004929f)) (q (w 0x22ca4aac0731925 0x1cc48648b380e6 0x257e0398c3c921b 0x1f7a039c0730fa9) (w 0x7343af47d59892 0x259e36784828ebf 0x211a323c6470909 0x24b425c4979842e))))) (q (q (q (q (w 0x22045db497d8c8a 0x1d7c41c499782e6 0x1fc3b5475f8fda 0x267604081769337) (w 0x100247ec3bf11f9 0x1ac0af48e991d2 0x128c25386a6934b 0x24dcc74f135b)) (q (w 0x27165e489c38672 0x25824e3c093081d 0x1bc0d04107820e 0xf942da41a1815a) (w 0x108437287190a16 0x2786047840092c3 0x17d4166833501a5 0x1054266850a81a7))) (q (q (w 0x27be1f3843693cb 0x189a500c12d02e9 0x230c0bb4a0381ca 0x190c372873e9187) (w 0x281e039841d140b 0x283e23080bd0d39 0x7ea12fc1f304bd 0x2d4024823d002e)) (q (w 0x5dc05080a302ea 0x232a00bc2af00fe 0x2d4028801f03e6 0x5dc0ba826304c2) (w 0x12615788b7122a 0x2d400f80510c4d 0x1cc0ba826304c2 0x7e0478643111a)))) (q (q (q (w 0x166a039c1a10161 0x1b0a050c2171642 0x97c5f240a383fa 0x1a6402483448343) (w 0xe7c53180d28093 0x7ee247848d0bf2 0x189411ec2cf035d 0x71c0e5820f042a)) (q (w 0xe7e48a826304c2 0x5e4361c8b70cad 0x1f0c3a385d49197 0x247c3e445d58616) (w 0x28be2ce85849457 0x20a2272c6e109c9 0x24ac2004a35842e 0x2f22495c41d0e7e))) (q (q (w 0xf045174a378636 0x21de13e8876945f 0x104211cc2390c51 0x110c38941a98352) (w 0x29263678110947f 0x12f2527c4430979 0x22dc0ba46d78dae 0xea45274a598d7e)) (q (w 0x8fc11b82f694c3 0x29ee0cd851094c7 0x270a543c4430909 0x2d942f84a8f811e) (w 0x11565a384549543 0x24c61ff893114f1 0x49c52cca5907fd 0x2a9626084c50752))))))))) (q (q (q (q (q (q (q (q (w 0x2f5440489050fcd 0x2aae3e186909553 0x2b26450895d10ad 0x24de49b89971005) (w 0x265e2bf83e714e1 0x14d2538c9690c31 0x110c1d74acb86ce 0x2b5e14185b4875f)) (q (w 0x234e30c896911a5 0xf741dd8669043d 0xbfc25e823500aa 0x18cc36c82f905ea) (w 0x4ec2e3872f0e5a 0x19a60c289fc85f3 0x1e8a396c6cf0909 0x18ac3e4472f82fe))) (q (q (w 0x12f41db8c468c57 0xd8c49684d509a6 0x1e643e488db06d6 0x110c3cc83470762) (w 0x23c0bc43638762 0x5e41fd848486d7 0xcdc00044d3897a 0x236e4cd81748f33)) (q (w 0x2b8e04a80390161 0x49c33280e310ad 0x5c45f1803d0246 0x56412587be807b) (w 0x2b8c000424b81ba 0x494015824a95c7 0x2f8c01c803d0246 0x3134278403d82e2)))) (q (q (q (w 0x133c09180e30056 0x19940ac8613107e 0xe40a38833024e 0x2f8c01c812517c6) (w 0x92e51c8b1482b3 0x20d40b882fd02b1 0x31a201ec03d1616 0x44c09141598646)) (q (w 0x65c01f812501ae 0xbf4015812285fb 0x57a17ec03f032e 0x17e448c4af381ae) (w 0x65c0924919840e 0x1c44c24af5807e 0xc448c80a90416 0x65c41b81230226))) (q (q (w 0x35c06f82fd007e 0xcc1d3420b95ea 0x1c409181b106be 0x2c4055820700d6) (w 0x2bd406f80d70416 0xfc0cb883705fa 0x2c40ac8c4e8163 0x81e0cb803d0896)) (q (w 0x81c3df80dd02c1 0xf422580b102b2 0x14f42f8403d832e 0x56601e87888163) (w 0x28ea103c70b0c31 0xbf62c6820b8f86 0x215c18b83130495 0x1e94097824b924a))))) (q (q (q (q (w 0x204c1698789007a 0x266c097c7ed0cca 0xa2189c7d70106 0x21cc45a84c108da) (w 0x20dc1e58b551342 0x92c09489888053 0x204c014883b11ce 0x1e2413d852b0cca)) (q (w 0xb4416781cd05a6 0xb4c3c4803d0f4a 0x20c4cd80790fda 0x1f5c04788230112) (w 0xb22014c3131066 0x10c45ed424b853a 0x5d40958a388627 0x1fb433288130ebe))) (q (q (w 0xf43d283170c46 0xb3c33887890c62 0x98c48182d305a2 0x734295866504f6) (w 0xf601487d70fda 0x240c16883170479 0x4ac312827d0cca 0x18c446d80b51026)) (q (w 0x3cc0e682630ce2 0x1dac13e80290ebe 0x199429587d7007a 0x66428a412b8fda) (w 0x5c2098425106a 0x2eec09587a51206 0x14ac33288130ebe 0x98c33886310c76)))) (q (q (q (w 0x73401e876b04fa 0x5e01487d70fda 0x1dc43d282d302b1 0x1f5c13d87ed0cca) (w 0x103c1df896c8053 0x1f5a01ec8b5081a 0x2ad448b412b825e 0x208c0958833007a)) (q (w 0x1fb403c808f0106 0x5c41c87d7106e 0x195a00bc029107e 0x204c00b80298092) (w 0x5e3eb827b0cca 0xa2095c4250a15 0x204c13d80171336 0x273200bc7d70cca))) (q (q (w 0x107439f4029885e 0x18442ed8150825f 0xa0c65541598a1e 0x112c19b8016847b) (w 0xe9e35e87de802f 0x110c225c3b10979 0x18ee3f787eb0fee 0x261a305ca2b0c15)) (q (w 0xbdc02680190426 0x1f7c318885702ea 0x1a9a338c7c911e2 0x24c23afc493092e) (w 0x138c450476b8102 0x1e26184887e89c7 0xda43d2c9670fbd 0x182e185860a8f7f)))))) (q (q (q (q (q (w 0x13123ebc5cb0ea1 0x15da3f6c4c11672 0xb544064207840e 0x20d60bf87b09067) (w 0x20a241bca450cad 0x18bc525483b8536 0x184c12185808c5f 0xc1c60581748487)) (q (w 0x22dc07982cf05a2 0x20fe32b874d10fe 0x28e417a83050c45 0x2fe434648db82de) (w 0x18cc14988db10ae 0x21404582938cae 0xd1441f830705a2 0x2f0241fc7c30d22))) (q (q (w 0xf2c60a48db8b1a 0x3260648658922f 0x2f2232cc0e912bd 0x65c59a462f8c5e) (w 0x24c650884369233 0x30924b3c3cb10e5 0x4fc0ae496d8202 0x261e0478402930b)) (q (w 0x21e6141887914f1 0x208a4e6ca1d0ea5 0x2094416882b022a 0x6340c2878c9423) (w 0x255e4ab884e943b 0x1d4c3668a9b0901 0x274613d89d09477 0x1da522c369150d)))) (q (q (q (w 0x914117407787d6 0x2ad40a840ad815a 0x9165b385f4845f 0x26921f5c3c90b09) (w 0x5ec32688cf0286 0x21360c6884c950f 0x27ba54dcb8d1705 0x2a446749ef8746)) (q (w 0x28f43a04af582f6 0xec452c4a3d92f6 0x1b0c4634af790a2 0x231e26784e08d87) (w 0x16c2580c3990145 0x1432584c391072a 0xf9c207450d800e 0x49c0af43e78822))) (q (q (w 0x7a46548a5c961b 0x1fc24f899a83d3 0xbfc2de8608893f 0x266e04c840e8c13) (w 0x1cfa52ec4990a11 0x149c33c4b118932 0x24d64e389348cf3 0x26022f1c93d0bc5)) (q (w 0x1c49a493d927a 0x26061a58a0e926b 0x24c21d0c34b0741 0x8dc050493186aa) (w 0x9c619e82708143 0x12c24e3c5e70009 0xd644984187830e 0x7ee08281fa8963))))) (q (q (q (q (w 0x1032498cb1707fd 0x2312363c8730d8e 0x2eb4651430f861e 0x1b9e2c686e6918b) (w 0x21045d7813b0ed5 0x255c4e6476b87e6 0x1dac3b749cd909e 0x17403084c68ed7)) (q (w 0x2c4e65c8804941f 0x1fba58ac43d0971 0x59a58bc78b01d2 0x53e0a9814f00b2) (w 0x20320b3c24d02c1 0x1ffa126c78305c6 0x112a58cc8250276 0x1dac402444b8276))) (q (q (w 0x19323b5c82710a2 0x1f9a58dc17b02c6 0x2bdc41348339066 0x18c40ba4af79082) (w 0x2cce16780d8964f 0x21fa502ca0502e9 0x68c0914b358506 0x2ce626788308347)) (q (w 0x25043cf831b101d 0x53e0a781608637 0x11f24a0cb391049 0x10746444b3986d2) (w 0x162259fc5b70b66 0x181233cc57f0cf2 0x3dc3fa4b47879a 0x1cfc20c8bde9697)))) (q (q (q (w 0x8cc58f4b558a12 0x2d8e17a82f300a2 0x26125b4c5cb05f9 0x1504069498581ae) (w 0x2dde082848f091a 0x1fda5c1c5130515 0xec41ff498d931a 0x26ce1b489b29713)) (q (w 0x5ca5c6cbad1949 0xc243d1497d92fa 0x1fac53c87629737 0x215c3ef80f70c62) (w 0x2e8e10b813094f3 0x21e25d2c2d30f15 0x6243b148798312 0x2ede0c4876c975b))) (q (q (w 0x2b5a5e0cc550fdd 0x9ec2da4bc7883e 0x2f4e63e85349797 0x2f56417895510a5) (w 0x142c447849709b9 0x2f6e171877a97b3 0xb443ab8c110c45 0x3c414c4be1859e)) (q (w 0x7f40f985368533 0x90e2cf82428a6f 0x2f8e405851b1011 0x2262596cb2d0fed) (w 0x85c45e4be58932 0x100e35e840297eb 0x25fdc6670441 0x2042004bfd813a))))))) (q (q (q (q (q (q (w 0x304609d84bc9807 0x29c42db4c158886 0x8fc51683b894e3 0x1fc0244a2d87be) (w 0x2a0e0418a82982f 0x22ba13cc279182d 0x2b2457c85112ae 0x22645c540ad8482)) (q (w 0x2c4442742418fbe 0x1e5241cc83910c2 0x32744144b11830a 0x305e13c86569717) (w 0x40416680091355 0x11bc1af49ab866a 0x4860908b450bea 0x4040f483e70be6))) (q (q (w 0x76c0f2802d0672 0x11be4d58027006a 0x2e2a4d5cbb910ad 0x2e2e09389ab0616) (w 0x307640288d710a9 0x103c1b080eb0905 0x104c3b28097183f 0x201465888990326)) (q (w 0x1b3c23781710f06 0x64e19a87df11c2 0xc1c3118bf913f9 0x1e3416d82df124a) (w 0x122611c015102e 0x1e1435388571506 0x124c24b849b12c2 0xb32541c7c30cae)))) (q (q (q (w 0x103c01a84d189a2 0x309600488990826 0x25843c2874f0ebd 0x126e3e1849b1506) (w 0x226420989931849 0xac01684d09507 0x5419e849b1506 0x419a81710012)) (q (w 0x2dd224dc46f0672 0x1e5c41089fd17f2 0xc1c157830b0936 0x540c98c23124a) (w 0x1f7c318846f02e2 0x64e19a83390002 0x2dcc20986cf183d 0x2ee40bb80791132))) (q (q (w 0x5c43c188051962 0x29c224dc46f066a 0x9ec4fa84130a9a 0xe144d0809d0002) (w 0xe163da851d0fca 0x1ed40038c9b0c29 0x21ae4358a7089a3 0x44fac27b14e1)) (q (w 0x153420983391507 0x38c5404b758fca 0x307e2f3817308c6 0x1acc60f8613192d) (w 0x162c1f1859b0e22 0x126c59085b3060e 0x18c434c87190e4e 0x1f0c3e48303055e))))) (q (q (q (q (w 0x9ec49287df0cae 0x1ed428e85670a32 0x287419c800113ea 0x134419a81e508de) (w 0x143c3f2854d070a 0xf9c090438596ea 0x76c01a802703d2 0xe1419c82cd005a)) (q (w 0x17d438f85f30202 0x29ec49d402d8012 0x1f7c42b8631171a 0x1e5c64b89fc806b) (w 0x1f7c31888d70ec2 0x401681710be6 0x2ee401a41218672 0xce4000802d0242))) (q (q (w 0xd60bd8510805b 0x2016c86f005a 0x1fc3bc412184f6 0xba448a887d04c2) (w 0x49c5c586571356 0x1fb426283450332 0x17d4235817b0ad2 0x17cc1af822f0a22)) (q (w 0xe1436281210002 0x21bc19a802d0672 0x143c2168bff0012 0xac4c9402d9556) (w 0xb443781928243 0x64c2378a1c8327 0x37c08e402d805a 0x64e03780ab116a)))) (q (q (q (w 0x31740c98b570015 0x25c01c864d109a 0x64e080817b119e 0x28720edc27b129d) (w 0x283419641938326 0x5fc3d541e98c22 0xe1601a864c845f 0x19342188ba10c99)) (q (w 0x5fc379442d8516 0x1b4033806888df 0x19e04989d30786 0x21f445085af0c15) (w 0x1b60dc89d680d3 0x126e13d88d31131 0xb7417085ed0869 0x141c2d587d6886b))) (q (q (w 0x181a268c7c30dca 0x141e0fe85ab1512 0x181c2da82af0471 0x1bb415585ce8473) (w 0x141c11c858d0b2e 0x7f42ab8bdf17ae 0x172c3d0889d0bde 0x1d1c39e871909b6)) (q (w 0x8e63a987290f86 0x1d1c11c84a50869 0x172c3d087c30e32 0x8e63d487b109b6) (w 0x1f0c38c87470869 0x128425285cb0f42 0xd3a283c7a90f62 0x8e428387c309a2)))))) (q (q (q (q (q (w 0x8e63d885cb0f52 0xb543cf83350f39 0x6743ae828310fa 0x1ec411c851102f6) (w 0x160211cc7b117b6 0xa0c3ba434f9826 0x141e46b87cc89a3 0x12222d5c8ef096d)) (q (w 0x36c28540b18162 0x15cc2dd88a281b7 0xbf430c870b0b1a 0xe6454b45bb8616) (w 0x16cc16883e10b76 0x11a430c896911aa 0x1634305830b05fa 0x5cc03e8bf88b77))) (q (q (w 0x2fcc1a845cf82ee 0x302a1a8c5ad0b5e 0x245c64645af85b6 0x1d3438582b28d67) (w 0x2e425e42b38c32 0x1f7c36c813510ae 0x1bb61d48a1a8d8b 0x184a1f1c3e31175)) (q (w 0x1074271457b8af6 0x111407784d289c7 0x134e23c8400888b 0x26b2379c955083a) (w 0xac417e471f9406 0x10423b0c0d91512 0x2761e58383013a 0x284a3d0c13b02f1)))) (q (q (q (w 0x131421e84c70752 0x2de42d688e68f57 0xaf22d6c619114e 0x113455242bd874e) (w 0x1fb618489268faf 0x22ee181833d1969 0x235653d812d0ef5 0x16da477c9251385)) (q (w 0x249a4a7c33d0eb2 0xa0c3c0875b11aa 0x15344a7834511de 0x1f0c38c86910bf2) (w 0x1d6c13c89c291ab 0x23bc184877b14f6 0x195c3c288d50d06 0xd0c2db48d5806a))) (q (q (w 0x235646a8782929f 0x1e2a4c9ca370f31 0x29f23eac7d50fae 0x23c3cc47d788d6) (w 0x10cc3c3877b0faa 0x23543c7843114f6 0x1f562878413006a 0x16d439182790f31)) (q (w 0xc9c4e049ab8506 0x1d6c0cf84131356 0x1f5401a850f0a22 0x1e620cfc8d50f0a) (w 0x1dea3c2c785182e 0x1e143ad8a7b1326 0x1e5c46a86570d32 0x67e288817b033e))))) (q (q (q (q (w 0x26723c2c27b1385 0x248a3eac08111d2 0x31ca46ac4cb099a 0x264e3a987290a32) (w 0x26ae3b180810fd5 0x26ba4e9c0e9033d 0x146c5c749d786c2 0xc3414b82f493eb)) (q (w 0x27f607b8016861b 0x15823d0c08f0f41 0x274c5d845618be6 0x280e59387de93a7) (w 0x1c642ab841b129d 0x13b426e441b8f86 0x155e045816f172a 0x1ffa50dc08f1405))) (q (q (w 0x286c41888251242 0x2a260c487729243 0x1d6a31dc5210c75 0x2f0254bc189030a) (w 0x1f7c3188a7903f2 0x110c2e588ac9557 0x4ec18582f4964f 0x13542ca875096eb)) (q (w 0x4e41d984bc89ab 0x111609a84448767 0x2d8a5c5ca511011 0x2d8e0fb829b059e) (w 0x20da373c1810dcd 0x20de41d829b04ba 0xc1c17882330689 0xb4416782c30c46)))) (q (q (q (w 0x17e2178c6330d32 0x2e3e0fd8b7796ee 0x3a5d8cc8510a9 0x2faa142c287050a) (w 0x2122143c6190a36 0x112a5ebc8410932 0xccc4044beb887a 0x54c0b14bf39016)) (q (w 0x153c5bc415391c6 0x16d458085b291c7 0x2ffe03c89829603 0x202c4048c790fcd) (w 0x2e762118b9c9817 0x1ffa39ac73508c5 0x28d2609c80512aa 0x22c0bc4c1f8536))) (q (q (w 0xe1c0ef85489847 0xee01d80a883bf 0x1d4a612c5191159 0xdee1bd8c358d9a) (w 0x5d461bc04f149d 0xe4446a861b0272 0x3bc07a88990f76 0x1f7c36c863106f6)) (q (w 0x30f60bf879c9873 0x30f2124c249065d 0x1c1e5d687071616 0x1e0401a81950fe1) (w 0x1e43a641958e0e 0x1a0c38c8ac08f03 0x66420982830f86 0x29ec288850f0ec6)))))))) (q (q (q (q (q (q (q (w 0x190c35c87d49583 0x30f62ff88a0975b 0x2012620c2c10b85 0x24120c8c79f0322) (w 0x1b0c3f74c4380fe 0x20dc4654c478fce 0x1e9c0c088409893 0x71c13b82628303)) (q (w 0x31360b68a390c46 0x22b2627c6271359 0x2b2a629c43f08d2 0xabc18e43998732) (w 0x2f240ed823f03fa 0x1bc434c841d1496 0xc7609786eb12d2 0x6543f589550fe1))) (q (q (w 0x2b2e24b8a0a8dd7 0x1a7a62ac7290ea5 0x247439f4c5b860e 0x2ba657485c698c3) (w 0x2c4c4028cb11825 0x19b633688529627 0x18aa5d2cba50fdd 0x110c4938a3f0c06)) (q (w 0x28ac4e546038536 0x31a62c682869457 0x217263bc30316d1 0x14a4181830b0c2e) (w 0x8dc110485d8a4e 0x149c291858098fb 0x216410b89c28a4f 0x2174098820d0a4e)))) (q (q (q (w 0xcd442188070276 0x1ba637489e08a4f 0x6ec0e085f318d9 0x149e2938843837e) (w 0x1fca42cc2bf1085 0x1fca641c859066a 0x23f9c8590672 0x201c42e87f3124a)) (q (w 0x2ab44a747f39906 0x210c0f08bbf0a9e 0x18644b485f310b6 0x7040dd85250a46) (w 0x6ee3f9817b037e 0x148e01c81010245 0xcd40b380c71212 0xd6c1ab81850f1e))) (q (q (w 0x242c3f9817b06ba 0x1dc26288430382 0x6fc29384c700ea 0xcd4197816280eb) (w 0x242c3f9817b045e 0x1d203bc1c1037e 0x149c263807700b6 0x83c2b540759086)) (q (w 0x5415582e1042a 0x242442e86ef0262 0xd5c0a38141100e 0x49c40c835d06b6) (w 0x1fcc293885b045e 0x14a42fa81bb0002 0x1dc0a2822e80ef 0x1d63f9852700ea))))) (q (q (q (q (w 0x270a03bcc7702c5 0x21bc4e340c791ae 0x6ee2128ad682cf 0x1d603a884d0fe5) (w 0x23e20dfc27d1885 0x233c04981c1831a 0x8be192845a842b 0x102a13ec5ab0a15)) (q (w 0x1d32192c093116a 0x1e4049877d030a 0x21bc06680e30822 0x12bc467432f820a) (w 0x38c3a6807502f6 0x1d321abc079065e 0xa2a1adc07901c6 0xd6c1aec17b02be))) (q (q (w 0x11b4197805d00ae 0xce404f435786ae 0xcbc437835706b7 0xd5e03f874c865f) (w 0x1b5a197c32f0821 0xb6c4c444af8276 0xb7c36282070112 0x1db43ba851b0e9a)) (q (w 0x4c3b983cd079e 0xd5c1d487670eb6 0x1f145a98a3c8a4b 0x4141978a970a4a) (w 0x149607180cd10de 0x270a257c4af1101 0x1841ad45258a4a 0xd6e197886f0a4a)))) (q (q (q (w 0x451e80051839 0xce41658a7d048a 0x22d450e846b066a 0x21bc066840f0862) (w 0xf0c1ad8093020a 0x1d419783cf079a 0xf3e5f4874c8787 0x12bc3e0844d116a)) (q (w 0x1df40c283350f72 0xcbc1d4835b0786 0x10f4071886f020a 0x2d82197c075019a) (w 0x1b34240849f0862 0xce4000874d0ea6 0xb419a812102e2 0x33421e80e3021a))) (q (q (w 0x158c2fb410d865e 0x22d42178b8708d6 0x4c20784810862 0x1d4c60b80790d9a) (w 0x1a3c0d8843d0e9a 0x403a81b50366 0x434080896d0672 0x43619780cd01c6)) (q (w 0xac2a589a10a39 0x152c0d5845b06b7 0x14b419780cd021a 0x151453d8a96821b) (w 0x289c00943c3943a 0xf0c080846f11f2 0x334086818d0312 0x144410a8410821b)))))) (q (q (q (q (q (w 0x8560bd8007079a 0xd7602e805706b9 0x16e02d806502bd 0x201210ac21508b5) (w 0x16a237c841095e 0xcbc22d449f8332 0x1d41924525819a 0x38c54c8856864b)) (q (w 0x43429283cd042a 0x1f7a086c32f019a 0x2a640b942158e5a 0x10b2197c3cd01c6) (w 0x22dc1978525968e 0x8bc0b884850da2 0x3341b0843d01c6 0x2692117c10d090e))) (q (q (w 0x8bc22d432f832e 0x8be0868487019a 0xd8421e821511bd 0x4342438033045e) (w 0x20ca086c0e3019a 0x18c419b865b0f7a 0x1fc61d422f8fbe 0x8bc00045278862)) (q (w 0x5ec0cc81770a4e 0x48428887df0c62 0x334089810f01c6 0x2b1c0a8422f821a) (w 0x8be03a822f0a1e 0x1d8c3b98c790ee9 0x115c1aa843a8a53 0xac1f3822f0242)))) (q (q (q (w 0x43406681130066 0x158e06688f686ab 0x21fa2b5cc6f10d1 0x17ce13685ab84de) (w 0x214424c8c610901 0x5ec092468f90ca 0x285453e856a824b 0x49434788390a36)) (q (w 0x1b9436787090902 0x11ac3e187df0f92 0x158c1aa88b508da 0x43c00b843d01c6) (w 0xf9c11789a1004a 0x10441d481210826 0x334089802b0066 0xc41ad8075021a))) (q (q (w 0x43406681130066 0x104c1d4827c804b 0xac01981210822 0x334012845a8067) (w 0x43e2678032804b 0x205440185cf1245 0x18c464b84cf09be 0x215c44c846501c2)) (q (w 0x1042090c8a10fbe 0x25d41e741258f02 0x121c56c80e3119e 0x260c2d8422f804a) (w 0x162c2a7871900f2 0x160438b87c30e9a 0x18d213ec1ab156a 0xc042c583a90606))))) (q (q (q (q (w 0x49c3dc85810b12 0x1f34267897d09e6 0x23e43e08bbf04fa 0x32c0d981b50f8a) (w 0x40c5e781b10356 0x2b64066843d01c6 0x2e32065c025090e 0x215c093830102ca)) (q (w 0xd3c10481bd054a 0x59628f8581170a 0x20543c589b91005 0x226464b810f09be) (w 0x5407188571142 0x313a13ec0e308de 0x227c26687971042 0xa540d743559132))) (q (q (w 0x1dfc603827704e6 0x1fc440b8a6f117a 0x2e9436284b706aa 0x1b6448a867b0096) (w 0x1f7c32b874d10ae 0x38c13e83370002 0x43c4274277802a 0x83413b884510c6)) (q (w 0x2b6423680e302ca 0xea411789b70826 0x42c243802b0822 0x94066810d0196) (w 0x12c1aa410f887a 0xcc3a688570d8a 0x2a0a019c0e3002a 0x38c019846f066e)))) (q (q (q (w 0x30f42d840338826 0x212c3e188ad0e32 0x14642a680331082 0x10f4087897b0a92) (w 0x8bc4db84130a5a 0x42c01584110752 0x121c066810d0196 0x2ad43414033804a)) (q (w 0x2b6408680cb0066 0x702019c025090e 0x33401280330206 0x8bc53f8033143a) (w 0x2682019c025090e 0x6ac2c440cb941e 0xf2c01580cb034e 0x121c06680331342))) (q (q (w 0x6340bb4033804a 0x38c03c802b11f2 0x6fc00940cb819a 0x1042087c7b70dc6) (w 0x121c3ef86310196 0x276c3bb4165804a 0x146c471854d115a 0x1bec0df87750a52)) (q (w 0xd5a117c1cd0ea6 0x62e3b9884f0316 0x65413bc9f90e99 0x44d3818b045e) (w 0x59400383250fb6 0x121c086843d01c6 0xcc012851d089a 0x8bc0c1827682cb))))))) (q (q (q (q (q (w 0x4087818b0206 0x43e066843d01c6 0x12c15680bb0541 0x215c45685c71426) (w 0x1fdc59680150e9a 0x1ca43f487b7032a 0x62e3e487090ea6 0x8dc10e83370ff9)) (q (w 0x87612a85770ae2 0x4f431384dd0255 0x87440e877510a2 0x1b942e3829d0536) (w 0x1c243a987290f86 0x17e4432421d8f92 0x1e42117c7930952 0x1cfc117851b05b2))) (q (q (w 0x215c025821d12ae 0x5408181830e9a 0x25ec3e186e501c6 0xa3c13641838a3a) (w 0x60c0d381b10366 0x103c20983a30316 0x1f7c31880cb021e 0x121c066843d01c6)) (q (w 0xd7c1c783a9095a 0x14b44bd844d077e 0xcc28e8165079a 0x43e03a8025021a) (w 0x1f7c31880cb081d 0x1134243810f116a 0x1d40128165079a 0x1fbc25787e68197)))) (q (q (q (w 0x59616a8848821f 0x43e0878833095e 0x7b20c1cb8d10ad 0x62e0188337134e) (w 0xcbc0c5864d0305 0x25d4049841100ca 0x28cc018810b149a 0x1474066810d01c6)) (q (w 0x2b6423683590066 0x1960658025090e 0x24e0bd805b0c99 0xea404985f5021d) (w 0xcbc49b41838fb6 0x15c208418b9276 0x2c9202bc15f00b6 0x6040bc84b9106e))) (q (q (w 0x5ec0ca8057171a 0x1744f840578316 0x1f7c31886d900ae 0x1c08581830002) (w 0x3345b3843d01c6 0x32c2438ad908da 0x2cea02bc10d004a 0x1ee428d87530536)) (q (w 0x1edc02dc7330dc6 0x10f402b83d71482 0x121c56c8359019a 0x94032897b0196) (w 0x15e08680330a3a 0xd641eb80e30249 0x32c012848715b2 0x29040e041258066))))) (q (q (q (q (w 0xd6406683d7024a 0x94065848715b2 0x9c43b841258066 0x1fbc42587a7072e) (w 0x12dc56487bb102a 0x1b643e1874712de 0x29f442b895d0fbe 0x1d3403c84110752)) (q (w 0x15342fb8c3a8303 0x1fc0c0832f0a52 0x2a1c42b874d024e 0x42c00087530df6) (w 0x15c0928007066e 0x1174236806512f6 0x2b645b3851d06b2 0x434066843d01c6))) (q (q (w 0xcc01280cb090e 0x15e64e88768067 0x26400981890e99 0x33407180790056) (w 0x32e49c840e80cb 0x9424380650352 0x32a032c0750066 0xf5c20840cb80ea)) (q (w 0x496065840f0852 0xac0858313013d 0x4340668065024a 0x1960198025090e) (w 0x162204fc50f0065 0x69c0d5809f080e 0xae03280cd0056 0x6cc0da85f518d9)))) (q (q (q (w 0x11ac08680cd0362 0xac019840f02a2 0x19603a8025090e 0x19408185f50d05) (w 0xac207815108d6 0xcc0128487021a 0x149c3a6402b80ea 0x24d4288817b0002)) (q (w 0x434015848701c6 0x24d2032c0250066 0x27e012802b090e 0x27c0a8844d0489) (w 0x334019802500ca 0x127c208406580ea 0x43a04fc35d0516 0x11ac04f85f5066e))) (q (w 0xea4218815108da 0x26c3ed80cb081e 0xac003810b00ca 0x43401284870066) (w 0x1d4066843d01c6 0x4b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,297137347494770285183347638311),(2,1117019163707097185),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,14362787926),(15,124836680667683414369230880),(18,14161666199),(20,1040445326866129038),(22,136903090692231),(23,114363102478471),(26,1843233),(29,53198971783196262018416775),(30,69823878784447326914224270),(34,128103306305670),(36,15975177631799311597582),(43,91283197593862228012294161),(45,579425458483032206671180611639),(51,936862535705043083),(52,563003285909757984),(54,12148154512),(57,554660008236503444125805297800),(58,229),(59,48362825755855628606054507),(73,1008917926894460961),(78,8670956121173276352647),(80,7383589410300383433029353218596896),(81,4427691511731091570732),(86,579418808948415062281202778248),(87,62870562861605474578579596),(88,9187577554025263587538),(95,9335169522660099391660),(97,1135036308512653446),(99,100613703032864),(100,14698078355),(105,1121512317974266006),(106,64383048328715367900954771),(108,27447951409),(109,3837359667078345654304),(112,9298140877039728304144),(125,5132014178744612506526785484234889),(131,118211795673235),(132,6369256027706776000641441565368346),(136,1540281106246066246),(138,13651072556336153288754),(144,5111707018197713083901197469089814),(149,1585320401322639377),(151,1585320401054588960),(152,32989308600346),(158,222849156487340519047714390022),(167,65893393982526506971332754),(168,1026944424327389391),(169,65893393982526506971267210),(172,9335174022963675127996),(178,136354072313911),(179,8486470661638013788257),(184,14362820694),(185,157232310468630),(186,157232310468622),(187,157232310435854),(188,157231907782670),(190,1288059731944095769),(195,53332421566489),(199,463920795304517711),(200,1008908581581832225),(201,1008920128266493985),(202,12214255649),(207,123709487775768),(208,747746613329252432615714422826),(209,8264843990686455955592),(210,91819019944070),(211,94018043199622),(212,8634058125027579117706),(213,124804368777350),(214,13578425000093626638381),(215,222104838832168),(217,95117554827398),(221,202317388062737),(223,56628540203025),(224,1008886590141939745),(225,194620672491619),(231,255035597287485055050755227658),(235,15100747921),(237,3837359664879322390560),(239,1044962121572753543),(240,1044962122311065775),(241,1040455773166362759),(243,8523413684433464967302),(244,1139544858627047580),(245,1035927981128999046),(248,16980025523),(250,136904634335400),(252,1288077325875019790),(253,1121522765482352793),(255,1035925232752582790),(256,126455515504777),(257,1117019716349255887),(258,126454038577185),(259,58830449360938),(260,16913375373),(261,68727262249020),(266,47834259308566),(277,623978001565526999981395148832),(278,837765199746654346),(284,136349911851036),(286,1657393389530521617),(288,67707889642654075285930006),(289,139103993348269),(290,136903829119122),(292,1135011022429913265),(293,1396146123604934675),(294,136351925338170),(295,1058470171273437386),(296,1139514620849135674),(303,1360113478899417129),(306,463901001343385614),(316,1950094925689520145),(322,8412526042863006523531),(323,59380809392170),(324,563013731203301405),(325,10470162465),(326,65894058065304357844549654),(329,1338785127389999436194172561866758),(332,11437373171306787553299),(336,163425616602537183589727027206),(338,100067639189650),(339,102266662445202),(345,62871780058454819286024214),(349,139104865845460),(350,481935193277063238),(376,130880534912427423506317335),(380,262472910368757936162890727470),(382,68727262240828),(383,1558296054712647739),(390,1414162722144362522),(391,14020088509751536082989),(393,123708950913169),(397,138550948626493),(398,307038449440882736164904370204),(404,9334831710354567012497),(407,5792971277609987088523),(408,138551150198940),(409,58830784872486),(416,936862535436583047),(423,1135036313881780394),(424,20771641892936388288001621821544005664),(433,563008783401017423),(434,9298217483321558614223),(437,1288072927291588630),(440,12027664488512367419398),(441,12027736546106405347334),(442,12027736550504451858438),(445,50033685356566),(447,102264782405687),(450,1277985),(454,69521130730605173787492486),(460,13208332681419567013961),(463,1072076023474126484512690028558),(464,3210107309380807507974),(466,8301872591221211742263),(467,335),(471,846849518089044367295929499720),(473,1558295504352829451),(475,1558304301049856011),(476,12175256455500821782538),(477,12175328513094859710474),(478,12175328519691929477130),(481,1245217),(490,8634062632476437233868),(493,436899196801646618),(497,37480722275687667310362664),(500,130306826485965),(501,1062978718434410635),(504,1288082823701569558),(506,15101173963),(510,1504246261309063238),(511,1504246261309063182),(512,1504246261309030414),(513,1932087675817869326),(525,66525755678753),(534,13892812833),(537,1026944424327389329),(538,7708226811039945298471771345322050),(540,1121511220006453392),(546,104584702257691367991533587),(549,12765628834200420999227),(554,8486484175187554713800),(561,112443752373287389384572978),(568,1585320401323024416),(574,1540279456911474758),(575,12617969311018801217558),(576,1540279456911474710),(577,1540279456911376406),(578,1540278906820018198),(584,118210788769875),(589,544988886594871328),(600,117112015798429),(603,1558296054712647754),(605,1558296054712582170),(606,1558295504352788506),(607,125359426797775),(612,120410617364555),(616,128652524994609),(617,100948589850123809736286222),(618,68727262109773),(619,16711753927),(620,1058470171944280203),(622,15052980064442972127261),(624,3579082731498989117472),(625,563003285037121565),(626,123313975794438577060413468),(629,436899197002948622),(630,3579060206902842753046),(631,12987052816778052313120),(632,3579082725447983906838),(634,409871001766641678),(635,123159127375905),(636,3948067150369521066031),(637,128657893703713),(638,119857237147681),(641,5792966772361025167496),(642,8671005660219421368459),(643,76167713706561581011558432),(644,1585320401323098144),(645,1585320401323032608),(646,1035945575932190859),(649,123708950970513),(651,4612154436773059362848),(654,1917155),(655,1884387),(656,1288077325875019802),(657,824246703007867015),(658,120410415915041),(665,1842005786659029032),(667,196819494387753),(674,10470228001),(683,1967624014698570571291014809739279),(688,139104932692137),(690,1117019716348870822),(692,1103511116020621519),(693,9298276029016866521177),(695,130306826453197),(698,4612231007314788188192),(701,1139523969047036075),(707,123159932780577),(720,1058458625931321514),(722,138554371817676),(723,981897974974726225),(724,138554371571884),(725,11878760480),(726,4021872149856814186534),(727,19949452937622454758744070),(732,1121523315976560841),(733,37782879763458950244499504),(738,708169410360348741612343779360),(746,4612231004564666990651),(747,1657393389329047629),(752,1117027413601517748),(753,128657559011467),(754,138554908508340),(761,6457126129003991105568),(765,136905573867689),(769,4612095893826194300954),(770,120410080518283),(772,7708172341677331189938844569395251),(773,68726725247035),(775,58830784905258),(778,118211392749703),(780,424),(781,1751936540138881030),(782,8486466158039661658246),(783,1769950938648363014),(784,1787965337157844998),(785,213308745809960),(786,1823994134176808966),(787,1842008532686290950),(788,224853617901608),(789,7785300018),(790,3449143),(791,3984933612519854301216),(792,3514655),(793,3547451),(796,193138595101724492637317185542),(797,7018421895296153359916519964016666),(798,118477903405421912725274630),(799,113259361976353),(800,188030850195478),(801,3383583),(803,1292580927314640918),(805,136354475720800),(806,15033663521),(807,216057524879400),(808,218256548134952),(809,220455571390504),(810,1769960838145835074),(811,432),(812,409860005374984217),(813,136351656935452),(816,3186987),(817,119861197529289),(818,14362001441),(820,157236001456153),(821,1040449725449969847),(822,9298276029017134923869),(823,7932820613957418115208),(824,2170381253811978649787950923202578),(825,3837283081693209870350),(826,203421664428114),(828,1058470170803470504),(829,3547447),(832,3383611),(833,16644489368),(834,8486322008206566809616),(835,203426094538802),(836,27506161805062804009533455),(837,13208332681418425950255),(838,213308947136552),(844,3547457),(845,14430126215),(846,25390246441301874783109126),(847,7504798598752546588746912274677800),(848,61147003124510512802437668565143846978),(849,3187015),(850,1824004033674281026),(851,1837514832556392514),(852,3219787),(854,3318087),(856,3187019),(857,8670987648569691291822),(860,3383631),(861,111229698818180833809653831),(862,3514703),(865,50031738748942),(866,50032745381907),(867,8744783628215493673102),(868,13355924648406880313355),(869,32038674276311596202786826),(870,3449175),(871,3514711),(874,9002979499001490104468),(876,3514715),(877,129207314366603),(879,307037240588872625725987373084),(881,1035908187906162790),(883,4612167956919199686685),(884,100953866267447237009596455),(885,1008919578443186230),(886,12766061198457352970266),(887,32989308665882),(889,100948884998028436179181582),(890,1823994136123031567),(892,1121523314097250473),(893,3449191),(894,1135035763991093344),(895,139103993176252),(898,136354475212833),(899,100065826226209),(900,3416427),(901,3481963),(902,202325239889968),(905,50583642456090),(907,1116972981198831736),(910,16980541501),(911,240187269025052549354264543238),(912,1657384043413250121),(914,1135043459364593742),(915,3416435),(916,3449203),(917,15200662105623265411104),(919,113260167282721),(921,1053922586415644778),(922,120906233110589793607516210),(925,129757607059595),(927,1585320401054597152),(928,1040449725315760270),(929,48384350666807),(930,74961665921324610918760480),(932,9335174026262411313352),(933,68727597662268),(934,2147663886),(935,1842008535437893638),(936,68727262249052),(937,420),(938,14942407684193755168834),(939,213308745850927),(940,1843281),(943,15052980062244955586626),(944,1842040974252318760),(949,4746638510286148794871171936550944),(959,1824007881293520902),(962,1499185),(964,32438814507037),(972,1531950),(973,3579064710502537355296),(976,10551947481162623344662),(978,48384350666774),(981,916185044938224044823510736923),(986,1040455772629557383),(987,819735405792378934),(988,837749804301860922),(989,53332488683552),(990,1288061931168702486),(991,463919145969901590),(992,981864992377716826),(993,413),(995,68727262249064),(996,416),(997,1026919683100868776),(998,1134987379708313724),(999,1058459725644292241),(1000,819754099772031030),(1002,100955858443749603603120145),(1003,1139539362881102028),(1004,71032472508611137922777223),(1005,932356186829086859),(1006,129206643695786),(1007,428),(1008,32039412254177976394047494),(1009,827043686533867342118183862342),(1010,1044962121035997319),(1014,32439284244506),(1024,1012735900393213761054998454290),(1044,32438948806682),(1049,136351925583930),(1050,136349911810081),(1053,32439284351002),(1054,1139544856949137563),(1055,2914882833660800008224),(1067,2147696662),(1077,95667176144976),(1078,1504255607157899334),(1079,118211393020039),(1080,113813010628689),(1081,113813011112078),(1082,1504253408134668358),(1084,43434736042001),(1085,1117019166458323040),(1086,68723436552224),(1087,4026925088),(1088,1288079525166710806),(1089,86447346669393527331102742),(1090,1058459725644046478),(1091,14698496147),(1092,127008761258150),(1093,1008908577555570715),(1094,3383599),(1095,193520556769360),(1096,1693419988130259032),(1097,1035947773545725979),(1098,3579064711049474424854),(1099,1044962121572991159),(1100,53332220182560),(1101,129207314391179),(1102,66528238952536),(1103,563003285842821152),(1104,53332488618016),(1105,68723436568618),(1106,68726658236496),(1107,3481959),(1108,136355079921832),(1109,129207314825423),(1110,7785431122),(1111,109417084888105861599985738),(1112,1771099123350495248398),(1113,66527366348848),(1114,1026937277300465809),(1115,3547423),(1116,307042076882487431396084695084),(1117,13577943183104494329917),(1118,11142297321521979711530),(1119,24181431311148993462222862),(1120,481918149437308975),(1121,1771099123350495215630),(1122,981886983817371675),(1123,4612122917624860860448),(1124,1288082825849298958),(1125,1745010702),(1126,11142315338119512449038),(1127,15033565217),(1128,2435204431851473223695),(1129,66526426824752),(1130,14315110301495865180226),(1131,68723436544032),(1132,139104596959389),(1133,1630414673927823402),(1134,237712598388891330331636416540),(1136,3514721),(1137,1612355194233610278),(1138,3481935),(1139,26391433527334),(1140,12323393359143632035854),(1141,707150362641645626),(1142,3383643),(1143,12281413664),(1144,3416379),(1145,1292566082363932698),(1146,8264992611671437213754),(1148,1008886590141939808),(1149,120410416038027),(1150,8523382168583667310797),(1151,120410416455834),(1152,3481903),(1153,2213825487468333629454),(1154,463901001410535438),(1155,43432856961041),(1158,3247018808625516986390),(1159,119860996235419),(1160,16979992749),(1161,53330273763357),(1162,3547439),(1163,1058470171944542347),(1164,7416298266895443984529),(1165,1396148323769171990),(1166,2892119),(1167,3416445),(1168,76170370343981556345077786),(1169,1747442840008982594),(1170,4026916896),(1171,32989308706842),(1172,1414163272303042586),(1173,3579064710502268796942),(1174,3416411),(1175,968388282987126926),(1176,12323411414224139313166),(1177,68727262240860),(1179,10552519497145680920598),(1182,120410617774219),(1183,1035947767908458579),(1184,9298140911124588765262),(1185,7600896313664087523350),(1186,1035930179346415677),(1187,128106460790951),(1188,86445796998759650079014934),(1189,1612355193964904486),(1190,86446239810705904330080278),(1191,202317119488033),(1192,86447494243346117275418638),(1193,127008023109782),(1194,53332220174368),(1195,1053968771675086944),(1196,166029410254886),(1197,8670987639222433071242),(1199,50031738748950),(1200,1855536377958367264),(1201,118211795427475),(1202,1035930179346415643),(1203,1058466322848489614),(1204,3481969),(1205,486432744248049696),(1208,139103993151661),(1209,138554371612844),(1211,1040445877024596103),(1212,8634058060696819982379),(1215,8486484158686758821927),(1216,28110587807869520008265734),(1218,56826413324833400894414988),(1219,1504245711217672239),(1220,264939117601768096700259516422),(1221,11142315338119445266446),(1222,136355146809450),(1223,1441220603456782365),(1224,12987070831177366765585),(1225,1022367149031120951),(1226,1666400589724663858),(1227,8707921672962785812686),(1228,1630361895893024810),(1229,936862535235526801),(1230,1288072926284922897),(1231,129207784136843),(1233,129207784038539),(1236,1058470171944542378),(1237,927841588460568591),(1238,15052980062244217307161),(1239,936862535235256395),(1240,1666385743700254775),(1241,13208413751161735798863),(1242,164380478373928),(1245,25995004526041467670028294),(1246,16980476085),(1247,134704537428114),(1248,16980082797),(1249,1499182),(1250,175934141857824),(1251,1035928528602734689),(1252,139104932765884),(1253,1711436585058926652),(1254,8634112177562647789606),(1255,118211393167510),(1256,1657393389530382383),(1257,123705259122711),(1258,120410953367699),(1259,936862531476611143),(1260,120410617798861),(1262,16711065705),(1263,2039913),(1264,1504246261309030447),(1265,1058466323049431179),(1266,12986944727088460570656),(1267,1914056233065988110),(1268,16980475965),(1269,10551947481162623344672),(1270,16711852213),(1271,1049461872507076811),(1273,129207314784410),(1274,13355924651156800397354),(1275,819734300642893839),(1276,819750799357165583),(1277,13577366647034503503951),(1278,117659958435863),(1279,15235342503),(1280,1288061931168702478),(1281,2147696654),(1282,3579064711049474424846),(1283,3579064710500725293078),(1284,563003285842837578),(1285,27506161805062804009533446),(1286,16980541613),(1288,916146359718113035518801985586),(1289,916185040805901156987932467227),(1290,1630371791766306890),(1291,563003285842886688),(1292,564565645462391544464620978314),(1293,43433863675930),(1294,15033630753),(1295,32039412254177976394006534),(1296,120410886234317),(1297,1139539913509298381),(1298,1657384043480358991),(1299,1013423726149181585),(1300,9335169523212539822280),(1301,68726658138172),(1302,269898132273184108093777444874),(1303,1139539912234213546),(1304,38219138714800128892264596842663231622),(1306,481917599077490714),(1307,1441220603389673501),(1308,1751936542622015498),(1309,986372986695770134),(1311,50583642497050),(1313,29922832695026112912244742),(1314,12618036867212570648598),(1315,1035946125889749192),(1316,1932094273827299398),(1317,1657384043010449455),(1319,1558295504688332826),(1320,1612355193965133894),(1321,16711999657),(1322,1121523315976364201),(1323,1058460275534078091),(1324,2951834876848168452110),(1325,1040455772629491847),(1326,12987052816778924843040),(1327,11585037213481465954351),(1328,1558357077608030234),(1329,1414190210337841178),(1330,202324166148144),(1331,1558296054712582203),(1332,76171514150218670611742920),(1333,14429634631),(1334,113808983597131),(1335,8486511180284925698087),(1336,6979977264),(1337,1058460275534569670),(1338,10551947485560669921312),(1339,127008023134415),(1340,7600878292671192629274),(1341,15100780689),(1342,139104597393612),(1344,100616455241779),(1346,1049465171377447046),(1347,1008909130801438753),(1348,126453501706273),(1349,215426957192795951299997876234),(1350,16980582581),(1351,12281569295),(1352,123708950945937),(1353,129207784546474),(1354,1040445326933483655),(1355,10201727009),(1356,14698496027),(1357,123159127916625),(1358,14697521179),(1359,113259361722383),(1360,9187577553474702426318),(1361,14429085719),(1362,8080619704192298385422),(1363,1135036313881903306),(1364,747786514375157185341655736334),(1365,539804123671144482981326094350),(1367,936862535503691847),(1368,203426093613138),(1369,120410952933523),(1370,16980582613),(1371,43433863675926),(1372,1540279456911474743),(1373,124806650757288),(1374,1657393389530579024),(1375,1139547610627612876),(1376,123707273224246),(1377,222853085791537280311065985039),(1378,252563344724350999821138608134),(1381,1967619063543171568573044056276998),(1382,9298217483321558556876),(1383,7859263322892843270280),(1384,2039925),(1385,127008022642823),(1386,202317388120111),(1388,119861197570246),(1389,203424885522482),(1390,1139547609553887430),(1391,1630361895557636173),(1392,837768498281513018),(1393,62870636594534725597585454),(1394,127008224501961),(1395,8523413693231168536710),(1396,13651631037323959394354),(1397,1121523315976626377),(1398,1139539913509036205),(1399,1657391190574424112),(1400,118210789040281),(1401,5903665253401217884300),(1402,8264934056631018258465),(1403,4746638510286148389512016805707790),(1404,127558852821063),(1405,9150593984536695742522),(1406,1062978719373934731),(1407,168229171781655),(1408,111225603109568412704440364),(1409,8264979100320718872634),(1410,120410886275274),(1411,129207314858189),(1412,202317387866183),(1413,123705595469969),(1414,720662261975318555),(1415,1414163272303001629),(1416,136349643374625),(1417,8265105228604317564986),(1418,1558361475721682970),(1419,981884784526180375),(1420,981897980947316763),(1421,1008909680959914017),(1422,16711999689),(1423,32038452888361113923944458),(1424,1441220604195110944),(1425,1666395639304904723),(1426,8265123232005697019962),(1427,563016480452206679),(1428,188022327394323),(1429,71032730754029767500349595),(1430,1053968768856514614),(1431,127008022913159),(1432,1657391190574424111),(1433,27447975985),(1434,4026794001),(1435,203426363105362),(1436,12618036865563303231567),(1438,1139539913509396685),(1439,111230473617514603169456176),(1440,120410617634973),(1441,1139539913039519931),(1442,16711819465),(1443,120410416062603),(1444,17531343052985563827470346),(1445,1035927976699158551),(1446,13355929156955920621615),(1447,139103992914077),(1448,1121523315976298665),(1450,1010265462141119307660116115488),(1451,761196308224721041),(1452,32039633624114613744893962),(1453,1013423729169260689),(1454,1117015863091470423),(1455,112443752373287389384835154),(1457,94904587819740433566015534),(1458,1049465171444646094),(1460,68727597785148),(1461,927841585306673206),(1462,129758144315435),(1463,819740898048262171),(1464,927841582420713487),(1465,3506273),(1466,1414199008578461746),(1467,1121523315238166681),(1468,1612347497450889254),(1469,129207314800794),(1470,1135043460975263849),(1471,8707921672960638042284),(1472,14462490573459618586630),(1473,1013423726350532641),(1474,1135036313881641130),(1476,12322906976431257542670),(1477,108207347195519275251580986),(1478,119859250954267),(1479,136903627563161),(1480,1026919682631073959),(1481,18438258805648117498970122),(1482,1842008533424627718),(1483,15089733903615258673162),(1484,120410080764061),(1485,927827290380279867),(1486,3579046697203002671153),(1487,16322417233370934451429382),(1488,15101198369),(1489,481918149437284378),(1491,1026919682631098536),(1492,927840490828922958),(1493,8486430115490425069607),(1494,15237978922789741264913),(1495,8265123242997524987979),(1496,9298276029012705771609),(1497,8633913996085943459883),(1498,1008905284121591904),(1499,119856431841313),(1500,963872585039691799),(1501,117659959230487),(1502,27505239328232134907527182),(1504,981886985562406939),(1505,9150620988537844391975),(1506,50179695630958817811937203012518428678),(1507,202317387915281),(1508,175925887361056),(1509,202317387923503),(1510,222109200908327),(1512,1008919572671488015),(1513,7261360160768925175141195976376392),(1514,9150593980134220038176),(1515,9150593986729276547159),(1516,1010265461108056599137188315165),(1517,85772108505116),(1518,747805852612901954708832616486),(1519,15053106167432971092034),(1520,14316033520725362335782),(1521,1053968769124950074),(1522,544988887064903712),(1523,8670956117324985655441),(1525,12766097217358364532795),(1526,792729752825872427),(1527,129207314800787),(1528,252565762575990229079488020486),(1529,8634112156669644849190),(1530,91277847448039477437923375),(1531,1058466322915647623),(1532,1751936542890483718),(1533,14905446625006609326090),(1534,113809051148334),(1535,113812741693455),(1536,37782510941179011878092822),(1537,1504246261309030417),(1538,14942272563557865578511),(1540,15100780697),(1541,886435798775119776134115835951),(1542,166029410222094),(1543,1010270902270517678032560750642),(1544,1558295504352788539),(1545,8265069188805604884512),(1546,1558295504688332859),(1547,36287038095377),(1548,297132511201196016307943260184),(1549,129206173704365),(1550,9298167921727169224736),(1551,481917599413035034),(1552,32039965665507386935296006),(1553,1288072925882269703),(1554,15234662482),(1555,37481165011069980727738412),(1556,202326851559472),(1557,905307647808536721),(1558,100617260548135),(1559,14462706763836066160646),(1560,139104932561077),(1561,1842005786189168669),(1562,343),(1563,12765556774403601195019),(1564,29319808829440773354700832),(1565,136351656837136),(1567,14462787815433876865048),(1568,1666395640378613799),(1570,981902378725490711),(1571,8043618185727237685262),(1572,265742617738952726),(1573,12027736552154121953286),(1574,6125451125012638831006547475357706),(1576,37782510950181813556322344),(1577,53882311598165),(1578,371),(1579,7563885732483294199953),(1580,9334831712004035788945),(1581,61479310120980861655055242699146149928),(1582,6678442016945168629896),(1583,9334867740801054752921),(1585,9150639005139001606187),(1586,1044962121572728967),(1587,1053955570891857998),(1588,68726658228266),(1589,136353267761230),(1592,959354692097482902),(1593,13651032017342168522807),(1594,539769061058762446553242501160),(1596,13208350699117684908079),(1597,927843781712404495),(1598,10994750418568285085706),(1599,8670956114573656211590),(1600,981883686357368922),(1604,1135035762783133774),(1605,114857251076358489888112700),(1608,8671005666816961405067),(1610,8523413693781259894935),(1611,1135026965348057115),(1614,9298212957725321977899),(1619,74961481197161656525832312),(1623,8670987639219748421766),(1625,15052930516600733884422),(1627,120410953146515),(1629,932356183070220359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2499601 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae39f891d08fd 0x195a019c0250911 0x1d41af4065922a 0x32e03a8150813f) (w 0x42085c0751431 0x1d4007401180ea 0x2e03a800a801f 0x28a2086c0750e91)) (q (w 0x1d43e5410f80ea 0x54603a8432824b 0x5620c0c075174d 0x1d445a415980ea) (w 0x62e03a8b908307 0xf20d8c0750d8d 0x1d425f403d80ea 0x7b603a8284836b))) (q (q (w 0x190203ac07501f5 0x81a07dc81301ee 0xd341a48001042e 0x944a9421d8ffa) (w 0x9c6409822f94ee 0x9de1858b631641 0x9f61a5834d1361 0x3042142c3a7130d)) (q (w 0x9f2147c34b0692 0xd1c142427d98aa 0x3dc10a42858692 0x9f613e87fc85b3) (w 0x1a2a192c8a70c31 0x206a1a4c34d068e 0x204407d8349045e 0x1d4c14286cd0df6)))) (q (q (q (w 0x8d436540fb8fa6 0x9f419b80fa8693 0x9f61848b0e81f7 0x207440886b31029) (w 0x1ff410e8285051e 0x24b419c83350fa6 0x3ec3f4851f0f92 0xf1408584c4843b)) (q (w 0x17ac2fa881e851f 0x22b436785c908fa 0xd2c1a683470fbe 0x1f4c142881104e2) (w 0x3ec3f48339043a 0xde41e0809e81f7 0x21409c8174843b 0x3ec0728b9684e3))) (q (q (w 0xd1e568862a850b 0x841ca805317e1 0x281c4958a05016a 0x3ec20e808f0f36) (w 0x1e1c33488228043 0x171c1b08490816b 0x93c5fb434b8a6a 0x27a127cacd0796)) (q (w 0x221c0a6434d889a 0x23c5d54355898e 0x35622780d486af 0x4821adc8f302e5) (w 0x1202090c899092e 0x1d0c00b435d9302 0x1de21afc3610702 0x23c024438194f6))))) (q (q (q (q (w 0x9ec1d1c0fb0cae 0x186a1e7cc6b0783 0x21e07d808d010e 0x3ec0bb8c0502e5) (w 0x4d400e8ac4811b 0x215c10a84970096 0x3ec221837b0e9a 0x14d41c985ee87af)) (q (w 0x21d434e43e78aaa 0x13d425b84bd0096 0x110c24e84951416 0xe4c15e440781f6) (w 0x10ce07d850111aa 0x278222dc0fb1515 0x66408f43a7874e 0x157c0ef446f81ae))) (q (q (w 0x1e941fc889883bf 0x2f340e8862488ff 0x121e07d80f70592 0x239a032c0651199) (w 0x1864480898b11a2 0x2adc4e1449181f6 0x1914478827c893f 0xda443a88a08953)) (q (w 0x197c3af81d5082a 0x22c23f86250c4e 0x2adc42b874d026e 0x12be07d87df0d7a) (w 0x2b6a254c4a907e1 0x305c00044b9887a 0x123225fc33901f6 0x3ec4c444f381fe)))) (q (q (q (w 0x149e07d875489eb 0x1892294c0fb0c41 0x3ec313452d81f6 0x158e07d86a08aab) (w 0x1a922e7c0fb0dbd 0x3ec49145ef81f6 0x189607d86a68c43 0x186a313c0fb0ca9)) (q (w 0x3ec30f461b81f6 0x18d607d88008c3f 0x1dfa320c0fb11b9 0x3ec3a7464581f6) (w 0x73e07d81ce8cab 0x2f12334c0fb1729 0x3ec5ef468f81f6 0x1a8607d86f48d3b))) (q (q (w 0x2fe2352c0fb1471 0x3ec45c46a781f6 0x137607d84dc8d8f 0x2b0a09ec0fb0279) (w 0x3ec02446cb81f6 0x1b4607d89ac8093 0xe7a2eac0fb0ba9 0x3ec00f439f81f6)) (q (w 0x19c607d8670803f 0x20fa149c0fb0525 0x3ec60c46d781f6 0x1bd607d875e8dbf) (w 0x2e7231cc0fb0c71 0x3ec5aa472d81f6 0x1d0e07d8bd88e7f 0x16ea3a4c0fb182d)))))) (q (q (q (q (q (w 0x3ec21a45bb81f6 0x9e607d8278886b 0xd422d7c0fb0b5d 0x3ec150435181f6) (w 0x1d3e07d8c508543 0x1c7a3aac0fb11a9 0x3ec2ab471f81f6 0x1d7e07d8c4c8aaf)) (q (w 0x231207dc0fb1871 0xb9c146476782aa 0x6e415382cc851b 0xbb413041b99152) (w 0x24540ba8771868a 0x1f7c32b86310d32 0x1dfe18d88ee8efb 0x4b40984781885a))) (q (q (w 0xcd45a387808f1f 0x1e6e18189248f03 0x11341c281b10c26 0x43c083cd0982) (w 0x1f1647d805d028a 0xb342a186b314f9 0x51430881e9056a 0x1044582846b1442)) (q (w 0x1e0426080250a1a 0x1741e683350f8a 0x184a235c33911f6 0x11340d889bd1462) (w 0x18c0a283370982 0x1c1e6874108d6 0x65433845438136 0x249c14b829f0fee)))) (q (q (q (w 0x7ac5f981ef0dde 0x17cc1b08007038a 0x49c3ed851f122e 0x10b419b85430636) (w 0xf343a0846b00c6 0x30ea0f5c1450136 0x131a19bc87f0506 0x24320f5c3cd03d6)) (q (w 0x68c2a1cbbb16ba 0x3c2d582528347 0x169419b8b5113da 0x147453e831b0662) (w 0x32c21484c1137e 0x11ac206800d16b6 0x1c04d81eb0c3a 0x1640a58063079a))) (q (q (w 0x17ca02cc145085a 0x178c4df85f1128e 0x51418d8063001a 0x191c29040cb8296) (w 0x32c3ed425381ee 0xf3404d81eb08d6 0x432065c145085a 0x21cc06583319442)) (q (w 0x32e0f583cd0136 0xcb40db80430345 0x6c40c189bd0c26 0x5c089840d10e6) (w 0x10c1ac87d68087 0x26c3ed83610982 0x340a58127079a 0x1640a2842d000e))))) (q (q (q (q (w 0x10e23581eb0196 0x1e743fd86e70fe1 0x10f416c87f70fce 0xd8402c80430982) (w 0x26c20684130fb6 0x11ac0f58017079a 0x150a021c1450296 0x1b45ad80a7023e)) (q (w 0x16a426081e908da 0x9b42b48c1b0be2 0x14f44ff83ed0362 0x10b402189170b0a) (w 0x5c20687db06c2 0x49c1e6809b0c3a 0x44c0a5814500c6 0x7ac2358007001a))) (q (q (w 0x1d8a003c3cd098e 0x245a021c7f10256 0x163c1dc40598a3e 0x15545a682070d6e) (w 0x2cb43fb8bb30fce 0x1f2438480f701de 0x1fec2c589e880db 0x4243f38b4d05ee)) (q (w 0x49c59687f71766 0x1c2432b8633028a 0x11ac47d814b0f92 0x26e003800100b2) (w 0x15542a88cb30665 0x307c4048c0b039a 0x202c3f687ae814f 0x1b404d80ed014e)))) (q (q (q (w 0x18c437d81750032 0xfcc3ef875310ae 0x5140938047095a 0x52c02c80070002) (w 0x23ea036c46b11f6 0x92c053409b8a1a 0x20244058089039a 0x195c33d8c491196)) (q (w 0x1d7a065c7530df6 0x202c3d78273061a 0x3cc0b680a71552 0x26c23980cb01da) (w 0x1d4c48a86330df6 0x16403681950cae 0x4235804707e6 0x52c0a28127000e))) (q (q (w 0x1c74098405991f6 0x26fc1298bb30fce 0x400684c1087a 0x10441b08127000e) (w 0x1643a080170a4a 0x52c235805d079a 0xc44098406d91f6 0x2ecc3ce87e70ff6)) (q (w 0x3dc42b409b8002 0x49c003806d0136 0x5c292814b028a 0x1741e680590e82) (w 0x22aa036c46b11f6 0xd840938253087a 0x1d0400b85250822 0x1741e6806d08d6))))))) (q (q (q (q (q (q (w 0x280a04dc05911f6 0x1fe2053c43113f2 0x29c3f88be50be2 0x14f40d885690136) (w 0x149403689170b0a 0x104420680170826 0x18c02e80590e82 0x11ac00388fb024e)) (q (w 0x2fbc6574007879a 0x221c00381ab000e 0x125c24985ce80b3 0x2394450888f10ea) (w 0x1b63e186e50c32 0x260204dc32516f1 0x1d32053c39107c2 0x14bc2d940cb88fe))) (q (q (w 0x4263e188e70e32 0x29141b48b290d95 0x52e1da86c88227 0x74c32e82dd0c9d) (w 0xbcc02882f48347 0x1bbc16188568363 0x7a60268b1e836f 0x1bbc41d86c3060e)) (q (w 0x7ae16782d10536 0x162129c61b0c45 0xb665fb82738796 0x195c319833f05e5) (w 0x107455242f58536 0xa1e2d6828685ef 0xc361b484030fbd 0x2bf2188c4b50429)))) (q (q (q (w 0xe6c05142298452 0x1b941a2812f055e 0x13431c40a38d22 0x13bc3528754864b) (w 0xcb631888e104e2 0x22821dac0d90c49 0x1af420a83ff07ba 0x133438f43cd8fbe)) (q (w 0x1a8c310440381ce 0x10041ff83750756 0x100c28586e50d72 0x22dc138817701ce) (w 0x39e20e84a70946 0x9fc2ad86c71449 0x8fc05143758502 0xd141d5c5b70b6a))) (q (q (w 0x5d4321869106ea 0x189c26784b30e02 0xffc5c489e50a16 0x39c35f86f10e46) (w 0x39e20e84a70946 0x14b21bac2db0bb1 0x129c363440381ca 0x4bc2858a4b0946)) (q (w 0x9ec02486f10e46 0x1d52214c41d011e 0x741c9846b8c36 0x4d425983fd07fe) (w 0x187c31e447f84e2 0x12d60cf878c8967 0x1aaa286c6a1035d 0x8e43d945258c3e))))) (q (q (q (q (w 0x150e1be809e8473 0x20122d2c3c7098d 0x213a032c85100ca 0x63440245ab831a) (w 0x5ec28888ce8b5b 0x287453d85448bc7 0x48a2f8c5e30072 0x5ec50e85f10206)) (q (w 0x1dc27d4103806a 0x5ec035889b028a 0x130a03bc8cf0c9a 0x7022f8c4530282) (w 0x193408185f10c0a 0x18f6559864c8be7 0x22fa323c18d10a9 0x7b40008217011e))) (q (q (w 0x2ac054841304de 0x13dc27d809f0082 0x1841e380dd01be 0x1ac049800707a2) (w 0x40c0bd863d0382 0x16b4467864d143a 0x922030c5f30752 0x1ac197816301ba)) (q (w 0x18601a80608127 0x2a62a281d70515 0x249a055c1830819 0x2bcc22c4163867e) (w 0x10da0f6c35907de 0x46457a424987da 0x1f74197809300be 0x5ec4cb873b086e)))) (q (q (q (w 0x233c326806b143a 0x18412480ff0382 0xd450e839d0206 0x24e48781ec80bf) (w 0x17c246843706b2 0xe743268a1d02f6 0x13ea02fc03500c2 0x161c209805f057a)) (q (w 0xd8401a84f700c2 0x294c55d899680bf 0x4665468249169e 0x13ec08c84b10575) (w 0x13dc2098361057a 0xe74081838b0b0e 0x92403080350c9a 0x17e01a839d00be))) (q (q (w 0x4660bd8b0d02c5 0x7b602f806115b1 0x1ac0f680df0231 0x233c32681030382) (w 0x17c57881950b5a 0x27a08cc035143a 0x122c020844f0126 0x17c08c80ff0cde)) (q (w 0x193450e806102f6 0x47a02fc035119e 0xc2c4938707020a 0x37c0bd8ab50c8e) (w 0x24e50e813b0c9a 0x1c64049887b129d 0x60c117818d0f86 0x18446785ad0b0e)))))) (q (q (q (q (q (w 0xa2a049c05f0826 0x24c2188a971812 0x202fcba100be 0xce40ca40938132) (w 0x18a431241198002 0x27c0688c5683db 0x3fc06b8963091a 0x3fc0bd891901a3)) (q (w 0x11bc467424981ae 0x9261c280ff0492 0x654145c13b02c5 0x17c03085870b5a) (w 0x12346388458870b 0x1934030817b020a 0xf0c1c2824900be 0x37418f815c80bf))) (q (q (w 0x9261bb809e80c3 0xcd4152c2a50601 0x7040a18225063f 0x6f40378323130a) (w 0x287402f810302f6 0xc7a037c8cf0c9a 0x8960bd805f00c2 0x13ec1f5858b0415)) (q (w 0x1c12105c5cb16d2 0x2d5a105c20b0bea 0x1794105431f820a 0x2a1a105c64706b2) (w 0xc9c50e85e501be 0x133c32543238c9a 0x179c03b874b0b0e 0x1dc2fd870480ef)))) (q (q (q (w 0xc8c54380df013e 0xc9c323831f0416 0x3446782250606 0x19340a18061001e) (w 0x1bc0bd805f143a 0x3417d8b1a801b 0x36326805f0286 0x184008803f0239)) (q (w 0x70409f80ff01ae 0x17c081817b001a 0x1bc467864d143a 0x4415180d4801b) (w 0x35c48c803f013e 0x704337813f01fe 0x1bc006806b00e2 0x5ec50e864d119e))) (q (q (w 0x2e0a006c05f0206 0x460bd83c31812 0x30ea006c0350019 0xad40ae405f8312) (w 0x1be5e88af680c3 0x1de13d80490cad 0x2f8410782c105e5 0xcfc1cf80870c46)) (q (w 0x24541a182d1059e 0x215c5518712810f 0x1884351837281ab 0x3fe045865481bf) (w 0x215a081c13916b1 0x74199411d826a 0x7dc12f413f8036 0x3bc23c86348287))))) (q (q (q (q (w 0x89637c80008417 0xd1212fc3070341 0x3ec52442a3860e 0xf841ae40fb96e6) (w 0x1b3c1c8801d0096 0x1e9442b874d0f76 0xdec12088410fbe 0x1eec05388988483)) (q (w 0x215c3a6804b003a 0x29e3ef86cf0902 0x29c24142b58f4a 0x1f7c3df86cf104e) (w 0x20ac065884e814f 0x1a8c3aa40a7814e 0x1b3c0888391075e 0xc7e3ef87bb1132))) (q (q (w 0xc32191c3b70c35 0xe84042817500a6 0x239443a84191672 0x226407a88b70d9a) (w 0x195c3a986190f76 0x197a029c3690f7e 0x200a1aec1d50a5a 0x21021c2c29b0886)) (q (w 0x1f840ba438b9116 0x1b6431883db149e 0xcf45b1439d8fbe 0x21409b88ca873f) (w 0xb5c0ea865d0c3e 0x195c33d829b0592 0xebe07b891a85af 0x1fc41e1c39f0dad)))) (q (q (q (w 0x1f244788827100a 0xfb624c80fa87d7 0x186c31c87550255 0x3bc07a85548257) (w 0xc7c1eb83db0dea 0xfbc36c83b687df 0x14c3f544198fbe 0x2d2c1eb443781ee)) (q (w 0x2554415444f908a 0x120e2f78bcc88df 0x217c404813b0831 0xc8a245c845127e) (w 0x13843aa80ef01ea 0x2f5c44188650886 0x5c424b849915f6 0x12c62e488ac8647))) (q (q (w 0x238a2a2c0fb108d 0xe642f7889d179a 0x1bec2a2851b18a6 0x1eec44c83e10ea6) (w 0x179618f88448733 0x11ba2f9c437014d 0x1da221bc0a7086e 0x1a4413b45fb8e92)) (q (w 0x9de3e488f10f86 0x741c9861f185d 0x9da31ac37b042a 0x2b043ce463d91ae) (w 0xfbc61b86c28cbf 0x1b643f887e71782 0xf5c1c5466f8fbe 0x18c433780f70a42)))))))) (q (q (q (q (q (q (q (w 0x2b9a337c0170fbe 0x82c37a400b8016 0x1a8e1858ba28417 0x12ea364c9eb1385) (w 0x12321fbc8a107ee 0x1fea365c7f717d6 0xfdc33684cf065a 0x1f7c318817510ae)) (q (w 0x19b60eb8764865b 0x26ac366c1d70d05 0x3bc6108a4e8dcf 0x2244a98171147e) (w 0x1b0c36c80e30106 0x1be609d87df12be 0x3ee0b88afb01f5 0x14ac383c22f0cdd))) (q (q (w 0x1c7611781708e27 0x47e06b80fd023d 0x1c7e20e849b1385 0x1d063ff880d100a) (w 0x1d5619c8a1b0001 0xeec362475f8276 0x12cc35882170f03 0x24541f786230342)) (q (w 0xb8c16e82e1060e 0x195c1ed80830112 0x9ec03b892512be 0x1d7c41783390002) (w 0x1e9609d82bf0a56 0x1e943e2c755104d 0x1c7c42047a58276 0x1d043d288251092)))) (q (q (q (w 0xa0435286228f4b 0x257c1838305009a 0x1bbc41486d70d86 0x4ec3fc87cb8536) (w 0x1164236814e8fa7 0x65c2468ae501a2 0x17a45918a0a81a3 0xaf443686c7144a)) (q (w 0x123c2468361087a 0x22c071817104fe 0x234c35e87190e4e 0x22845f284a50942) (w 0x1f0c3e486c312be 0x17f420e89550fbe 0x1b64196414f8fa6 0x31ac09d814f0fbe))) (q (q (w 0x1e9432587a51066 0xcb618180d0829f 0x21242f4c2d50fdd 0x53e3d2814f0faf) (w 0x1e960b780771385 0x1ffc24fc755093e 0x1a4432186c88fb7 0x29ec54f46c9938a)) (q (w 0x2e6c19c80010fd3 0x195c3618699138a 0x1fb60a787db0ebe 0x1b9a3f9c2d51355) (w 0x257c3f981d713a6 0x1fb441987d30d86 0x1b9e3f68c6b029e 0x162c5e38a7b0ed9))))) (q (q (q (q (w 0xc2c5c6884b0c26 0x200c4e287550606 0x1f0c38c86570d32 0x1b9c41288490bd2) (w 0x1094395414f829e 0xf5c38e45e98506 0x1b9e3d283f30a56 0x20c4a983ef02e1)) (q (w 0x5d43d2c00101c6 0x18c4373833910ae 0x20141f9852b0fbe 0x12fe25f87648dcf) (w 0x1b9c25f83130499 0x1b1a373c14f1006 0x1c8c2848b010996 0x281402484230de2))) (q (q (w 0xce43d2450984f6 0xfcc29586c312be 0x1fb642987a58276 0xc1c3f9c2170341) (w 0x2f2413d86f905ba 0xce434c89150002 0xafc1f9852b0cae 0x1b9c0a787ed0df3)) (q (w 0x211c22e821c8fdb 0x85c207840d18ea 0x6844b084130846 0x9ec24d807905c2) (w 0xc1419c800100ee 0x1a6448a89c5060e 0x53c29586570f86 0x210442486e7057e)))) (q (q (q (w 0x29ec3d841a18fda 0x271403f83090eee 0x1b0c19c86990002 0x1b9c0d086f90cae) (w 0xb8c3c5421d829e 0x271418487a71812 0x87442486570d32 0x1c4a0d0c6e70342)) (q (w 0x1f5c0d0814f07e6 0x684419421d8342 0x5c453a865e8dcf 0xcdc45b8309045e) (w 0x29840b8465f8cae 0x1b6403c822f081a 0x10c409d87df0d86 0x6840a786e70cbe))) (q (q (w 0x53e0d087d7043a 0xdac13180e31859 0xa4419c800117a2 0x63419f83430dde) (w 0x68632b88b7122a 0xe2c0d081630329 0x53c0c684f70b5a 0x1d940eb8782843b)) (q (w 0x2c9c62984e88cbf 0x155436e86f70386 0x1e8407a86e78c36 0x112c1d983390002) (w 0x14ac31f8777088a 0xf743678657116e 0x110c3ef86d9097a 0x4ec0068665147e)))))) (q (q (q (q (q (w 0x20d45858b108767 0x7424a80de8c7f 0x8541bd81790726 0xf7432b88b706d6) (w 0x110c3ef86d9097a 0x15437340df947e 0x3d40778261119a 0x413d80df02da)) (q (w 0xf741d9863f0672 0x28fc48a86d9097a 0x5fc0c686570fbe 0x87432f813b0886) (w 0x343328189030a 0x1e2a1bdc52b029e 0xdec27e8bb71616 0xdee10e814f030a))) (q (q (w 0x6140c4828b0cbd 0x8741bd819502ca 0x15450f4165829e 0x3d407788cd04c2) (w 0x413d80df02da 0x1b6425e833907ba 0x195c3ef8a3f122a 0x3433284430a56)) (q (w 0x192c38285ad07e6 0x53c0c685870716 0xd40a7416582ca 0x28c2db414f82ca) (w 0x14cc33840a3883a 0x132c21180ef0c4a 0x13845f2895f07b6 0x192c16e82e10fee)))) (q (q (q (w 0xcba0b2c13b05aa 0x137c28540dd81ba 0x1b4439f4185882a 0x8760c282db0c52) (w 0x199a145c2d50ff5 0x1f52197c21f0a5a 0x195c3ef88b70d7a 0x114c44d87b686f7)) (q (w 0x20c21d9cad3091a 0xa3c26344df84ee 0x1d04419428f9136 0x28e38c80a289fb) (w 0x14ce29583070f86 0x1b1c2e7812d14c5 0x4bc1cd846507ca 0x25a447085b708e2))) (q (q (w 0x1a4434a86970d02 0x12b429989c512d6 0x1e1420e85fd0ace 0x14ce27e814f0e3e) (w 0x9ec31fc633073d 0x1b9e3fc86d70cae 0x9fc36385ed1449 0x129425088d30e32)) (q (w 0x10744aa88a10f86 0x13f42b385330dce 0x173459145338bfa 0x186c31288570172) (w 0x1c9c31186290d4e 0x108c0448083060e 0x1f2416e82e10842 0x17b624d8077124a))))) (q (q (q (q (w 0x17b4000833918d5 0x14ce27e8533105e 0x240c2a686bf0dd1 0x9ec18585170092) (w 0x1ba60478869083a 0x1ba437cc41d0935 0x21a2374c3390002 0x1fea389c7f90c7a)) (q (w 0x17ae16a85eb086a 0x129425087190e8e 0x1ba438989550f86 0x1ba629984fd0ace) (w 0x419c82770fd5 0x1ba441788310bda 0x13f627e85670a66 0x14ce413849f0c95))) (q (q (w 0x61437a44fd89fa 0x215c04586e50caa 0x32e3a680cb0f86 0xa04042808b0525) (w 0x1ba636b874d04fe 0x28e34882a30145 0x1ec426387d9194d 0x9ec03b891300f2)) (q (w 0x203400383cb0002 0x53c42983390547 0x1e4438471389fa 0x1c4c1e580770936) (w 0x53c27e83390002 0x1ea40a088f88e27 0x1e418484c70fb2 0x1c4c4028077124a)))) (q (q (q (w 0x1c1e583390002 0x162389c14f09fa 0x214c151871f952a 0x126c00042a38796) (w 0xb6402c8413152a 0x1c7c000473f8796 0x1cfc16a87f08e3f 0x53c27e87130546)) (q (w 0x13f60e289588547 0x43e087866b0a1d 0x43c061889b0efd 0x221c260844d165e) (w 0x1592087c14f0546 0x2cbc63f81ab034a 0x53c08783d1196e 0x1d243368bb8821f))) (q (q (w 0xce400087ff156e 0x1df2087c2a3021e 0x2a3c19c800104f6 0x2e6a2b2c10f034b) (w 0x1d24492876914f6 0x43c2b283390002 0x1b9c406410f8546 0x1b3419b4565905e)) (q (w 0x1d72335c79d0612 0x2b0433546cd83ae 0x43c2b2883305aa 0x20f2087c2a30ace) (w 0x6d426383550ad2 0x159600383cb0a22 0x9416c8bef0371 0x1640f287e51156))))))) (q (q (q (q (q (q (w 0x3dc62441b98796 0x40dc8ac11066 0x131c1aa8127152a 0x1c117817100b2) (w 0x53c151810f0796 0x4cc04582d6821f 0x120424a845a8373 0x4cc262843d042a)) (q (w 0x18c41b58127026e 0x24c2151c7df0d9e 0xdac1518127082e 0xa8e3ef86bd0c62) (w 0x2f4415181690341 0x19940a783390002 0x63400687050b5a 0x634325810f09ee))) (q (q (w 0xe45674169821e 0x16458280250343 0x53c0b483cb1156 0x233c50e800d02f6) (w 0x43e0878035021e 0x1ffc402841d1141 0x1e8c0dc879c82d3 0x215c3a689490f62)) (q (w 0x18c424780e307e2 0x297440241b98fbe 0x16941a642a3901a 0x1c5c16bc145098a) (w 0x1ec414d827c869b 0x9821f8c80d0ff2 0x23c13d80a3111a 0x20bc406885318c6)))) (q (q (q (w 0x1be440244958002 0x2f4403b45698ffe 0x12542b485ed0cd7 0x43c29583390002) (w 0x114c1be834c8dcf 0x5c40f1848d091e 0xfc437480e301ee 0x20bc40687f9092a)) (q (w 0x195c319851d0a56 0xfc616a87e6869b 0x168c00782a90769 0x9b404f82bb03b2) (w 0x131c2608063089a 0x21d41d4807906aa 0xd841be886d0802 0x1f7c35e852b0372))) (q (q (w 0x1b942388465083a 0x18e4aa826f0f86 0x6e61f286bb10e9 0x17f403181550b9d) (w 0x1b942388465095a 0x6e42f587c312aa 0x126c39581710002 0x255420e84650932)) (q (w 0x14740a784ef08e2 0x1f0c3a387190dca 0x31ac08787df0d7a 0x1b9c1a683f10c96) (w 0x192031c10f029e 0xce4000808f04f6 0x18c27b818d0c96 0xc5c2864063821e))))) (q (q (q (q (w 0x97a0aac87f0092 0xabc000880d18c6 0xf422e85ce83b3 0x2cc03c874f02aa) (w 0x1ee403b89610846 0x201425f87450546 0x1f0c3728171095a 0x24940ec82e1055e)) (q (w 0x195c48a82bf04f6 0x53c00387b50a56 0xce400080630406 0x11f20aac10f0a3a) (w 0x103c2e78361087e 0x12644b084130846 0x1f0c3728be514ba 0x2142151c7df0d9e))) (q (q (w 0xc2403c82a30fe6 0x55446b877d060e 0x9ec49282af03b2 0x14ac15f83390002) (w 0x24540b8814f095a 0x147403182030cae 0xdcc2424155821e 0x28ec357843d092e)) (q (w 0x6c0938655098a 0x3dc1d7852103f2 0x1b3c31888530ff2 0x7663a9862d0fbe) (w 0x1cb459089130545 0x1a44256803d08ba 0x201ecbe50f86 0xf403c809900ee)))) (q (q (q (w 0xb542f482dd0ec6 0x20cc0ec864b0f86 0x14ac101817102aa 0xfcc087851d029e) (w 0x5ac5d1403d80c6 0x9ec0b088cd0606 0x70400080d70282 0x192c48a81930672)) (q (w 0x193427d818d0cae 0xf40bd8a1d0b5a 0x53c0318007021e 0x18e1818ba2807b) (w 0x5560968309036d 0x4047827b0091 0x7660798176836f 0x3fe3a680ff10ad))) (q (q (w 0x3fc07980ed0aa9 0x20426989068407 0x1f7c35e87ff0eca 0xaee1e0882e8103) (w 0x250a18bcc7b00ed 0x1f7c31881770fd2 0xe9c0a885fa869b 0x123c2468361089a)) (q (w 0xd34071850f0826 0x2a7c0eb8786869b 0x1d5a1b9c177156e 0xdf60ba87710d4e) (w 0x5bc04781d70169 0xdcc07a837d153e 0xd340b882e305ba 0x1f7c31887c30d22)))))) (q (q (q (q (q (w 0xc5c15d8657122a 0x53c01e83390002 0x23c46b8830816b 0x5d413d8770829f) (w 0x2d401a803c869b 0x162c3ac8bca816b 0x1c6449283030c26 0xf419c80010f86)) (q (w 0x235c02b877886e7 0x2a4432b8915097e 0xf41b989250636 0x43c05a83390002) (w 0x26aa05ac03d006a 0x196c50081d702aa 0x1f7c31888330d06 0x20ca1b9c0b5007a))) (q (q (w 0x664341437d816a 0x2d401e851106e6 0xaac05b867086e7 0xc242188336874f) (w 0xed6560879d0a1e 0x5543418c090cb5 0x2d41b9837d076a 0xf601e8035007a)) (q (w 0x5ec6048513152d 0x21045d78a4e816b 0x20c1c8846a86e7 0x1f7c36786c30222) (w 0x1e3a1bec8990f76 0x2c9425d43b58612 0x12ca1f8c803171a 0x49c3d54431853e)))) (q (q (q (w 0x234c11d86c6887f 0x2894277841d0996 0x20343ff8169025e 0x1f0c38c86e5100a) (w 0x3ee07d8804825f 0x4bc07d81671065 0x201440488030a9e 0x159c2fe803d101a)) (q (w 0x11ae4e187f8825f 0x10742b1447d8576 0x1bac23884ef0942 0x419c87f50fd6) (w 0x1b942fe847d0bda 0x125601e87c30e32 0x12ce42487d3105d 0x12ca25dc6a70c45))) (q (q (w 0x125624a82bf05aa 0x12fe00083390c95 0x18c424a88270b8a 0x3bc1ce44958fbe) (w 0x144e437800489a7 0x3b4026861b05e1 0x5c428987f91076 0x4ec361801909a6)) (q (w 0x18c432b88491106 0x173a289c3f30fbe 0xea43968c151226 0xbc21182dd0b9a) (w 0x104c1f085e51122 0x5c45f2849914ba 0x1cf437289c710de 0xfcc3ef86d90f86))))) (q (q (q (q (w 0x16f41f38bd2805f 0x12f441484cb0b7e 0x1cf4027804d14ce 0x1bec3ef86d90f86) (w 0x1aa41dd43e18ea6 0x18e404886c50c6e 0xc141838c268123 0xf8404889251662)) (q (w 0xf6c2f4801909a6 0x2f042a786c312be 0x1f0c38c87f50fde 0x144c01782d5007a) (w 0x1f82017c3f3007a 0x28fc60a80ef07ba 0xae416643bb8032 0xc0c45d858b0bc2))) (q (q (w 0x252c4928b31038a 0x123c19c83610002 0x1d4c37d87c30e32 0x38c1dd81710c96) (w 0x214c42786c312be 0xfcc01788410716 0xf43ef86d9092a 0xbe09785670bfa)) (q (w 0x5d2097c4cd0c49 0xf0c3fc42b9810a 0x20bc15d80010672 0xaee32b8633101a) (w 0x20ec1e1c3390ff1 0xf2c2c48a99041a 0x147c40682bb0d66 0x12942b142bb8ace)))) (q (q (q (w 0x5a44aa87190942 0x17f43ff841d0f86 0x202401782bb0ace 0x104c5f34169807a) (w 0x1c642f485b10eca 0xf2c2bf858b0f86 0x20242a781690d66 0xf401782bb0a3e)) (q (w 0xf8616a87f482d3 0x11c427784a10ac5 0x31ac24cc41d12aa 0x17b4000833907c2) (w 0xbc15d85670bfa 0x5a43e187190dca 0xce435944cd807a 0x49c5bd45138a3e))) (q (q (w 0x16fe3fa883b0ac7 0xb662d8841305b1 0x83428985bf0a9e 0xf2c2bf85890b16) (w 0x5a43e18719099a 0xf401782bb0a3e 0x8540b7830c82d3 0x1314263843d0752)) (q (w 0x14ca266c369024e 0x162c16c451382d2 0x1c6428983cb0afe 0x5a442787c30a9e) (w 0xbc01e851f0576 0x42f68568805f 0x5a615f847d0672 0x3fa15dc4b31019))))))))) (q (q (q (q (q (q (q (q (w 0x188431281a30d4a 0x52c29a8adf06da 0x153c28d827f0502 0xf8447188d30942) (w 0x125420e895508e2 0x31ac15d84ef1066 0x1f0c3728169079e 0x1f2438487530df6)) (q (w 0x3ec40142bb807a 0x21242c8839881f7 0x146c07d837d169a 0xc8c120854501de) (w 0x21bc00081710916 0x18c400280150672 0x1f2438487df0db2 0xaec1f9803d005e))) (q (q (w 0x86c168829281f7 0x1b0c079883b0426 0x219444187f90276 0x86e3ef86311092) (w 0x11c1d486c50c71 0xfcc12a81a90822 0xb8c21841a980f2 0x452f808302ca)) (q (w 0x294409f83610352 0x1fbc5968c4712be 0x1d4c37d87f70fea 0x86c2f486570c66) (w 0x1f0c15d80fb1066 0x86c16a803d005e 0x3ee01780fb1066 0x1b1430d84410c41)))) (q (q (q (w 0xc1414f81ce82cb 0x249452f80830b22 0x1b0c47184bf1662 0x21444028853109e) (w 0x1f0c38c80fb1082 0x195c31987530df6 0x1b8207dc03d005e 0x52c56f84e70406)) (q (w 0x146c238846502aa 0x21944178bd50ff2 0x6a63e186e510c2 0x9fc14080230345) (w 0x238c20e8a7114a2 0x153c3fb87eb165a 0xf8416a87530df6 0x5a41e788330352))) (q (q (w 0xbc3e487090bfa 0x5a607d84ad007a 0x20c12e8a2d040d 0x238c49282dd05c2) (w 0x20245f180771662 0x1f0c38c880d1016 0x68e01e87530df6 0x20c18285371459)) (q (w 0x146c49282070ae6 0x21844328c6300ee 0x6a600087530df6 0x20a210dc7f310bd) (w 0x1a9c30d80a1053e 0x2cc431486230e2a 0x258417080830436 0x9ec18283070efa))))) (q (q (q (q (w 0x40d181a9124a 0xafc00280150672 0x24543e187190d22 0xf43e487090cae) (w 0x29f2002c3f3095a 0x172421e84c1077e 0x146c14d85c30b8e 0x1ca443088650ff2)) (q (w 0x2b7c4dd41a38ea6 0x2f94450845d094a 0xfcc20981831132 0xc140418a2c8353) (w 0x2cc40e4c1c9040e 0x45d9892500ee 0xd8401181a91336 0x1d8c59688e314a2))) (q (q (w 0x1f2438487190fee 0xf843e185e907e6 0xb5401e87530df6 0x5a400288330346) (w 0x3ec256803d005e 0x15dc1378bec800b 0xfe41fd80010b6e 0x1f0c38c88270cd6)) (q (w 0x724492416980f2 0x1f0c38c8b31042e 0x1fc429081708347 0x68c0008339091e) (w 0x714071816907e6 0x21ec42b817506c2 0x213c21f8a5111c6 0x255c428880510a6)))) (q (q (q (w 0x1c2407d84ad000a 0x1f2431886fb0e52 0xf401787df0ea6 0xbe13b83c2800b) (w 0xfb40b881670515 0x18245ba40fb9096 0x1a4c34088ed123e 0x1fc20b3c30b0d22)) (q (w 0x129421a41698672 0x1c643a384a10347 0x20242e587c3113a 0x30a0d4c80d101e) (w 0xd943598007013a 0x126441880fb17de 0x21a43e186e50e32 0x2762b3851f10c6))) (q (q (w 0x3ee46b863d08d5 0x2720e4c63d0fdd 0x1401e81a9018e 0x136c0d1889c8577) (w 0x15d41f087190e8e 0xaec2e5830b0f86 0xf40d4809d01f6 0x5a204ec567000a)) (q (w 0x214c60e800105aa 0x15ca04ec005013a 0x124207dc2130b26 0x2bc45d84169839e) (w 0x40401b41a38ad6 0x20c43cb80970072 0x271c0d1895505c6 0x7141b0828b10d2)))))) (q (q (q (q (q (w 0x17a44718a510ef2 0x218c43488670a36 0xde3a986fb0f86 0x163404bc7210d39) (w 0x21944e581a38ec2 0x1f0c3a3871910c2 0xb741a886068517 0x21f40fb828b0b96)) (q (w 0x1f0c3a380370616 0x274002803d0352 0x2b7c23081ec806f 0xb741f3830f03ee) (w 0x1d1c37d87090e96 0xc2c43e88ad0e7a 0x172c3e187530f92 0x2014429884f10aa))) (q (q (w 0x27401b895710a2 0x2122002c03d000a 0x19c4093813b098a 0x170c21e829f052e) (w 0xde3a98729115a 0x276109823b0ae5 0xcf4309858b0e19 0xe7c23541a98606)) (q (w 0x20340d4887f124a 0x195c31987c30e32 0x13c29641a98ace 0x215c0ba82070032) (w 0x118c14f82eb05d2 0xc1c31481af0e72 0x1ca43ef8631060a 0x2a6442441ed8ea6)))) (q (q (q (w 0x19c450982ff0752 0xdd414f85bd08d2 0x75c39c879508c6 0xa0c158877701b2) (w 0x14dc0f6887f006e 0x1ca437d87df0db2 0x6a4432851b0ea6 0x203443487c90e12)) (q (w 0xde002803d10c2 0x16dc0d4c23f07c5 0xb74170833d15de 0xa2e38c823b8a9e) (w 0xf440480370f86 0xa0c33642b18ace 0x2e7a15dc87f049a 0x2bbc3b285910e92))) (q (q (w 0xb74170833d03ae 0x1f0c38c824d05aa 0x238c5c580230576 0xaec158880b17c6) (w 0x1bec01b80051012 0x1e42158c03d0ea6 0x1eb215dc2e30476 0xaec11d82d99812)) (q (w 0x1f0c38c83090ace 0xed40f48a008577 0x2f6a0f4c7df0c62 0x9fc3ad81e914f6) (w 0xb8c16e828304f6 0xa0c36642eb85c2 0x6414f832e85ff 0x9f412c8233009a))))) (q (q (q (q (w 0x18c41da87bd1402 0xc3e32b86330fbe 0xbac1878c0905fd 0xdc2b382bb10fe) (w 0xaee1588005007a 0x185c29385c91139 0x5c40d7858b0b1e 0x1e4c0cf879115de)) (q (w 0x19743a481d285d7 0x193c52880230eba 0x1ebc28d88e303ae 0xb543a986fb128a) (w 0xb8c170833d05d6 0x30243e187190606 0xb8c170833d05d6 0xc2418187c30e32))) (q (q (w 0x2e02175c307060a 0x9ec3278a510046 0x1e4428d88e3013a 0xa7c338409d8f26) (w 0xbfc096827d061e 0xb8416e86570c66 0xb8404e8c0910fe 0x21fc16a82dd05c6)) (q (w 0x1415882bb05d6 0x1c243a986fb006e 0x109a04ec03d0f92 0xe440e98a1b00ae) (w 0x1b0432e86a70b1e 0x193c3118aef0b6e 0xb54170833d0c52 0x195c48a87c30e32)))) (q (q (q (w 0xc1c182802310ce 0x146c52888e3101e 0x1d4c37d886310ce 0xb8413f8b9e80af) (w 0x21fc16a892505ba 0x238c528802300ae 0x2df415d88670a36 0x1d4c37d809d10c6)) (q (w 0xdc00284ff007a 0x42b3802e8047 0x14d2017c80d11ae 0x174431285511612) (w 0x28ac17e876115be 0xbc432858d0a36 0x25a4453870b03ee 0x2034185861910fa))) (q (q (w 0x714540402f90c2 0xd8421e894b132a 0x5c40828af1091a 0x16542cb81af0a4e) (w 0xb74419824d05c2 0x153c37d87290f8e 0x172c404889d0ea6 0x8e40638ac0806f)) (q (w 0xbc16a85fd061e 0x1d1c303858d10fa 0xdc18585cb0f86 0x8c01e8005005e) (w 0x215c1d386ee800b 0xbe1d484108047 0xde20e847f08e1 0x15e0c1892f013d))))))) (q (q (q (q (q (q (w 0x214140827f0525 0x1a94178409d8dae 0x1ee42b865700f6 0x213c3c881d70ee5) (w 0x1fd4074807b020b 0x1f7c318817510ae 0x35626780d483a7 0x101a126c9cf013d)) (q (w 0xda42228a4501ea 0x1b3c35e8631031e 0x256a0c7c7df0db2 0x34282861d0132) (w 0x5e204cc193119e 0x1b7430d813f01ea 0x2c9c629829f09d2 0x21444ab8115076e))) (q (q (w 0xf740c784f70132 0x1b643948a4f0752 0x1f7c3a98a3f0c62 0x16ac28f817f0c96) (w 0x6343828805007a 0x1400686650886 0x140c685870716 0x1eb458582048133)) (q (w 0x2620c7c17f1512 0x2bba04cc005006a 0x119444885ff0686 0x106c2eb85d50c82) (w 0x153c3e1873d0e32 0xfc012812284fb 0x31642668bb509ee 0x19940bd84c518be)))) (q (q (q (w 0x233c3268a1d001a 0xd9427d42b1824e 0x191c006851f16d2 0x191c185827d09ee) (w 0x16ac256817f0562 0x270a13ec18d0e0a 0x70215dc63106d6 0x130456781450072)) (q (w 0xea458284c7110e 0xaec071816d061a 0x28743ef817b0c96 0x201413e88cf0c9a) (w 0x16ac0c688270132 0x140068665007a 0x6860d081c08577 0x35c03a80fd0235))) (q (q (w 0x5ec0c981c10282 0x1c467864d143a 0x63432382bb0c96 0xe8203ac0050132) (w 0x308c2428085093a 0x46e1b481790f7e 0xea42b6858309f5 0x162c08d816d061a)) (q (w 0x172c3a5860707ca 0x1d1c00686650a3e 0x1f7c36786310f86 0xc2c098820d0b56) (w 0x7045f786fc8237 0x192c2e581930c0e 0xc2c2fe87c30e8e 0x1d408d84f7000e))))) (q (q (q (q (w 0x634402870504fa 0x1d604c8005007a 0x1603a80350009 0x2a45448a270409) (w 0x2662fa800480eb 0x14f42c082430301 0x176c04f8ad90b3a 0x157c2ae80990bba)) (q (w 0x124c3634099800a 0x13b451285b704fe 0x2c640b788990a16 0xce45558a7907d6) (w 0x1c643728a9b04aa 0x2640b8886b0f86 0x159c2fe8a9b0a9a 0x1da204cc0050bf2))) (q (q (w 0xa0c268876d057a 0x2a63e187190b6e 0x153456c811b86c2 0x20423c828c82db) (w 0x5b2040c8990152 0x5c400285f50bb6 0x1dac2fc854d0102 0x2060028a9b0132)) (q (w 0x1dbc42a830b10f1 0x26640288270716 0x250407084791805 0x226445081210d7a) (w 0x1f5407040a98fbe 0x228431886bd1282 0x26405481710fbe 0x1e1a040ca9b0102)))) (q (q (q (w 0x249c07187a3065a 0x2664af81550cb2 0x169c20e87ff1632 0x18a436885088153) (w 0x1ca070c2df05b6 0x384039c0791222 0x2c645d487870462 0x14ac2f3841d0842)) (q (w 0x169c2af84130bfa 0x20400285670002 0x85c03988b081c3 0x1ffc58c8ba9105a) (w 0x4209841d04f6 0xce4597804501c2 0x2dac5468b770abe 0x11600280810152))) (q (q (w 0x16cc32887110141 0x1c8c16f82db0d22 0x9ec45880490c86 0xce40008bd10b8a) (w 0x2ddc5da84b50462 0x20142af854d151a 0x272039c38b104e 0x1fc437486c30032)) (q (w 0x210420b80730143 0x140228805104e 0x27ac280831e808b 0x1f7c318831709c2) (w 0xce420e866e80e7 0x14ac2d380730002 0x1d541f5407382e2 0x21041c5837313d6)))))) (q (q (q (q (q (w 0x1b640398805104e 0x1140b887df0c62 0x2102022c0050bf2 0x1ce40288270142) (w 0x23c3c180e70639 0x10041b08adc8143 0x2844f5864911ca 0x17f429585e709d6)) (q (w 0x2860478b7708e6 0x10a408b82171185 0x1e2c11881db04f6 0x23c05088031902) (w 0x2ddc5468a530bfa 0x36c314812e8143 0x129c25182df05b6 0x2ea40ed827b0462))) (q (q (w 0x294c05088250f0e 0x2864ef8b77151a 0x167c1d48b6d1779 0x2ed40378a5904f6) (w 0x201441388410716 0xce400080a117a2 0xe72037ca53151a 0x27844128b190832)) (q (w 0x1af444c847908ee 0x18c44a680ef01ea 0x270c33581710fbe 0x1e0a037c52b00de) (w 0x94407180e901a2 0x1af4581847f02e6 0x304c3ef88a10c62 0x139a050c8030fce)))) (q (q (q (w 0x5bc054c6e1079a 0x2284374820308ca 0x2f0409b813b1132 0x88c0c040db8ece) (w 0x9b404e87f7137a 0x162c21e85410896 0x9bc2d8848d091e 0x1b6403c808b01c6)) (q (w 0x1b0c4af8a710e32 0x157c2a687c30fbe 0x38c0688b1681c3 0x249c37487a70606) (w 0x36c07087ef02aa 0x1bc2fe855f0142 0x1404080450bf2 0x2c6404c87ea8143))) (q (q (w 0x1bc05088250ffe 0xcec0028081008a 0x14022806f00e6 0x1f9c01b85208103) (w 0x1a2436140999006 0x18c43f78445182a 0x2863ef86d90d9e 0x26405080db0a41)) (q (w 0x1af431887c30dca 0x226424b84930fbe 0x28633788248133 0x5c4050809900e5) (w 0x17f4022806f0102 0x2712022c52b000a 0x20c44a0830b02ce 0x169c20e806f8ffe))))) (q (q (q (q (w 0x215418586c88103 0x26640288271082 0x142c3788339036d 0x286401880f099e) (w 0x9ec4f586430145 0x14ac2f383390002 0x145c1ca869c81a3 0x413d801f13c2)) (q (w 0x1ae4470850b0672 0xc2c4e286910d2e 0x7e05080d11096 0x20400f806f1049) (w 0xa6c5ba401f8132 0x107431987ff1062 0x1be5b585a70cae 0x206401889f101d))) (q (q (w 0x212c3fd8c970f95 0x12344768b148133 0x5c428580e30dca 0x4ec46384cf1802) (w 0x3cc16784ba8143 0x1b5c374828104fe 0xc2c05087ef124e 0x20c204cc0810132)) (q (w 0x20404c88250142 0x11400f807300de 0x10743ff401f800a 0xe6c55e87e280df) (w 0x26635486270726 0x1f6a050c08b03b1 0xc1c28640d18ebe 0x2f2416d80e505be)))) (q (q (q (w 0xce45c780010f0e 0x1f0c4af86c30d22 0x186a068c7db01a2 0x10cc1b686c504e2) (w 0xaf445083b10c62 0x1bc40587df1132 0x7b2070c8090ffe 0x34400240e78a36)) (q (w 0x155437a811081a3 0x6407783bb08b6 0x1b0c1ed84cb009e 0x4ec2708c1512be) (w 0x1b6436785670fb6 0xd9c08841178fbe 0x155431286f508de 0x132c027801901de))) (q (q (w 0x30544af86c307b6 0x45c070813b09c2 0x5c43ef86cf0db2 0xbf2027c01f01a2) (w 0x34618588a513ba 0x13e027849f1049 0x1bc445b88e902ed 0x1f12070c6e50d72)) (q (w 0x1fea027c04f0716 0x4ec06a892103d6 0x2ad41c784548223 0x38c074848d0dbe) (w 0x1194040885702e2 0xdc4f284710a42 0x1ffc3f38c1300de 0x1f0c37285e71006)))))))) (q (q (q (q (q (w 0xde3ef86bd0c62 0xff4059838f1415 0x12341b0845908aa 0x132c20e8ab5091e) (w 0x1f7c36c86bd07ee 0x142b381110276 0x257c361801901c6 0xc1c02682528223)) (q (w 0x24a441d80ed060a 0x6408887eb05a2 0x18cc4af86c30276 0x36c0ba41118cae) (w 0x20943f780a1013a 0x1f7c31881c90b4e 0x3bc56587ea81b7 0x3dc52784370926))) (q (q (w 0x4ec088801902e2 0xdc06d895f0d86 0x7c00287df0db2 0x1b2a088c567009e) (w 0x38c3ef86d9013a 0x45e361895f0032 0x20b416880e71251 0x35408b882b0fd6)) (q (w 0x179c09d863b02e2 0x18cc3ef86d90c62 0x15441a540d58cae 0x38c62280f70dbe) (w 0x3a428d846515be 0x2264450829b0dd2 0x169c41287ef01b6 0x1c2401b80d5108a)))) (q (q (q (w 0x1d4c3e486fb0e52 0x13c00f80050bce 0xde02780730222 0x225a027c1e518c9) (w 0x1ce35f89e106c2 0x6ac55d83d112e1 0x157c5978cb7151a 0x245445b834c81ab)) (q (w 0x1f6c20e80730d32 0x1ce19c8001011e 0x19e4007810b05ed 0x3545468b3d0486) (w 0x23c039855d0abe 0x1401b83390002 0x71464a80d280e7 0xce4000827b0ce6))) (q (q (w 0x153420e8aa5000a 0xdc19c8001011e 0x142fc80730a3a 0x16dc024872280e7) (w 0x270c069c08f04f6 0x188206dc54d083a 0xf741de84650d62 0xffc447850b0726)) (q (w 0x1afc378804713c2 0xbdc22980490186 0xce4000808f04f6 0x12b406d804f083a) (w 0x11e01b856700e6 0x12435f8af913c1 0x4047841d04f6 0x11c06d851d03c2))))) (q (q (q (q (w 0x23c3798ab6808f 0x1f7c35e83390002 0x2ea2023c04702e2 0x157c06a8243151a) (w 0x31c418404f8bf2 0x168c5d4404f809e 0x1e6c039cc310c26 0x2c7428e8a55021a)) (q (w 0x1cb2063c3390002 0x2cfc06ac4db0ba6 0x15346458607157a 0x1a540f0891f12d2) (w 0x16344e280010d26 0x31c418830b11ae 0x13e027851d105a 0x2d3c2bc8a551751))) (q (q (w 0x2c142ee83e907aa 0x20c44e486110c26 0x2714181830b1736 0x11c02787c30d22) (w 0x11e3ed8037000a 0x14a027c1450b49 0x6943ed40538dea 0x1af4379874c818f)) (q (w 0x1d0c03640db8fbe 0xda43e186e5083a 0x1b40c2805280db 0x36c04580850aaa) (w 0x1f0c37283691652 0x215a029c7df0d9e 0xc1c2d781af0806 0x22404182df060a)))) (q (q (w 0x7ec03b89250f0e 0x1ffc00283390002 0x10f42498b5e80db 0x1a9c26280a70e62) (w 0x1ca43ff812702de 0x290a053c5fd0ea6 0x154c2e0862b053e 0x17243908ad50742)) (q (w 0xc1c30986110b16 0x20c4b08303060a 0x9ec492814f0112 0x5c419c800100ee) (w 0x1d4c38c872900da 0x31c41587ff0f86 0x47808e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,297137347494770285183347638311),(2,2031802),(3,14698537099),(5,571996610354788217590283305126),(6,1761313),(7,98967590600843),(8,15101190177),(9,657604719695413264),(11,14362787926),(15,8523404688230937215008),(16,259998239437394745123934691360),(17,3947873480189763911706),(18,14161666199),(20,1040445326866129038),(21,240186967199498103152342990870),(22,136903090692231),(23,113812742193227),(25,118211393142935),(26,1843233),(27,1008926177124368416),(29,53198971783196262018416775),(30,16644890810),(33,106393737087166692446355488),(34,76473081495313526237380640),(35,8265069188811980546080),(36,1950085030084870158),(39,120410281844875),(41,3800466177831884939296),(43,7933054828629254611086),(44,1058466322848497798),(45,579425458483032206671180611639),(47,136351656837153),(48,54710497992602620552970380),(49,851239157404917786),(50,70730425426523139070091278),(51,936862535705043083),(52,563003285909757984),(55,927843784329928762),(57,76473745497028238454882382),(58,1035951623245709345),(59,3154378766),(61,2176963516271163482127),(64,76170370253860637745037344),(67,1072150977612830372716704178194),(70,14943150779229098213398),(72,17614116836565685034320602353618731014),(73,113809185431598),(75,123324010967339760012238941),(76,65305790046649864566427315038482718796),(77,58830852251686),(78,2914851306262841384966),(79,14228750536),(80,1288072927828508679),(81,1020098863909314469027392127008),(83,1551057614252556746441752143374710575916661812460815245318),(84,67793143044010040792688822061474480142),(85,954876934013198478),(86,579418808948415062281202778248),(87,62870562861605474578579596),(88,9187577554025263587538),(90,123708950945825),(95,9335169522660099391660),(97,1135036308512653446),(100,14698078355),(101,37782510923164063612796950),(104,1121465033873293371),(105,468418347013627936),(106,4612212992916345987121),(108,27447951409),(109,436896997912608782),(110,6678428504497019035787),(111,36573769589008967284244502),(112,13024369633944595070990),(125,13356005718149585920045),(127,1842015682263515158),(129,262470794490301178032954081307),(130,1035883995830878224),(131,118211795673235),(132,3984960645111929495594),(134,1139547610627539144),(135,136355214319802),(137,6936839126394015496732593180819471),(138,13651072556336153288754),(140,3624255521),(141,70730204155722878394630224),(142,50029926727699),(143,824246703276368019),(146,98968060395688),(149,479133691360022663002182931469810781995014),(152,32989308600346),(158,27202970889757340920266758),(159,58830784421895),(161,166029410254889),(165,13355924648407215857675),(167,9298086787111599734799),(168,123709286916241),(169,65893393982526506971267210),(170,32439284269085),(172,1139547610023583932),(177,32439284277274),(178,225330175164934618747859189766),(180,2170472861072396036091805788422154),(184,14362820694),(186,157232310468622),(187,157232310435854),(190,1288059731944095769),(192,98967590625448),(193,116562259992721),(194,12987070831176561827872),(195,53332421566489),(197,98967590600871),(199,126458937524257),(200,1008908581581832225),(202,12214255649),(207,123709487775768),(208,37222704557682281503701266400101351457),(209,911161651793969995355483676712),(211,94018043199622),(212,37480722275687667914407976),(213,124804368777350),(214,13578425000093626638381),(215,222104838832168),(216,1414163272303001611),(217,95117554827398),(218,15101231311),(220,911224822743391332763997691981),(221,202317388062737),(223,56628540203025),(224,1008886590141939745),(225,194620672491619),(231,31131758528153741401669642),(233,69519949702103950332002330),(235,15100747921),(239,1121523315238051975),(241,1040455773166362759),(243,8523413684433464967302),(244,262461121903008507499534090269),(245,32039891792951705940000794),(246,307045401465407365126614745120),(248,16980025523),(250,136904634335400),(252,1288077325875019790),(253,1121522765482352793),(255,1035925232752582790),(256,126455515504777),(259,58830449360938),(260,16913375373),(261,826973265977671980663750361111),(266,47834259308566),(269,50183103494211076549632043348065116204),(270,871547570167794829552848732185),(274,1121523314097201198),(276,1062978719373975691),(277,623978001565526999981395148832),(278,837765199746654346),(279,15503909071),(284,138555109376028),(285,13577362151131591794749),(286,1657393389530521617),(288,67707889642654075755692054),(289,139103993348269),(290,136903829119122),(292,968390482010407111),(293,1396146123604934675),(294,968390482010407062),(295,9298217483321558556807),(303,6125540258509114393754912353017898),(306,463901001343385614),(313,129207314800774),(315,4612163432427173560352),(316,238047421792273),(322,224851805790218),(323,481941788131934246),(324,563013731203301405),(325,15200675629618032336957),(327,71032472544650931802972314),(329,146093548989188213653976989702),(332,11437373171306787553299),(336,17531416866987303042629638),(337,34396654800144120076477581000047853596),(338,56826413423925238221193362),(339,102266662445202),(344,76472823218315266864979995),(345,62871780058454819286024214),(346,436897548205293590),(348,1288072926284955659),(363,986406529317183627),(364,1035951619621830684),(378,32439284351009),(380,262472910368757936162890727470),(382,68727262240828),(391,477413999382888477),(392,3357699275819103510550),(393,123708950913169),(395,927843781712404512),(397,138550948626493),(402,23575750776604730840965126),(404,9334831710354567012497),(407,32038231518424478720802822),(408,76473745623136726347800776),(409,58830784872486),(411,1116992772810178592),(416,936862535436583047),(419,16710778930),(420,32038784983802034270830602),(423,1135036313881780394),(426,986399381552070794),(427,8486430115488344629263),(429,2213875024315052933142),(430,30829305680793252013359110),(431,8523328116590300037175),(433,563008783401017423),(437,1288072927291588630),(440,12027664488512367419398),(445,968317905651630097),(447,102264782405687),(448,1135030811692597264),(450,8043618133502381711411),(453,1008926175781453851),(454,69521130730605173787492486),(462,2150175605860970909711743118884870),(463,11585032692289384095790),(464,3210107309380807507974),(465,43433930907680),(466,8301872591221211742263),(469,68462706006793751885182196917301805088),(471,1396163717200535590),(473,581901642010853752308191379510),(474,3959767069),(475,1558304301049856011),(476,12175256455500821782538),(477,7017976193658078948318875018780687),(480,5301985312),(487,1117005969499742240),(491,30831187478398743689297942),(496,126456051998822),(500,130306826485965),(501,554659404142569025389998751776),(502,544988887333396512),(503,252569087823042508302728773642),(504,104580348519897429308948538),(506,15101173963),(534,13892812833),(539,569520125518051612520117624864),(540,1121511220006453392),(546,104584702257691367991533587),(551,569518311243518187068040265760),(557,26297235985448724523532298),(561,112443752373287389384572978),(568,1585320401323024416),(576,1540279456911474710),(577,4316916457403008253991),(579,6287836686234260446678971253407754),(589,544988886594871328),(591,12281569312),(596,436881602803638294),(599,1967609156999509520645767469121554),(600,16442474578),(603,1558296054712647754),(604,203424886579250),(605,2176950012070290743302),(606,1558295504352788506),(612,120410617364555),(616,128652524994609),(617,2150175605860970909711743118925830),(618,68727262109773),(619,16711753927),(620,1058470171944280203),(622,1837521980522823709),(623,623984043390602868788300202016),(624,3579082731498989117472),(625,563003285037121565),(626,123313975794438577060413468),(632,3579082725447983906838),(633,118211594100883),(634,32340684347767820887670790),(635,123159127375905),(636,3948067150369521066031),(637,128657893703713),(638,166037463359530),(641,5792966772361025167496),(642,8671005660219421368459),(643,76167713706561581011558432),(654,1917155),(655,1884387),(656,1288077325875019802),(657,824246703007867015),(658,179771359182854),(660,218254266155014),(662,222652312666118),(667,196819494387753),(673,1040449725651321031),(682,224851335921670),(683,240188478356759084248898691087),(688,139104932692137),(689,129207314800667),(690,9335110970919221846202),(695,130306826453197),(701,1139523969047036075),(707,123159932780577),(720,1058458625931321514),(724,138554371571884),(725,126458870415393),(726,123157785034785),(732,1121523315976560841),(733,4612167936026800980016),(743,37480131907821365445066780),(753,1179681),(759,222656742391880),(760,986406529451401363),(761,4665508868243878836791349216993312),(769,4612095893826194300954),(770,120410080518283),(773,68726725247035),(775,58830784905258),(778,118211392749703),(780,424),(781,213856219643910),(782,8486466158039661658246),(783,216055242899462),(784,213310893555784),(785,213308745809960),(786,224306009833544),(788,224853617901608),(789,7785300018),(790,3449143),(791,3984933612519854301216),(792,3514655),(793,3547451),(794,2069031110956782516391790958993418),(796,23575750664013640577925126),(798,563008231497457696),(799,15975357781832257380398),(802,222657211752454),(803,138553498501153),(805,136354475720800),(806,15033663521),(807,216057524879400),(809,220455571390504),(810,224854087524358),(811,432),(815,1013412174632255504),(816,3186987),(817,119861197529289),(818,14362001441),(820,224852074258438),(823,4543799557759496958653334488203296),(826,203421664428114),(828,1058470170803470504),(829,3547447),(833,16644489368),(834,8486322008206566809616),(835,203426094538802),(837,13208332681418425950255),(838,213308947136552),(839,6125438744705404038538038238920710),(844,3547457),(845,14430126215),(847,7504798598752546588746912274677800),(848,222654258888719),(849,563008781253206042),(850,213858702778378),(851,213858971246598),(854,3318087),(857,8670987648569691291822),(862,3514703),(866,50032745381907),(871,3514711),(872,1837521980254421017),(874,9002979499001490104468),(875,355816809846669344),(876,3514715),(877,129207314366603),(879,36271058496239748084465688),(881,1035908187906162790),(884,355816809846538262),(885,1008919578443186230),(886,12766061198457352970266),(887,32989308665882),(890,1837521980254511180),(893,3449191),(894,1135035763991093344),(895,139103993176252),(898,136354475212833),(899,38386002177845089706871756599027417120),(900,3416427),(901,3481963),(910,127007486066774),(911,8671010166567828275246),(912,1657384043413250121),(914,1135043459364593742),(915,3416435),(916,3449203),(918,436895348779548721),(919,113260167282721),(921,1053922586415644778),(922,120906233110589793607516210),(925,129757607059595),(929,123323420545417065324085277),(932,3154378769),(934,2147663886),(935,4612122918723365871656),(936,68727262249052),(937,420),(944,1842040974252318760),(958,265738769448304654),(960,817072465820229513076214489098),(964,32438814507037),(972,1531950),(976,10551947481162623344662),(978,571990866924023751547369775136),(987,819735405792378934),(988,837749804301860922),(992,981864992377716826),(993,413),(995,68727262249064),(996,416),(998,1134987379708313724),(999,1058459725644292241),(1000,819754099772031030),(1002,100955858443749603603120145),(1006,129206643695786),(1007,428),(1053,32439284351002),(1067,2147696662),(1078,1504255607157899334),(1085,1117019166458323040),(1086,68723436552224),(1087,4026925088),(1088,1288079525166710806),(1090,1058459725644046478),(1091,14698496147),(1092,127008761258150),(1097,1035947773545725979),(1098,3579064711049474424854),(1100,53332220182560),(1101,129207314391179),(1103,563003285842821152),(1105,68723436568618),(1106,68726658236496),(1107,3481959),(1109,129207314825423),(1110,7785431122),(1111,109417084888105861599985738),(1113,66527366348848),(1115,3547423),(1118,11142297321521979711530),(1120,481918149437308975),(1124,1288082825849298958),(1125,1745010702),(1127,15033565217),(1131,68723436544032),(1132,139104596959389),(1133,1630414673927823402),(1136,3514721),(1137,1612355194233610278),(1139,26391433527334),(1141,707150362641645626),(1146,8264992611671437213754),(1148,1008886590141939808),(1150,8523382168583667310797),(1151,120410416455834),(1152,3481903),(1153,2213825487468333629454),(1154,463901001410535438),(1155,43432856961041),(1162,3547439),(1167,3416445),(1170,4026916896),(1171,32989308706842),(1174,3416411),(1177,68727262240860),(1179,10552519497145680920598),(1182,120410617774219),(1192,86447494243346117275418638),(1194,53332220174368),(1195,1053968771675086944),(1196,166029410254886),(1197,8670987639222433071242),(1199,50031738748950),(1200,1855536377958367264),(1202,1035930179346415643),(1203,1058466322848489614),(1208,139103993151661),(1209,138554371612844),(1211,1040445877024596103),(1212,8634058060696819982379),(1215,8486484158686758821927),(1222,136355146809450),(1223,1441220603456782365),(1224,12987070831177366765585),(1225,1022367149031120951),(1228,1630361895893024810),(1230,1288072926284922897),(1231,129207784136843),(1233,129207784038539),(1236,1058470171944542378),(1239,936862535235256395),(1241,13208413751161735798863),(1242,164380478373928),(1246,16980476085),(1248,16980082797),(1249,1499182),(1250,175934141857824),(1252,139104932765884),(1254,8634112177562647789606),(1256,1657393389530382383),(1257,123705259122711),(1258,120410953367699),(1259,936862531476611143),(1260,120410617798861),(1262,16711065705),(1265,1058466323049431179),(1267,1914056233065988110),(1271,1049461872507076811),(1273,129207314784410),(1274,13355924651156800397354),(1275,819734300642893839),(1277,13577366647034503503951),(1278,117659958435863),(1284,563003285842837578),(1286,16980541613),(1288,916146359718113035518801985586),(1290,1630371791766306890),(1291,563003285842886688),(1293,43433863675930),(1294,15033630753),(1296,120410886234317),(1297,1139539913509298381),(1303,1139539912234213546),(1306,481917599077490714),(1307,1441220603389673501),(1311,50583642497050),(1313,29922832695026112912244742),(1314,12618036867212570648598),(1315,1035946125889749192),(1317,1657384043010449455),(1320,1612355193965133894),(1321,16711999657),(1323,1058460275534078091),(1325,1040455772629491847),(1326,12987052816778924843040),(1330,202324166148144),(1332,76171514150218670611742920),(1333,14429634631),(1334,113808983597131),(1335,8486511180284925698087),(1336,6979977264),(1337,1058460275534569670),(1341,15100780689),(1342,139104597393612),(1346,1049465171377447046),(1350,16980582581),(1352,123708950945937),(1353,129207784546474),(1354,1040445326933483655),(1358,14697521179),(1359,113259361722383),(1360,9187577553474702426318),(1363,1135036313881903306),(1367,936862535503691847),(1368,203426093613138),(1370,16980582613),(1372,1540279456911474743),(1373,124806650757288),(1375,1139547610627612876),(1376,123707273224246),(1384,2039925),(1385,127008022642823),(1386,202317388120111),(1388,119861197570246),(1391,1630361895557636173),(1392,837768498281513018),(1393,62870636594534725597585454),(1395,8523413693231168536710),(1396,13651631037323959394354),(1397,1121523315976626377),(1398,1139539913509036205),(1399,1657391190574424112),(1402,8264934056631018258465),(1407,168229171781655),(1408,111225603109568412704440364),(1410,120410886275274),(1411,129207314858189),(1413,123705595469969),(1416,136349643374625),(1417,8265105228604317564986),(1421,1008909680959914017),(1422,16711999689),(1424,1441220604195110944),(1428,188022327394323),(1429,71032730754029767500349595),(1430,1053968768856514614),(1433,27447975985),(1434,4026794001),(1435,203426363105362),(1438,1139539913509396685),(1440,120410617634973),(1441,1139539913039519931),(1442,16711819465),(1444,17531343052985563827470346),(1445,1035927976699158551),(1447,139103992914077),(1448,1121523315976298665),(1455,112443752373287389384835154),(1458,1049465171444646094),(1461,927841585306673206),(1463,819740898048262171),(1464,927841582420713487),(1465,3506273),(1469,129207314800794),(1470,1135043460975263849),(1471,8707921672960638042284),(1474,1135036313881641130),(1478,119859250954267),(1481,18438258805648117498970122),(1484,120410080764061),(1485,927827290380279867),(1492,927840490828922958),(1493,8486430115490425069607),(1494,15237978922789741264913),(1498,1008905284121591904),(1504,981886985562406939),(1505,9150620988537844391975),(1508,175925887361056),(1509,202317387923503),(1512,1008919572671488015),(1518,747805852612901954708832616486),(1520,14316033520725362335782),(1521,1053968769124950074),(1526,792729752825872427),(1527,129207314800787),(1529,8634112156669644849190),(1530,91277847448039477437923375),(1533,14905446625006609326090),(1534,113809051148334),(1535,113812741693455),(1540,15100780697),(1541,886435798775119776134115835951),(1542,166029410222094),(1543,1010270902270517678032560750642),(1545,8265069188805604884512),(1546,1558295504688332859),(1550,9298167921727169224736),(1551,481917599413035034),(1554,15234662482),(1556,202326851559472),(1557,905307647808536721),(1560,139104932561077),(1561,1842005786189168669),(1562,343),(1567,14462787815433876865048),(1568,1666395640378613799),(1571,8043618185727237685262),(1573,12027736552154121953286),(1577,53882311598165),(1578,371),(1580,9334831712004035788945),(1581,61479310120980861655055242699146149928),(1582,6678442016945168629896),(1587,1053955570891857998),(1588,68726658228266),(1589,136353267761230),(1592,959354692097482902),(1593,13651032017342168522807),(1596,13208350699117684908079),(1598,10994750418568285085706),(1604,1135035762783133774),(1608,8671005666816961405067),(1611,1135026965348057115),(1614,9298212957725321977899),(1629,932356183070220359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2499601 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195422d86f50055 0x214045813302de 0x11c24f88268057 0xe8420a8742808f) (w 0x85404281130aaa 0x148405084971652 0x17cc1b480f703f2 0x1b9440487ff0fce)) (q (w 0x1f7c36786310f86 0x4cc0f984ae80db 0x18c407b8521075e 0x22e3a9862d0fbe) (w 0x218a063c27710cd 0xae42aa40e79146 0x1bd459480f50caa 0x17cc1b481850196))) (q (q (w 0x1b9404587f50ff6 0x1f7c36786310f86 0x1c641d5887e81d3 0x2ad404f410b8f86) (w 0x9ac01d81808223 0x5340ad81570f72 0x26f42c2888712e2 0xf144f986ff0452)) (q (w 0x147458e81110b3a 0x44e59e81108077 0x131c22983c70f71 0x1a943464117898a) (w 0x49c0ba8857010a 0x2bac089810d022e 0x9bc13f803b03c6 0x18c400082d10216)))) (q (q (q (w 0xdec3ef83170eca 0x179c3ff87e700de 0x142958037008e 0xa0c5d680a28077) (w 0x2cf45758110810b 0x193c3688c3e8227 0x12a444a829701b2 0x2aea06cc281025a)) (q (w 0x2d3c06481ab03be 0xc3c3ce83b31136 0x45e546851d0ace 0xc0c1958b6f0045) (w 0x1f4408685a30c26 0x44c5a88aeb0fee 0xa040008a8d022e 0x179c3f580a30782))) (q (q (w 0x45e00287c30a56 0x171c2e4843d0161 0x48628c80b18b86 0x28404e865502e9) (w 0x1b84097c7df0c62 0x2554238846509ce 0x12b4575810d07b2 0x5543e186e50bfa)) (q (w 0x1d4c394829b0242 0x4341958072828b 0x1ce5a88aeb1752 0x4dc04483070525) (w 0xb4460f8077124a 0x1cc2ee88d8829b 0x1e8c416814d0002 0xa6c0908113028a))))) (q (q (q (q (w 0x1d4c394811702aa 0x1401b80470076 0x170428c81b88077 0x11e423a88570056) (w 0x176c58283a910da 0x2a343e88a0d0b92 0x124c06d847114a6 0x1fac3f386eb16d6)) (q (w 0x1af43e187190dca 0x5c43a987290fbe 0x2b84194879e8057 0x294c54687650aae) (w 0x1ffc589890708e2 0x1409387c30dca 0x5340ea407382e2 0x187c2aa865d181e))) (q (q (w 0x4cc0f9801b059e 0x12c039829b075e 0xac07b81f90a42 0x1d4c318862d0e52) (w 0x14ac01d81710fbe 0x11c01b80050bce 0x15843e8402b8bfa 0x2a3428f8aed167a)) (q (w 0x17d421e8ab08077 0x3fa06dca4700e7 0xe3c31286df050a 0x2cb456f814b01b6) (w 0x4232803b0fee 0x1f9c37583c108e2 0x1f0c37285e70fd6 0xee23987530e52)))) (q (q (q (w 0x2bb459e856115c1 0x5f207fc005151a 0x18942e786df0cd2 0x2f8c56f80db071e) (w 0x423280ff1016 0x304c18b80a108e2 0x17f425685e70ffe 0x1f7c31887c30dca)) (q (w 0xec23987530e52 0xac28f87c90e12 0x36e0028037008e 0x27409784650151) (w 0x1f0c372895508e2 0x1f7c31880a102aa 0x2862fe84ad013b 0x2cf454685611751))) (q (q (w 0x2a60aa87a3169e 0x10f453e856f0c19 0x3fe2e185c70b92 0x20ac054882d0a36) (w 0xec06d829b0142 0x1f2438487530e52 0xac28f8047006e 0x14c3f5403b800a)) (q (w 0x16642d940538fea 0x14bc52186f5073e 0x29c4158bab0a36 0x6c16785550116) (w 0xebc025813303e6 0x1b402981f90a42 0x18cc01d8171086e 0x195c38c86310c5a)))))) (q (q (q (q (q (w 0xac3e187df0ea6 0xdc25680050bce 0x24f40d5402b808e 0x1134246869b0192) (w 0x17e42ae809e8077 0x2fb41ad403b8076 0x131c0d58127012a 0x33406c879d05ae)) (q (w 0x1224137827f01c6 0x14fc29e822b091e 0xf641e285f90a9a 0xc2c2f3803b06a6) (w 0x1d8c28e87e70ff6 0x1f9c3f58b6b010a 0xa029c5e70a56 0x1654238839b09b6))) (q (q (w 0x18bc07080211206 0x11cc04780d304f6 0x114c4ea40038616 0x21626c80c30043) (w 0x1c6c48f8ad10c0d 0xc2c2fc854d13f6 0x114c3db40958b1a 0x21404a87f68143)) (q (w 0xc000805303c6 0x1fac3f387fb16d6 0x14ac01580370bce 0x2b4a001c005008e) (w 0x49c475885701c6 0x138c3cf8b1d051e 0x14e28e84ad101e 0x1d4c394829b0161)))) (q (q (q (w 0x14c3ff40958a32 0xe6c2ad4053812a 0x1c04042880b114a 0x426d81e30132) (w 0xc5c0c282d108e2 0x179c4078c1300de 0x1c64372852b095a 0x14c3ef86bd0f86)) (q (w 0xc00280370056 0x159c31e809c80a7 0x3440634085895a 0x21420e83c1013a) (w 0xac00184ad00a6 0x342029c005006e 0x21f426d82cf0e5a 0x1ffc418863d00d2))) (q (q (w 0x14015800300a6 0x32c0c2820a8007 0x1f9c3fd86eb16d6 0x1af43e186e50fd6) (w 0x2ccc37a40538fbe 0x203c03781850216 0xad404587c30dca 0x6c31c408581ee)) (q (w 0x53c099830b166a 0x2143ff8831075e 0x14c0fc85210096 0x1f7c3a986310c5a) (w 0x179c295800302e2 0xe0158047000a 0xe3c3778127051d 0x1fdc17284ab052e))))) (q (q (q (q (w 0x9fc33e86d3043a 0x2640fb80d10f3a 0x1a443e818509b6 0x1bac5b5830b09c6) (w 0x179c3f587e70ff6 0x1f0c38c86e5095a 0x22e23987df0d7a 0x25623282d30dbd)) (q (w 0x11c404a838f14d1 0x179c4078c13030a 0x22c23987c30dca 0x274068863c812b) (w 0x22c2568095083a 0x25e3b08096812b 0x1a443e82d10345 0x1ffc418863d0133))) (q (q (w 0x1c6404580951056 0x2cd431c408b8f86 0x2eac02581330616 0x7e429088310036) (w 0x1b402980e9075e 0x18c4316808b02e2 0xac00187df0ea6 0xe0238037000a)) (q (w 0x150a029c1f306b9 0x1b6246848f089a 0xa6c09980530591 0x1d345ff889880a7) (w 0x3dc38e409586be 0xc40138122813b 0x130a013c54b03ce 0xea42e38031887a)))) (q (q (q (w 0x2cb46348a1505de 0xcba053c1270fea 0x20ec076804d046a 0x4c2054c019124e) (w 0x29ac5f940b18606 0x3b429283708193 0x13d2065c0f701e6 0xb24044829d052a)) (q (w 0x3363a9862d0e9a 0xa54143836f09e9 0x2fcc069c553053a 0x20240e68c0b0592) (w 0x1bec316880b0fce 0x14b45fd40d98ea6 0x99448280510466 0x36e07680f302de))) (q (q (w 0x27c1bb80330499 0x200c52287fe81c3 0x2822074cc351012 0x264440741178886) (w 0x202090c8030eca 0x114c279406f80de 0x5160e185c68247 0x171c21e84c9040d)) (q (w 0x8b20a5c7530e52 0x95419d414d84aa 0x55e1348000829f 0x20adc26b0001) (w 0x954595416784ce 0x5ce3e7800082db 0x79a0bcc25512b5 0x954057417d84aa))))))) (q (q (q (q (q (q (w 0x61612a8b7e815f 0x20c9c2550d65 0x9540ff41a389b2 0x6de12a8200834b) (w 0x20dccb510001 0x2bb400041c383c6 0x2b612a80ac8393 0x20eaca5b0001)) (q (w 0x2a5400041d98452 0x9e12a80268003 0xd1a0edc00d0cc9 0x12e445541df8886) (w 0x2aec00541e18326 0x78e11780168017 0x2d92070cab501c1 0x79e2fc85f50d0e))) (q (q (w 0xf2c4b3815b0b11 0x288c55a809f0cc6 0x74095415b8a3e 0x125c09a8443042a) (w 0x12c5bd82411006 0x14840fc80f7024e 0x22dc3e186e5100a 0xafc00b83f30cae)) (q (w 0x1bd42cc81ba8257 0x18e41c582410976 0x4cc00d8b7b0caa 0x3dc1d781270096) (w 0x5c1f9852103f2 0xb3c0958135857e 0x1f0c38c815b05a2 0x1432b867b116e)))) (q (q (q (w 0x7fe01583ea83ef 0x7de0fb8567057e 0x6340b182b10715 0x7de0fb85ab0b5a) (w 0x1a3a100c0890d1d 0x734164829901f2 0x816227884e8407 0xd22105c6630221)) (q (w 0x202448288bd009a 0xc1c101869e809b 0xb44157804d0536 0x19ec48a827b124a) (w 0x80e3a987290cae 0x153453881a90b65 0x1f0c38c85fd0bf2 0x249416882af04f6))) (q (q (w 0x140fb81a98ace 0x8346148580843b 0x1a7a111c27b117a 0x202414d82f3041e) (w 0xcfc16882cf0446 0x1f0c38c85fd0ace 0x1ca432b8633122a 0x7dc28f821d0ea6)) (q (w 0x24da0fbc0050bce 0x1e0c0cc856501ee 0x144432b88b705a6 0xafc002815b002e) (w 0xc0c0ac421d83ee 0x195c319839f10fe 0x7dc0028567043a 0x1d940a8850e82b3))))) (q (q (q (q (w 0x87420f87d4843b 0xa6c0f3421d8ffe 0x22dc0fb8ab5043a 0x1ca43ef86bd0cae) (w 0x8a60ac80050ea6 0x14840748a9d0429 0xda432b88b701ee 0x564074c8090ffe)) (q (w 0x56615f8229002e 0xebc290801b0975 0x21fc183822b83f2 0x19ec45b82cf073e) (w 0x56416886570c66 0x159c15f8229002e 0x1320acc1f7006a 0x9ec49282d1059e))) (q (q (w 0x562026c657122a 0x7da0acc0050352 0x186a0acc159006a 0x241414c82c90032) (w 0x83c34f8623039a 0xb4416781b105e6 0xa6c0ed827b067e 0x109421080908353)) (q (w 0x12c5bd80811006 0x7443a68857024e 0xfcc4048567058a 0x14e44ee862a8123) (w 0x123c2468361087a 0x195c33d82c901c6 0x1b7a0fbc7530df6 0x5cc02b8a1708ba)))) (q (q (q (w 0x48440184230842 0x1e40938b7b0102 0x7dc161874d10ae 0x4ac23982d30122) (w 0x238440285e70006 0x140ac880f0fbe 0x1a9c42b40919012 0x7dc31182c503a2)) (q (w 0xe7c09a887f060e 0x218c00182d1059e 0x19ec319827710aa 0x1f0c32b8719116e) (w 0xa6c0ac80050ace 0x93c02c40918122 0x224149412b8796 0xb4418389510106))) (q (q (w 0x1f0c3488bc911ae 0x5a0e8c657116e 0x7de10181cd03ee 0x179c15f88d710c6) (w 0x1340ac82038536 0x244101804c8453 0x1360ac80050ace 0x76c2c3813b0c05)) (q (w 0x82458d40918c8e 0x8340938581069e 0x191c18588a3124e 0x147c0ac85ad0536) (w 0x111c0a2404d809a 0xb4c0cf41458dee 0x30241bf422d8332 0xa0c0ce87648483)))))) (q (q (q (q (q (w 0xc6c169887f0f06 0x564126c511074a 0x2a442b424f809a 0x22dc13b8951192e) (w 0x159c09580a98cae 0x946127851f02b2 0x1b5c3d982830701 0x94413b883102aa)) (q (w 0x1340ac8567049e 0x13601a804c82b3 0x159c002822902b2 0x3e40d8861a82b3) (w 0x6c65f082c90532 0x1482026c04d02b1 0x45c40141598ac6 0x1e5a08bc805101e))) (q (q (w 0x43c026422985a6 0x7fc3188158821f 0x53c2b382bf16e6 0x13408981ff802e) (w 0xaa127c2bf021e 0x200a015c04d045e 0x1c6433d866f026a 0x1f0c32b863107e6)) (q (w 0x14ac15f8b73003e 0xb440158135809a 0xafc0a7824f059e 0x93e58e81108057) (w 0x892128c04d021e 0x25c40d58abb070e 0x7644de83550be2 0x53c128859d078a)))) (q (q (q (w 0x6ae15f810f009a 0xac0d582bf03fd 0x134117801e8057 0xb3c1688134803f) (w 0xac15f814f003e 0x7245468bb48057 0x4d6026810f0372 0x209c0ecc3cb0e3d)) (q (w 0x6ac00b80f70dd2 0xafc026814f026a 0xbe20d5c02b100a 0x5c07b84430dd2) (w 0x210409a8519003e 0xac402829b0356 0xae15f814f0ace 0x2c1c1274135831a))) (q (q (w 0xe1445641ab801a 0x7fe3a987290b86 0x294c5da814f0391 0x13408782bf151a) (w 0x6ac08741c9826a 0x21020d5c02b009a 0x20140e481ab1326 0xae01581db026a)) (q (w 0x62c33c83cb0015 0x44c1218a53151a 0xf4c202850e8017 0x3c0c586790a96) (w 0x602007ca53151a 0x2a4c0c289bd0372 0x90c005800f0b3a 0x2c5298aba8017))))) (q (q (q (q (w 0x43c026802b151a 0x9441fa89708017 0x1ffa005c02b0016 0x1342958805010a) (w 0x3e005810f0bce 0x9dc18382d10d3d 0x159c007829b05e6 0x18cc2f3804d0a56)) (q (w 0x43c3a987290cae 0x30c06086d48057 0xac00b81c300da 0x68c005812b057e) (w 0x2b9a015c04d013e 0x344678a1d15c6 0x27c2ef802b02f6 0x152c44482a913de))) (q (q (w 0x55c0b381810a8e 0x8340c2857f0372 0x43c0958b850b52 0x69a015c04d0016) (w 0x221c4cf816d0386 0xf145498b07098e 0xc2015c04d0056 0xa6c41d85c7024e)) (q (w 0x2012018c7530e52 0x9ec085406d8006 0xc42d68158810b 0x22dc1e58585041a) (w 0x16b400740c18cae 0x8342be8030801f 0x5342c240c38a32 0x170a085c0070796)))) (q (q (q (w 0x3c14d811395a2 0x5c2d485190182 0x134005802b0076 0x43c3a98729057e) (w 0xee2d6806c801f 0x13400783c50e3d 0x30e061806c8183 0x16140608b07001a)) (q (w 0x30600783c50056 0x1ca42e3829b00d9 0x3447e843d0ea6 0x3041f489730ade) (w 0xac28c800b009a 0x64406140c1801e 0x8340a680310c0a 0xac28c85850216))) (q (q (w 0xc6060800f078a 0x171c14d8a4b0ffd 0x1f0c3a987190e52 0x3447e843d183a) (w 0x162c1f489730ade 0x2c02680c10062 0x3e007802b0a32 0x2c015c5670151)) (q (w 0x30600580910063 0x102420880930875 0x17242fb855d0a7a 0xea42bf851903fe) (w 0x16a400780c1022e 0x13411780170016 0x2012060c2bf021e 0x2c015806f80de)))))))) (q (q (q (q (q (q (q (w 0x30e060800f0057 0xec005800f0121 0x1912060c0c10186 0x274278817700fa) (w 0x22dc1a28319035e 0x1bc416782d10d32 0x133c09084250506 0x201440788030eca)) (q (w 0x3040b98031009a 0x5cc467800b001e 0x28c42a407d8182 0x137c3198277073e) (w 0x24204ec7c30cae 0x1f4015803b0016 0x7c337402b801e 0x13429582bf1006))) (q (q (w 0x1f600581d0803f 0x316a00fc3f3003e 0xa6c49282d1059e 0x2c04885ac8147) (w 0x28a00fc01f0123 0x159c03780a391ae 0x2c2f3804d0a56 0x43c00f87530e52)) (q (w 0x3e007802b0122 0x200a015c1d90099 0x13429582bf0e0e 0xc2037c02b07e6) (w 0xc6037802b8056 0x2c045ee86011881 0x1c6448a87290cc2 0x1f0c32b87530c46)))) (q (q (q (w 0x9ec49282cf05a2 0x1342958567101e 0x1be005810f0bce 0x1bc3a987290145) (w 0xc400f81930a32 0x43c2f3852b0ace 0x7e0078231009a 0x20c420e80850139)) (q (w 0x1be2b3809c8063 0x1b2042c63d10a9 0x7c29585e700de 0x235c026810f0016) (w 0x159c03680850062 0x13408785e70a56 0x6ca00fc01f0016 0xf2c003800117de))) (q (q (w 0xa6c62a81e08063 0x3c00f80310b5a 0x7cc3464031809a 0x159c10f8661075e) (w 0x18a40a2406f83b6 0x1bc16782d1010e 0x14433d86330e52 0x228c32b87530dde)) (q (w 0x63442a88270616 0x14ac2b385ad0536 0x76c00782310016 0x3e018804d003e) (w 0x3e0078091003d 0xf2c02c814f0001 0x1724144879e8003 0xb4c3c185f51812))))) (q (q (q (q (w 0x110c005880f021e 0x8bc00b80011006 0x7e15f804d001e 0x403e402b8056) (w 0x7c01582bf009a 0x1442000c00f006a 0x10e4287401f845a 0x14440cd801f160e)) (q (w 0x195c31f887e803f 0x159c126801f0636 0x4007800b021e 0x3c005824c8003) (w 0x400585670152 0x3a000c2bf029e 0xca000c001006a 0x1222005c6150706))) (q (q (w 0x3e4ec8abf0492 0x2c00380210f71 0x10f4229805a803f 0x26439940218002) (w 0x1c643e688f90dc6 0x25c3c6402b8f86 0xb4c43e860b0f22 0x31c16882290b1a)) (q (w 0xac09187c30e32 0x2c00f8021001e 0x7e00380050002 0x15c42c882cf1691) (w 0x12c26383a9040e 0xb440fc8521024e 0x195c45b8be31016 0x5c00087c90e12)))) (q (q (q (w 0xd02010c2bf003e 0x2a142fc402b97fa 0x7e403c8031881e 0x2d1401582bf002e) (w 0x22dc5108abf013e 0x7c00280010cae 0xea410989988067 0x6c30e829300a6)) (q (w 0x14841d78079026e 0x19ec45b80f703f2 0x5c3e487090cae 0x13606382d1057e) (w 0xa4c28d80fb08c5 0x4dc02982cf0e62 0x3dc0fc85210d4e 0x1c2432b867b116e))) (q (q (w 0x1d4c394829b0f92 0x13202cc0c705a2 0x840198059002a 0x415f801f002e) (w 0x3fa00ac0050bce 0x1d4c394800312ae 0x7e000803b0536 0x171c1d6846109c9)) (q (w 0x255c457860b025e 0x55437e8855104e 0x1f2438482bf0116 0x1d4c394829b095a) (w 0xec00f80050002 0x3dc37488268043 0x31c01080170006 0xafc00a803b003e)))))) (q (q (q (q (q (w 0x310419940158002 0x2b642fa83610b92 0x1d4c394820b06b2 0x44058be31012) (w 0x191439b85d8803f 0xa5455c8467027e 0x110c0ff81f90a42 0x17f400f8017022a)) (q (w 0x1b3c32b88b7057e 0x179c3a987290fbe 0x44058be31012 0x24c536401f9006) (w 0x203c0908081142a 0x2f8c4058805003e 0x1f2438487c30dca 0x7e00a80050002))) (q (q (w 0x86423813b03d5 0x1ca414d851b0225 0x3cc19240338ea6 0x232441d807b01da) (w 0xcc42288931102 0x40108657116e 0x213c01988508043 0x1400083f30042)) (q (w 0x5401b801f002a 0x121c09b8162802b 0xa6c0ed86570cf6 0x170c3e4870901f6) (w 0x1ca428d85c7088e 0x7e0ed829b0ea6 0x161c00f80ff0c8d 0x16b428d829b18e6)))) (q (q (q (w 0x540ed84fb0b56 0x5600087530e52 0x29f200fc3e110c1 0x131447f843d0962) (w 0x38c16380c88043 0xafc2908857002e 0xce0008657116e 0x2f8c07f8021024e)) (q (w 0x8600087530e52 0x3a400b8ab50439 0x195c45b82bf000a 0x5401087df0d7a) (w 0xde18a8b928043 0x21fc167827f1691 0x31a450a8055006e 0x202c1688021101e))) (q (q (w 0x1f24384880917c6 0x2ad40da40218002 0x54026c005006f 0x134458589d280ab) (w 0x55436b86e90f5e 0x6643c84059905a 0x146c0e9896505a6 0x427f82bf00b2)) (q (w 0x1ca428880ff00aa 0xa6c00a80010ea6 0xb643c8405b8042 0x5a037c2d302aa) (w 0x3ec2e9819f0456 0x22dc15f822905a6 0x1f2438486570cf6 0xa6c3a987290b86))))) (q (q (q (q (w 0xc6c2fa833680f7 0x1ec15f8c0903ae 0x146c2e185c905a2 0x1bc14d87530e52) (w 0x16c037c0c7002a 0x27f2010c0210002 0x20ac00f86e903ce 0x1ca414d82bf0a36)) (q (w 0x9045c6401f8ea6 0x1ca400281130066 0x840008be30ea6 0x1540374033802a) (w 0x1ba202ac0330002 0xafc00b8a1101ee 0x2a843a987290536 0x170c21e85c9000a))) (q (q (w 0xa6c02c801f0b8e 0xcc02a87530e52 0x7e00080150042 0x5600f80350029) (w 0x13d4329829d0e69 0x30344ac8235027e 0x153c2a98bc9059e 0x2f8c605880b039a)) (q (w 0x1f0c34882bf1012 0x1ca437d8657122a 0x7e00a80010ea6 0xa6c15f81f710bd) (w 0x179c0008015003e 0x8600082d510ca 0xa6c460833d17e9 0x9ec4e08b008067)))) (q (q (q (w 0xc14183803307c2 0xa6c01088c10606 0x1f0c38c82bf003e 0x17f400a8657122a) (w 0x171c15688ac803f 0x3c44ac847b09ea 0x734345855301f2 0x2f8c605880b01b2)) (q (w 0x195c48a82bf1012 0x43a987290df6 0xb540d44021802a 0x1ca432b86330cf6) (w 0x842fe80150ea6 0xbd202ac01f03b6 0x76c0108055042e 0x1ffa00fc015003e))) (q (q (w 0xfec20980790816 0x274460683610752 0x203c0e6868b142a 0x1c644048be31016) (w 0x1bec32b89150f86 0x43e487090ea6 0x2632010c01f002a 0x5400082bf0406)) (q (w 0x39a02ac021003e 0xce14d82170066 0xc2c0e681b103b5 0xcc433885f00aa) (w 0x5400f80210536 0x195c48a867b0c66 0x6c02940158002 0x7e4290801f826e))))))) (q (q (q (q (q (q (w 0x52010c3af01ee 0x8bc0364033807a 0xcc44014053802a 0xfcc2dc83d700ab) (w 0x428e806d01ee 0x5c40280150a56 0x1660198053057e 0x410e83590219)) (q (w 0x22dc28e8aeb045e 0x43ef86bd0cae 0x16e02c8033002a 0x154221811d0c69) (w 0x14ac28e83f30b72 0x2674169865e80ab 0x148402580550ffe 0x22dc00a80f703f2))) (q (q (w 0xafc00b80010cae 0x156019805900b6 0x48c16b81b31769 0x5543c687a9151a) (w 0x8bc16980450006 0x14740dc8aeb0386 0x5402a803d0002 0x860108016808b)) (q (w 0x19ec45b82bf008a 0x5402a852b0cae 0x130408d8488808b 0x17242a6862b087a) (w 0x17e40eb83f50826 0x67c04f850f0bea 0x2ad414d851d15d6 0x22dc15f81b50042)))) (q (q (q (w 0xb4c00086570cf6 0x15401e8045156a 0x16b2022c0150a56 0x316202ac17b0a22) (w 0x6345da8163024e 0x19344678a8d02f6 0x5428e80330372 0xd4000804500aa)) (q (w 0x1d3c17e4033808a 0xb2410a85bd1266 0x2cc31c801b003a 0x200c24b80070f72) (w 0x14841eb80950096 0x14c00b80f703f2 0xec11e83f303aa 0x14ac28e82bf100a))) (q (q (w 0x195c33d88b70e32 0xb44019880f1016 0x93400a80010f86 0x7c42b401b8066) (w 0x19ec14d82c90e9a 0x10f424680e30cae 0xa6c2fa85c90c56 0xafc00d803d0042)) (q (w 0x19ec45b80150a56 0xd0c2dd40158cae 0x191c18582fd0ba6 0x154019800109f6) (w 0x53c00a8035002a 0xc645804001857e 0x23fc08640158b1a 0x11b406b84568037))))) (q (q (q (q (w 0x2c0200ec4c502c2 0x1f0c16783190e32 0x7e16a827b124a 0x1a2010c8d710cd) (w 0x1fc43fd87ef099e 0x2c2019c0010fce 0x2ac5bd89c9024e 0x8340dd87630126)) (q (w 0xf2c2bf85890b16 0xeec00b403b8256 0x1fbc42b817502b6 0x1c6401d8bc10066) (w 0x2dcc3e186310db2 0xfcc00087e70fe2 0x270c2b3851f000a 0x2b7c62986208077))) (q (q (w 0x5d402180f50d4e 0xf603c80930e9a 0x1c00580a1001d 0xac01e80308017) (w 0x288404f838f168a 0x1f9c55a800b002e 0x23843188b2d0fee 0x1f2438480010fbe)) (q (w 0x1ce2005c0050076 0x132c1db8b5f0aaa 0x1ca4270844301de 0x1232007c95f0ea6) (w 0x38c007801700e6 0x311c3f7813f12be 0x1f9c2f385fd0016 0x1b6459687f70fe2)))) (q (q (q (w 0x1d4c39487f50fbe 0x2e000803b000a 0x29c007c5370045 0x2c3fd80330616) (w 0x1f9c3fa8b2d0fee 0x1d4c39486fb0002 0x270c01d87c90e12 0x34406a82fc8017)) (q (w 0x1fec185887d00d2 0x14743fb85b90662 0xae11787f103b2 0x8bc015866f0fdd) (w 0x141f980010fce 0x2e4e1800b0a56 0x2a015c359157d 0x21fa005c0010232))) (q (q (w 0x43f38309061e 0xa0415581e88063 0xed443f86ef0466 0xc2019c12d0612) (w 0x2c560879d0ace 0xa0401140318002 0x43f3887f0047 0x2b043ce8309025a)) (q (w 0xc43fb87e70016 0x408c89c30002 0x1f0c14589248017 0xee20989d68063) (w 0x249448a830504bd 0x85c01ec27b0cae 0x2a021c00110a2 0x117c3104045829e)))))) (q (q (q (q (q (w 0xea40598a090c36 0x104c52b840d0f72 0x12e50b889f072e 0x1e0c1f88197023d) (w 0x18743dc81870752 0x203c1058c9102e2 0x22404188850096 0x2584496876500f2)) (q (w 0x1f0c3e4874900ee 0xb4402880304f6 0x147c0c98005008a 0x166c56a404b8016) (w 0x186c311870f0aa6 0xc1418380890106 0x249403b80b312c2 0x305442287c104f6))) (q (q (w 0x305442087c30e32 0x1f240bc892d0752 0x288c10581711922 0x14022802d0bfa) (w 0x2c28f81930ace 0x41c12240538096 0x22140b88057091a 0x215c3bc80e30776)) (q (w 0x325c425807900fe 0x235c496863112a2 0x1141f987c90fbe 0x147c0c98567000a) (w 0x12c02980558016 0x2240b784d28097 0x2014401807707ae 0x93a029c00b07e6)))) (q (q (q (w 0x401e820d145e 0x14c00580050a56 0xb4139822f02e2 0x14ac2b38005008a) (w 0xb413940578096 0x1c7202cc005008a 0x12c295856700a6 0x1e94425405380b2)) (q (w 0x11400588d7183a 0x14c02c80570096 0xde00280370097 0x21fc3b28a910635) (w 0x2c13d865704f2 0x12c01b805500a7 0x1f2449683ba80ab 0x325c425807710ae))) (q (q (w 0xfcc01b805311ae 0x8bc0b885670016 0xde025805500b2 0xe340c18a73013d) (w 0x140c06b8c710082 0xb428281c101fa 0x233c326800d02f6 0x2d3c0a6404b943a)) (q (w 0x93c517842b00ce 0x160a02ac0050016 0x162c2ff83a9184a 0x8341078b01182a) (w 0x28fc4968719052e 0x1f243e186ef0262 0x2c0c6838b04f6 0xc2c221852b0bce))))) (q (q (q (q (w 0x16b40ed80590b0e 0x1402580550c8e 0xdc022864d119e 0x118a008c0370022) (w 0x20c35082a10e6e 0x1c9c15780378112 0x2cc3e4892500ee 0x179c0008be30f72)) (q (w 0x14016800b0022 0x27a025c007008a 0x2ac20783bf09ae 0x2cc0b440558306) (w 0x1543ba8013042e 0x1e403f80830436 0x1df448a8305060e 0x9ec0008657124a))) (q (q (w 0x1140058007005a 0x12c00280110056 0x22427a40138bfa 0x1dc29b8c690166) (w 0x20245f1880f0f72 0xabc3a986fb1016 0x239a025c00b124a 0x2cc0418c9d039e)) (q (w 0x1df418388d70436 0x2454157804b0a0e 0x9ec0008657124a 0xb400880130016) (w 0x4e0038045000a 0x47422480b70b8d 0x1dc39382af006e 0x2f8c40187c9124a)))) (q (q (q (w 0x4400285e70002 0xe441b8404b8016 0x14e45388847073a 0x154c10b82ed139a) (w 0x1bec0e781af11ce 0x1a8430f86ab0ea6 0x1e4a02ac0830112 0x3bc072817103f6)) (q (w 0xa7c0998a3510ae 0x86a02bc00b000a 0x1df4157830700aa 0xfcc000827b124a) (w 0x15c32b89150016 0x4c0258011008a 0x17ba02ac5fd0097 0x1c8421081af0ba2))) (q (q (w 0x14dc26782110ea2 0x16344e88925055e 0x20245f1880318d2 0x1c6437d88d71016) (w 0x1f0c3a98c1d0096 0x154009800b0022 0x5615780148027 0x200c1f7816f07ad)) (q (w 0x5c400a880f0662 0x9ec03b8083045e 0xfcc4058805138a 0x1c64348852b0bce) (w 0x14742dc800b0f86 0xcc464e404b800a 0x446b803d045e 0x14742dc800b0a56))))))))) (q (q (q (q (q (q (q (q (w 0x25e401e4055800a 0x14ac00580010f4a 0x14ac025804300aa 0x11400880130016) (w 0x146c0a181ec8027 0x10e32b8915042e 0x218a025c04d0025 0x235c49280210086)) (q (w 0x2c00880050bce 0x86009804b00a6 0x14c5908c9d0079 0x14ac3e1869104f6) (w 0x44000804b0042 0x1872009c0130016 0x63413d806500f2 0xb42d5860f0752))) (q (q (w 0x13ec10b8045001a 0x1400580110b5a 0x18c0a940218026 0x1c42c380670276) (w 0x16e412783310856 0x5ec00580050042 0x16b4467842d001a 0x4c008851d09f6)) (q (w 0x57c05280aa8043 0x35c0a08c710a06 0xb400381c101fa 0xb650e88cf02f6) (w 0x2c2c3813b0d45 0x191c00884fb0b5a 0xb2021c0130042 0x84323804311b6)))) (q (q (q (w 0x10b400287c90e12 0x4427d8217008a 0x2d400985ad0016 0x1fc2005c013085a) (w 0xe00580010006 0xe001800b008d 0x1c944188c670f8d 0x1864453854f1366)) (q (w 0x229c28d800e8023 0x1864019812d0612 0x1f9c56087f50f3a 0x3e00189c30002) (w 0x1df4009c00b062d 0xc53d827b153e 0x2e6a010c00b001e 0x8400989250782))) (q (q (w 0x542007c00f0016 0x249418d8515156a 0x8c3c4402194f6 0x1e74019812d0612) (w 0xc00087e71582 0x6743bd40239386 0x98c54f8a7b0042 0x240400582df03e6)) (q (w 0xba434f827b0c32 0xc141848307042e 0x4c492887d007a 0x14ac001800104f6) (w 0x1d4c39485e7001e 0x464001c023000a 0x69457a400f8002 0x10f44f14013836e))))) (q (q (q (q (w 0xda452282150b0e 0x860ed87df0d9e 0xb3415382b700c1 0x268c009802101c6) (w 0x2c27b817b133e 0x40ca85ab0c9a 0x1812009c1c10a3e 0x27d430785870752)) (q (w 0x1ac00984fb042e 0x193400584f70382 0x16ac30c870b0b5a 0x65450e817b0a46) (w 0x7d2009c0010006 0x35c2818c2b007e 0x2874326801301fa 0x140008003032a))) (q (q (w 0xc0bd8511001e 0x862f180028027 0x2b9c16685190ce9 0x62c02e80dc8047) (w 0x8343ee85a1015e 0x8c0e281dd12b2 0xf2402785870886 0x340bd8c71013e)) (q (w 0x1ca430c8901001e 0x2c7400581db0ea6 0x140098001032a 0xc326806b143a) (w 0x1b6c2c340238042 0x16cc2c5873b0f42 0x2b9c2a4827b0a9a 0x70401180e30596)))) (q (q (q (w 0x16b43e18719001e 0xe2427b87df0c62 0x4c0008195163a 0x340058021000a) (w 0x19340bd811f0006 0xc50e8001032a 0xb3462e82a68047 0x240f281010072)) (q (w 0x6000819502f6 0x147410b84fd0a95 0x41c4802309f6 0x3430c8901163a) (w 0x16b432680210026 0x140018a1d0016 0xc0bd8511001e 0x33c062815c8003))) (q (q (w 0x1617380008007 0x264308c6910d1 0x2005c3210001 0x524000400f844e) (w 0x860a380008027 0x2011c3010001 0x14110402d864e 0xe619a80008067)) (q (w 0x201ec7990001 0x1447a403f85f6 0x1165a180008087 0x2023c00515fd) (w 0x145ee404b9682 0x13e002813c809b 0x2029c00518f9 0xa9400040559732)))))) (q (q (q (q (q (w 0x15e00280da8003 0x152002c005006d 0x171a01bc02d0af6 0x3b405b80b9165a) (w 0x1fd463487fa80b3 0x1e744c787fa80b7 0x16c3fb405d9582 0x5d400c885680b7)) (q (w 0x1dda00cc7df0c62 0x31e2030c861037e 0x1fec431886716fa 0xb5401887f480c7) (w 0x186448089591786 0x159c2fe820d0063 0x14542d54065807a 0x9ec5e588bd0826))) (q (q (w 0x1c6410686130b16 0xf430c89010f86 0x19401f819502f6 0x184c12380be80cb) (w 0x98201fc065007e 0x19613d895906ae 0x147c09586191202 0x4745214067807a)) (q (w 0x1a8426a878080d3 0x6bc04185cb0d6e 0x9845e1897f0c52 0x9ec4ac8319062a) (w 0x186448089250062 0x37a035c3cf07e6 0x2f0c4bf8b4b02d6 0x9ec4ac8261117a)))) (q (q (q (w 0x6540ed86191202 0x7bc033806b007a 0xf42b3800f0302 0xb5402d400f841a) (w 0x3c004c98d0012 0x5d2007c03f041a 0x17f4018403f80ae 0xfc3a640578ace)) (q (w 0xabc12e8200807f 0x2cc0f7827b00ee 0x8c0008243024a 0x240402b89250606) (w 0x3c01e851f0c32 0x19e0fe8ad480af 0x1ae118858b035e 0x2cc29680bf0c26))) (q (q (w 0x1dc00080890106 0x1c644928303055e 0x3c01e80570f86 0x17c0eb864a80af) (w 0x15c02fc18d0d06 0x16040358b8480af 0x163403384f480d7 0x1ac4c6800900c6)) (q (w 0x404480b30d42 0x9ec18182af0092 0x195c38c88a7124a 0xf428f87c30c32) (w 0x8a004c057001e 0xc0114067869e 0x16041a782090002 0x1ae14880228007))))) (q (q (q (q (w 0x147c0bf80030471 0xc4c030400382f6 0x1d401e8aef1622 0x163456a887b04f6) (w 0x6343e18719007a 0x13e4008882e80c3 0x1b616a88608023 0x263403180610022)) (q (w 0x240ed81950006 0x3c02b8619114e 0x113c00b4003807a 0x4145118b7b01c2) (w 0x9ec28f88bd00ca 0x2cc3474009807a 0x3e106825d0002 0xc16982d10012))) (q (q (w 0xe8c49282af0606 0x195c02480890e92 0xf413d86191202 0x14c459480048013) (w 0x1f0c38c8ad50212 0x1864480895904f6 0x73c077808c8023 0x2564008823f035e)) (q (w 0x249415786191202 0x9ec32b80490106 0x1f4400b81ef001e 0x2dec121820b0fde) (w 0x243fa87eb1446 0x147c1d180490112 0x195c2fe80030bce 0x1c9c3ef86cf0c62)))) (q (q (q (w 0xc0c30c89010f92 0xf413d8925055e 0x8d44da804c8013 0x170c2c880688023) (w 0x23fc2e48ad5108a 0x17e407085f50a9a 0x20c0448925055e 0x1c6413d86570092)) (q (w 0x2b2026c03d0f86 0x1c00d81830082 0x13400b82050056 0x1dcc16282c109fe) (w 0x19442f8791020a 0xe8c10688bd12b2 0x195c02480790e92 0xb4c13d86191202))) (q (q (w 0x6b200dc03d05a2 0x1a3c38181af039a 0x6c00080b30a5a 0x1c9c00185e705a2) (w 0x249415783030f92 0x12404180890012 0x9ec30c89010cae 0x6e01e87c30e32)) (q (w 0x1fbc10680bb0295 0x16408e800110ae 0x2cb43fb80050166 0xc2f380490036) (w 0x1f2439386570bfa 0x9ec49282af0606 0x14a002c009007a 0x6ba004c237136a))))))) (q (q (q (q (q (q (w 0x215c18c88450c8a 0x19416288630256 0xb4449288e7117a 0x9ec03b8089059e) (w 0x3c00dc6191202 0xc0c16780770112 0x147c13d892505a2 0x12da007c6191202)) (q (w 0x108c21083a902ca 0x1fbc553889f099e 0x17409588850fe2 0x1e4044808316e2) (w 0x1d2403b827b0ec6 0x1b6428f800f0ff6 0x3e3e186910fbe 0x218a015c6610065))) (q (q (w 0x2019c85f002a 0x22f4347820d0166 0xb3c0448033039a 0x249416880490606) (w 0x1f0c38c865704f6 0x2dc2020c6191202 0x97419980790076 0x1fdc03b89d1142a)) (q (w 0x1fd43fd8b2d00b6 0x1c643e487090082 0x142f3800f0f86 0x88a002c003007a) (w 0x24043e187190a3e 0x65401a85ab0c32 0x26c0698114801f 0x161c00784fb0666)))) (q (q (q (w 0x16ac016801d039a 0x5ec01a864d143a 0x1c9c0ca81db001a 0x834033400d8f92) (w 0x29bc53d87ac801f 0x7601e81cd0d0a 0xb244ac8291001d 0x6340bf8189003a)) (q (w 0x6540ed851f01ee 0x1d4c31686191202 0xd427d400f807a 0xa7404484f5005b) (w 0x2564164826305a2 0x5fc0c4801d059e 0xf407b827b031a 0x1864480819503b6))) (q (q (w 0x3c00ec7530c5a 0xc002803d001a 0x3cc13a84f48007 0x1d34482803f00b2) (w 0xb3c39487df0c62 0x95c02440058ea6 0x834035400d84ba 0x1f7c318803e8077)) (q (w 0x1060478c6a807f 0x159c01e82590061 0x7c401140318bfa 0xc4473820d0047) (w 0xfc0e680030016 0x2a34036803d0ace 0x6f45c240318006 0x83428f801a807f))))) (q (q (q (q (w 0xc28f8031007e 0xac3114031807a 0xb4400889588057 0x1fe2008c27b124a) (w 0x1262fe823b151a 0xea44ac86c5039d 0xfc5538319041a 0x22143f780490ff6)) (q (w 0x20c5b889f716f6 0x1fd4492807700f2 0xaa428f85670062 0x24043e187190006) (w 0x332018c03d0c32 0x8642a983c10196 0x18644538c79072a 0xaa01fc1cd0666))) (q (q (w 0x1411a803f0106 0x240449282d112b2 0x1615481cd0c32 0xc0c0198c3110c1) (w 0x1413d892505aa 0x81a002c7c30e32 0x9741b08413135e 0x229c4718a511166)) (q (w 0xcca015c0790c32 0x3420983a9155e 0x1fec02d89d1142a 0x2dc401587f91862) (w 0x1dc13d830300f2 0x1fd459687f7124a 0x1c643858031000a 0xf43e186190cae)))) (q (q (q (w 0x73447340058006 0xc64f38618801b 0x2dc2019c0ed0495 0x1201fc03d16f6) (w 0x63c2d5400f801e 0xc0058022809b 0x9ec0064003801e 0x65401e8003041a)) (q (w 0x1400e8005009a 0xb4418a80088007 0x218c492801f0036 0xb4434740058ace) (w 0xb3c004cbc904f6 0x3b40418005039a 0x147c42b801902ea 0x1f7c3188003024e))) (q (q (w 0x186448087c30d22 0x1bb45534005807a 0x4ac44287f10fde 0x1e45b889f700ba) (w 0x143fd807704f6 0x1f7c3e186d90d22 0xc093851f007a 0xb3c162868e800b)) (q (w 0x2e5e4827b05a2 0x4c4d48615034d 0x147c4cf8a230416 0x1a4400c800a801b) (w 0x3b430c89010f86 0xc093803d10ae 0x14b433f82e4801f 0x7bc00b80ef01d6)))))) (q (q (q (q (q (w 0x1243fc87d1001a 0x20c49282af0476 0x1c6407181750486 0x215c00c87eb0c62) (w 0x147c50d87df0f86 0x1fd42fe8567024e 0x3c0018005007a 0xabc0158462800b)) (q (w 0x1ca4492827b008e 0x1fdc3fa8b2d0ea6 0x1cdc33b8a1b0fd6 0x1ca442b80590d42) (w 0xc09381750ea6 0x1401e8657116e 0x14ea006c5fd001e 0x9642da83a91976))) (q (q (w 0x16c2c68a1504ba 0x1d4c37d87c30e32 0x1fd459687c90e12 0x343fd80790fee) (w 0x3c50d81750fd6 0x140938657116e 0x2a002c03d0006 0x1a44044885701da)) (q (w 0x2e32b89150f86 0x24543e186910011 0xcc16482ab0cae 0x2632b867b0112) (w 0x10441dc83610621 0x81c2b983a907be 0xaca006c7c90e12 0x3e3e1871914ca)))) (q (q (q (w 0x1ad400682cf1485 0x22404180790a52 0x71c12e816f011e 0xe4c241400d807a) (w 0x2ca4240862b08ce 0x163c00680bb017a 0x96c12e800f0b22 0xf43ef86cf0012)) (q (w 0x2c117801702de 0x6ba004c03d000a 0x1e8a006c703035a 0x4a44128001006e) (w 0x34350808d0166 0xb4416783031862 0x23c63582d5124a 0x195c45b87c30e32))) (q (q (w 0x32000c16f024e 0xcc416788470c8a 0xb5449282d10b72 0x41178009131a) (w 0x1474002852b0016 0x1f0c38c803d0112 0x195c48a8c0c8003 0x263a682c5007a)) (q (w 0x1dc01e40018002 0xa8c61984dc801f 0x126c52e842307da 0x1a0c17081d70fe2) (w 0xabc13d85fd0ff2 0x184a009c03d124a 0x176c3e8809f0b46 0x16e452985f51862))))) (q (q (q (q (w 0x1b9449283030026 0x27dc11780170f86 0x4007807916e2 0x6002803d0a3a) (w 0x6601e80410011 0x23412780451049 0x5bc16882cf001a 0x2c4928719116e)) (q (w 0x179c29587c30cae 0x64004803d011e 0x2ae200cc0050002 0x1a842238b291896) (w 0x1b3c38c800d0d5a 0x1f7c3e182d1059e 0x12006c089124a 0x3200dc019045e))) (q (q (w 0xf4004800d85aa 0x641f980050a56 0x3a00cc01b002e 0x6400dc03d16e2) (w 0x22140148110803b 0x7403b807913ee 0x140008019007a 0x1f7c47080128003)) (q (w 0x5c007807913ee 0x64000801d045e 0x18aa000c005007a 0x4435082c1017a) (w 0xb441678601035e 0x7c49289150b2e 0x20c429586570016 0x159c0048001011e)))) (q (q (q (w 0x7a005c005007a 0x2404788311912 0xf400080050a56 0x3dc0f140098016) (w 0x8bc004400b8e9a 0xfcc006400f800a 0x14ac0078017007a 0x2600280090016)) (q (w 0x843ce400b8036 0x1a6403b8a37007e 0x12da006c03d0cae 0x108451f84930206) (w 0x133c50b8443072e 0xfcc00687ef113e 0x8bc00b87df0db2 0x243fd80050016))) (q (q (w 0x1e72006c5670002 0x1fc4007cac1146e 0xf432b8699001a 0x3600080090ff6) (w 0x542ac874f14b9 0x27444928ad50846 0x1c643ef88e104f6 0x14ac3f8858d0f86)) (q (w 0x1fdc3fd822f002e 0x195c34c800d001e 0x2c00087fb007a 0x601c8009000a) (w 0x2ca2002c03510a9 0x13c14e844715d2 0x98c02881c50396 0x13dc5e8836b0062)))))))) (q (q (q (w 0x1f7c367863101ee 0x1d4c3948657122a 0x12b4288800983b6 0x9ec0bf818d02f6) (w 0xea005c03d0002 0xdac0ef8031024e 0x13dc2c3804317a2 0x3dc2fe80350c9a)) (q (w 0x360ed87df0c62 0x199c2a680530b65 0x72c1b0852d0a92 0x98c09c8215038a) (w 0xdac22184450062 0x3dc27b858717a2 0x1f7c36c86cf0c62 0x1f0c38c8657122a))) (q (q (w 0x9ec005851103b6 0x40ca817b031a 0x22005c567007a 0x5fc0c6819504f6) (w 0xf40bd84ad0a22 0xd8c2c340098002 0x2744209851509ee 0xb413d800d000a)) (w 0x76c3e1871902f6 0x17c000818d007a 0x40ca800b0012 0xb)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,32),(1,15436529818),(2,15503835318),(3,14698537099),(16,14698127515),(18,14161666199),(19,69823804902878944072769583),(23,113812742193227),(26,1843233),(28,183),(30,46),(37,14698561693),(42,14698496157),(79,14228750536),(190,8523413684433464639535),(202,12214255649),(208,37222704557682281503701266400101351457),(237,704545),(266,47834259308566),(606,1558295504352788506),(654,1917155),(707,123159932780577),(806,15033663521),(876,3514715),(898,136354475212833),(916,3449203),(919,113260167282721),(937,420),(1007,428),(1125,1745010702),(1127,15033565217),(1211,1040445877024596103),(1294,15033630753),(1341,15100780689),(1359,113259361722383),(1435,203426363105362),(1512,1008919572671488015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2499601 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x23c5e88a7b0e5d 0x3dc0c688cb153e 0xf400081db032a 0xe40028003024e) (w 0x114401281a0800b 0x1c0bd809f0096 0x1e50e864d119e 0x25dc01c851d02f9)) (q (w 0xefc0038379085e 0x1401e80550796 0x1e000864d119e 0x8400380390005) (w 0x2003c0010c9a 0x1e0038009806a 0x1ca40bd8b37004d 0x110c10a83610ea6))) (q (q (w 0x1e4017400b83b6 0x1f7c36c88cb097a 0x65407b800a801b 0x76c01e8587143a) (w 0x2e01c80070002 0xe40ca82d50e09 0x2e00480010016 0x49c10a83610019)) (q (w 0x140ca800301ee 0x1c2c384430016 0x2401c800103b6 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h17 h28 h32 h50 h55 h56 h57 h59 h61 h79 h95 h96 h97 h108 h110
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2499601 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4054,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z999 82),(R Z1983 u55 55),Z3195⟩,⟨(R u15 Z309 15),(R u56 (R u32 Z1200 32) 56),(R Z2193 u59 59),Z3589⟩,⟨Z546,(R Z1498 u125 125),Z2446,Z3794⟩,⟨(R u15 Z781 15),Z1789,(R (R Z2748 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4101,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1048 u17 17),(R u56 Z2025 56),Z3321⟩,⟨Z377,(R Z1256 u17 17),Z2235,Z3635⟩,⟨(R (R Z615 u92 92) u108 108),Z1533,(R (R Z2539 u97 97) u121 121),Z3831⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1829 98),Z2789,Z3947⟩⟩,⟨⟨⟨Z185,Z4124,Z185,Z185⟩,(R u82 Z1103 82),(R u57 Z2070 57),Z3445⟩,⟨(R u65 Z434 65),(R u28 Z1343 28),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3696⟩,⟨Z651,(R u32 Z1620 32),Z2630,Z3861⟩,⟨(R u82 Z914 82),Z1881,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3998⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4156,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3517⟩,⟨(R Z510 u66 66),(R u32 (R u28 Z1412 28) 32),Z2344,Z3749⟩,⟨(R Z720 u110 110),Z1746,Z2693,Z3900⟩,⟨Z961,(R u34 Z1916 34),(R Z3013 u121 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1012 82),(R (R Z2005 u111 111) u119 119),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u15 Z317 15),(R (R Z1230 u96 96) u120 120),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3595⟩,⟨Z558,(R u32 Z1503 32),(R Z2458 u64 64),Z3803⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z1794 u97 97),(R (R Z2752 u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4107,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1065,Z2039,Z3328⟩,⟨Z400,Z1288,Z2242,Z3642⟩,⟨(R u15 Z619 15),Z1545,(R u98 (R u82 Z2587 82) 98),Z3837⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,(R Z2805 u120 120),Z3952⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4131,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1113 82),(R u57 Z2083 57),Z3464⟩,⟨(R u65 Z443 65),(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3716⟩,⟨Z663,(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),Z3874⟩,⟨Z924,Z1888,Z2965,Z4008⟩⟩,⟨⟨⟨Z244,Z4167,Z244,Z244⟩,(R u95 Z1166 95),(R u34 Z2134 34),Z3525⟩,⟨(R u15 Z518 15),Z1452,Z2355,Z3760⟩,⟨(R u15 Z725 15),Z1763,Z2706,Z3906⟩,⟨Z966,(R u98 Z1937 98),Z3085,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4079,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1027,(R (R Z2010 u111 111) u119 119),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨Z323,Z1235,(R (R Z2222 u111 111) u123 123),Z3614⟩,⟨(R Z563 u79 79),Z1510,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3813⟩,⟨(R u32 Z793 32),(R u34 Z1800 34),(R u56 Z2757 56),Z3934⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4113,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,Z2046,Z3337⟩,⟨Z404,(R u28 (R u18 Z1303 18) 28),Z2283,Z3661⟩,⟨Z628,(R Z1549 u96 96),Z2604,Z3842⟩,⟨(R u82 Z901 82),Z1866,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3959⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4136,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1121 82),Z2097,Z3489⟩,⟨(R u65 Z450 65),(R u32 (R u28 Z1399 28) 32),Z2333,Z3724⟩,⟨(R Z668 u79 79),(R (R u34 (R Z1729 u2 2) 34) u50 50),(R u56 Z2653 56),Z3882⟩,⟨Z937,Z1898,(R u57 Z2971 57),Z4018⟩⟩,⟨⟨Z288,(R u32 Z1184 32),(R (R Z2166 u108 108) u110 110),Z3542⟩,⟨Z528,(R Z1468 u31 31),(R u63 (R u15 Z2392 15) 63),Z3764⟩,⟨(R u15 Z739 15),Z1768,(R (R Z2721 u55 55) u61 61),Z3911⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4088,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1039,Z2016,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z336,Z1247,Z2229,Z3619⟩,⟨Z593,(R u32 Z1515 32),Z2488,Z3826⟩,⟨Z816,(R u34 Z1811 34),(R u56 Z2769 56),Z3942⟩⟩,⟨⟨⟨Z172,Z4118,Z172,Z172⟩,(R u18 Z1087 18),(R Z2060 u120 120),Z3385⟩,⟨(R u1 Z421 1),(R u82 Z1323 82),(R Z2299 u61 61),Z3680⟩,⟨(R u15 Z633 15),(R u127 (R u95 Z1597 95) 127),(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨(R u82 Z907 82),Z1874,(R (R u56 Z2885 56) u64 64),Z3986⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4144,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1132,(R (R Z2115 u97 97) u121 121),Z3496⟩,⟨Z489,(R u28 Z1404 28),Z2339,Z3739⟩,⟨Z702,(R u98 Z1739 98),(R u56 Z2665 56),Z3886⟩,⟨Z950,Z1905,(R Z2991 u50 50),Z4024⟩⟩,⟨⟨Z300,(R u32 Z1190 32),Z2179,Z3575⟩,⟨Z532,(R (R Z1473 u31 31) u61 61),(R u63 Z2399 63),Z3784⟩,⟨(R (R u15 Z750 15) u31 31),Z1778,Z2732,Z3917⟩,⟨(R u18 Z983 18),Z1965,(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4055,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1000 82),(R Z1984 u55 55),Z3196⟩,⟨(R u15 Z314 15),(R u56 (R u32 Z1202 32) 56),(R Z2195 u59 59),Z3591⟩,⟨Z547,Z1500,Z2448,Z3799⟩,⟨(R u15 Z782 15),Z1790,(R Z2749 u119 119),Z3924⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4103,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1053,(R u56 Z2028 56),Z3323⟩,⟨Z378,Z1267,Z2236,Z3637⟩,⟨(R (R Z616 u92 92) u108 108),Z1534,(R u98 (R u82 Z2577 82) 98),Z3832⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1837 98),Z2799,Z3949⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4126,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1107 82),(R u57 Z2076 57),Z3460⟩,⟨(R u65 Z437 65),(R u28 Z1344 28),(R (R Z2324 u110 110) u111 111),Z3697⟩,⟨Z652,(R u32 (R u28 Z1623 28) 32),Z2636,Z3866⟩,⟨(R u82 (R Z916 u66 66) 82),Z1882,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4000⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4157,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3519⟩,⟨Z512,(R u32 (R u28 Z1413 28) 32),Z2345,Z3756⟩,⟨(R Z721 u110 110),Z1751,(R Z2696 u120 120),Z3901⟩,⟨Z962,(R u34 Z1917 34),(R Z3015 u121 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1021 u92 92),(R Z2006 u111 111),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u15 Z318 15),(R (R Z1232 u96 96) u120 120),(R (R Z2218 u108 108) u111 111),Z3596⟩,⟨(R Z559 u79 79),(R u32 Z1504 32),(R Z2459 u64 64),Z3806⟩,⟨(R u15 Z786 15),(R Z1795 u97 97),Z2753,Z3930⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4108,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1069,Z2041,Z3331⟩,⟨Z401,(R u28 (R u18 Z1290 18) 28),Z2247,Z3644⟩,⟨(R u15 Z620 15),Z1546,Z2594,Z3839⟩,⟨(R u82 (R u65 Z866 65) 82),Z1854,(R u56 Z2871 56),Z3954⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4132,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),Z2086,Z3465⟩,⟨(R u65 Z446 65),(R u95 Z1384 95),Z2330,Z3718⟩,⟨Z664,(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),Z3875⟩,⟨Z934,Z1892,(R u57 Z2966 57),Z4014⟩⟩,⟨⟨Z275,(R u95 Z1169 95),(R u98 Z2151 98),Z3536⟩,⟨(R u15 Z519 15),Z1453,(R u63 Z2385 63),Z3761⟩,⟨(R u15 Z726 15),Z1764,Z2707,Z3907⟩,⟨Z967,(R u98 Z1938 98),(R u28 Z3087 28),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4081,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1032,Z2011,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨Z330,Z1236,Z2224,Z3615⟩,⟨(R Z564 u79 79),(R u32 Z1512 32),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3816⟩,⟨Z795,(R u34 Z1801 34),Z2762,Z3935⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4114,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1077 18),Z2052,Z3339⟩,⟨Z406,(R u18 Z1306 18),Z2285,Z3663⟩,⟨(R u15 Z630 15),(R Z1550 u96 96),Z2610,Z3845⟩,⟨(R u82 Z902 82),Z1867,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3960⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4139,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1126,Z2103,Z3491⟩,⟨(R u65 Z452 65),(R u32 (R u28 Z1400 28) 32),Z2335,Z3726⟩,⟨(R Z670 u79 79),(R u98 Z1735 98),(R u56 Z2654 56),Z3883⟩,⟨(R Z938 u17 17),(R Z1900 u97 97),(R u57 Z2972 57),Z4020⟩⟩,⟨⟨(R Z295 u66 66),(R u56 Z1186 56),Z2170,Z3543⟩,⟨(R u15 Z529 15),(R (R Z1469 u31 31) u61 61),(R u63 Z2394 63),Z3765⟩,⟨(R (R u15 Z747 15) u31 31),Z1769,(R (R Z2722 u55 55) u61 61),Z3912⟩,⟨(R u28 (R u18 Z972 18) 28),Z1958,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4091,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1043,(R u56 Z2017 56),Z3317⟩,⟨Z342,(R u57 Z1248 57),Z2230,Z3620⟩,⟨(R Z612 u92 92),(R u32 Z1516 32),(R u57 Z2499 57),Z3827⟩,⟨Z818,(R u34 Z1813 34),(R Z2778 u50 50),Z3943⟩⟩,⟨⟨⟨Z173,Z4119,Z173,Z173⟩,(R u18 Z1089 18),(R Z2063 u120 120),Z3397⟩,⟨(R u1 Z423 1),(R u82 Z1332 82),(R Z2300 u61 61),Z3684⟩,⟨(R u15 Z634 15),(R (R u95 (R Z1600 u79 79) 95) u96 96),(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨(R u82 Z909 82),Z1875,(R u57 Z2921 57),Z3991⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4150,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1135,(R (R Z2116 u97 97) u121 121),Z3498⟩,⟨Z492,(R u32 (R u28 Z1406 28) 32),Z2341,Z3741⟩,⟨Z705,(R u98 Z1740 98),(R Z2671 u50 50),Z3895⟩,⟨Z951,(R u34 Z1906 34),Z3003,Z4025⟩⟩,⟨⟨(R u15 Z302 15),(R u56 (R u32 Z1191 32) 56),Z2185,Z3579⟩,⟨Z536,(R u95 Z1475 95),(R u63 (R u15 Z2401 15) 63),Z3787⟩,⟨Z777,Z1779,Z2736,Z3918⟩,⟨(R u28 (R u18 Z984 18) 28),Z1971,(R (R (R Z3123 u92 92) u108 108) u128 128),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u17 17),Z4056,(R (R (R u1 Z18 1) u2 2) u17 17),(R (R (R u1 Z18 1) u2 2) u17 17)⟩,(R u82 Z1008 82),Z1985,(R (R Z3198 u61 61) u64 64)⟩,⟨(R u15 Z315 15),Z1211,(R Z2196 u59 59),Z3593⟩,⟨Z548,(R u32 Z1501 32),Z2453,Z3800⟩,⟨(R u32 (R u15 Z783 15) 32),Z1791,(R (R Z2750 u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4104,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1057,(R u56 Z2031 56),Z3325⟩,⟨Z380,(R Z1285 u121 121),Z2240,Z3639⟩,⟨(R (R Z617 u92 92) u108 108),Z1535,(R u98 (R u82 Z2583 82) 98),Z3833⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),(R Z2800 u120 120),Z3950⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4127,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1108 82),Z2077,Z3462⟩,⟨(R u65 Z440 65),(R u28 Z1349 28),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3703⟩,⟨Z653,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3868⟩,⟨Z917,Z1886,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4004⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4160,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2128 34),Z3521⟩,⟨(R u15 Z513 15),(R u28 Z1418 28),Z2351,Z3758⟩,⟨(R Z722 u110 110),Z1752,(R Z2699 u120 120),Z3902⟩,⟨Z963,(R u34 Z1922 34),(R Z3016 u121 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4063,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,(R (R Z2008 u111 111) u119 119),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨Z319,(R (R Z1233 u96 96) u120 120),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3602⟩,⟨(R Z560 u79 79),Z1506,(R Z2460 u64 64),Z3809⟩,⟨(R u32 (R u15 Z787 15) 32),(R Z1796 u97 97),(R u56 Z2755 56),Z3931⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4109,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1070,Z2042,Z3333⟩,⟨Z402,(R u18 Z1297 18),Z2276,Z3649⟩,⟨(R u15 Z621 15),(R Z1547 u96 96),Z2597,Z3840⟩,⟨(R u18 Z890 18),Z1855,(R u56 Z2872 56),Z3955⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4134,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1119 82),Z2091,Z3467⟩,⟨(R u65 Z447 65),(R (R Z1391 u92 92) u123 123),Z2331,Z3719⟩,⟨(R Z665 u79 79),(R u34 (R u1 Z1669 1) 34),Z2647,Z3880⟩,⟨Z935,Z1893,(R u57 Z2968 57),Z4016⟩⟩,⟨⟨Z277,(R Z1178 u119 119),(R u98 Z2152 98),Z3538⟩,⟨(R u15 Z524 15),Z1455,(R u63 Z2388 63),Z3762⟩,⟨(R u15 Z729 15),Z1765,Z2710,Z3908⟩,⟨Z969,(R u98 Z1943 98),(R u28 Z3091 28),Z4039⟩⟩⟩,⟨⟨⟨⟨Z88,Z4083,Z88,Z88⟩,Z1037,Z2013,(R (R Z3228 u110 110) u125 125)⟩,⟨Z332,(R u57 Z1239 57),Z2226,Z3617⟩,⟨Z565,(R u32 Z1513 32),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3817⟩,⟨(R u32 Z796 32),(R u34 Z1802 34),(R u56 Z2767 56),Z3938⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4115,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1081 18),Z2055,Z3341⟩,⟨(R u1 Z417 1),(R u82 Z1319 82),Z2294,Z3665⟩,⟨(R u15 Z631 15),(R u127 (R u95 Z1592 95) 127),(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨(R u82 Z903 82),Z1868,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3982⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4140,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1129,(R (R Z2111 u97 97) u121 121),Z3493⟩,⟨Z455,(R u32 (R u28 Z1401 28) 32),Z2337,Z3733⟩,⟨Z671,(R u98 Z1736 98),Z2655,Z3884⟩,⟨(R Z940 u17 17),(R Z1901 u97 97),Z2977,Z4022⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1187 32),Z2172,Z3559⟩,⟨(R u15 Z530 15),(R (R Z1470 u31 31) u61 61),(R u63 Z2396 63),Z3773⟩,⟨(R (R u15 Z748 15) u31 31),Z1770,(R (R Z2724 u55 55) u61 61),Z3913⟩,⟨(R u18 Z974 18),Z1959,(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4093,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1044 u17 17),(R u56 Z2019 56),Z3318⟩,⟨Z345,(R u57 Z1251 57),Z2231,Z3632⟩,⟨(R Z613 u108 108),Z1525,(R (R Z2511 u17 17) u50 50),Z3829⟩,⟨Z821,(R u98 Z1826 98),Z2787,Z3944⟩⟩,⟨⟨⟨Z175,Z4122,Z175,Z175⟩,(R u18 Z1093 18),Z2064,Z3424⟩,⟨(R u1 Z424 1),(R u82 Z1334 82),(R Z2302 u61 61),Z3686⟩,⟨Z643,(R u32 (R u28 Z1617 28) 32),Z2623,Z3858⟩,⟨(R u82 Z910 82),Z1877,(R u57 Z2922 57),Z3994⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4152,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1141,Z2117,Z3500⟩,⟨Z497,(R u32 (R u28 Z1407 28) 32),Z2342,Z3742⟩,⟨Z718,(R u98 Z1742 98),Z2681,Z3896⟩,⟨Z952,(R u34 Z1910 34),Z3004,Z4027⟩⟩,⟨⟨(R u15 Z305 15),(R u56 Z1192 56),(R Z2191 u59 59),Z3582⟩,⟨Z541,(R u95 Z1476 95),(R u63 (R u15 Z2402 15) 63),Z3789⟩,⟨(R u15 Z778 15),Z1780,Z2745,Z3921⟩,⟨(R u28 (R u18 Z985 18) 28),(R Z1979 u55 55),Z3177,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4058,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),Z1988,(R (R Z3199 u61 61) u64 64)⟩,⟨Z316,Z1214,Z2211,Z3594⟩,⟨Z554,(R u32 Z1502 32),(R Z2456 u64 64),Z3801⟩,⟨(R u15 Z784 15),Z1792,(R Z2751 u125 125),Z3928⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4105,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1058,Z2033,Z3327⟩,⟨Z399,(R Z1286 u121 121),Z2241,Z3641⟩,⟨Z618,Z1536,(R u98 (R u82 Z2586 82) 98),Z3835⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1850 u108 108),(R Z2802 u120 120),Z3951⟩⟩,⟨⟨⟨Z194,Z4128,Z194,Z194⟩,(R u82 Z1109 82),(R u57 Z2080 57),Z3463⟩,⟨(R u65 Z441 65),Z1355,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3706⟩,⟨Z654,(R u34 (R u1 Z1663 1) 34),(R (R Z2642 u119 119) u123 123),Z3873⟩,⟨Z922,Z1887,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4006⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4161,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1157 95),(R u34 Z2131 34),Z3524⟩,⟨(R u15 Z517 15),Z1447,Z2354,Z3759⟩,⟨(R Z723 u110 110),Z1754,Z2700,Z3904⟩,⟨Z964,(R u98 Z1932 98),Z3071,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4064,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1025,(R (R Z2009 u111 111) u119 119),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u15 Z320 15),(R (R Z1234 u96 96) u120 120),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3613⟩,⟨(R Z561 u79 79),Z1509,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3810⟩,⟨(R u32 Z791 32),Z1799,(R u56 Z2756 56),Z3933⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4112,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1072,Z2044,Z3335⟩,⟨Z403,(R u28 (R u18 Z1299 18) 28),Z2281,Z3651⟩,⟨(R u15 Z622 15),(R Z1548 u96 96),Z2598,Z3841⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1860,(R u56 Z2875 56),Z3956⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4135,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1120 82),Z2094,Z3488⟩,⟨(R u65 Z449 65),(R u32 (R u28 Z1395 28) 32),Z2332,Z3722⟩,⟨(R Z667 u79 79),(R u34 Z1719 34),(R u56 Z2652 56),Z3881⟩,⟨Z936,Z1894,(R u57 Z2969 57),Z4017⟩⟩,⟨⟨Z287,Z1182,(R u98 Z2163 98),Z3540⟩,⟨(R u15 Z525 15),Z1464,(R u63 Z2390 63),Z3763⟩,⟨(R u15 Z735 15),Z1766,Z2719,Z3909⟩,⟨Z970,(R u98 Z1944 98),(R (R Z3092 u59 59) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4085,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1038,(R u56 Z2014 56),(R (R Z3229 u110 110) u128 128)⟩,⟨Z333,(R u57 Z1242 57),Z2228,Z3618⟩,⟨(R u28 Z575 28),(R u32 Z1514 32),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3823⟩,⟨Z814,(R u34 Z1810 34),(R u56 Z2768 56),Z3939⟩⟩,⟨⟨⟨Z139,Z4117,Z139,Z139⟩,(R u18 Z1083 18),(R Z2058 u120 120),Z3384⟩,⟨(R u1 Z420 1),(R u82 Z1322 82),(R Z2297 u61 61),Z3670⟩,⟨(R u15 Z632 15),(R u127 (R u95 Z1594 95) 127),(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨(R u82 Z906 82),Z1872,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3984⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4142,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1130,(R (R Z2114 u97 97) u121 121),Z3495⟩,⟨Z486,(R u28 Z1403 28),Z2338,Z3735⟩,⟨Z700,(R u98 Z1737 98),(R u56 Z2664 56),Z3885⟩,⟨(R Z941 u17 17),(R Z1903 u97 97),Z2978,Z4023⟩⟩,⟨⟨(R Z298 u66 66),(R u56 Z1189 56),Z2174,Z3560⟩,⟨(R u15 Z531 15),(R (R Z1471 u31 31) u61 61),(R u63 (R u15 Z2398 15) 63),Z3774⟩,⟨(R (R u15 Z749 15) u31 31),Z1777,(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨(R u28 (R u18 Z981 18) 28),Z1962,(R (R (R Z3121 u92 92) u108 108) u123 123),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4099,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1046 u17 17),(R u56 Z2021 56),Z3319⟩,⟨(R Z347 u79 79),(R u57 Z1254 57),Z2233,Z3633⟩,⟨(R (R Z614 u92 92) u108 108),Z1532,(R (R Z2538 u97 97) u121 121),Z3830⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1828 98),Z2788,Z3945⟩⟩,⟨⟨⟨Z184,Z4123,Z184,Z184⟩,(R u18 Z1094 18),(R u57 Z2067 57),Z3427⟩,⟨(R u1 Z426 1),Z1341,Z2320,Z3688⟩,⟨Z650,(R u32 (R u28 Z1618 28) 32),Z2624,Z3860⟩,⟨(R u82 Z912 82),Z1880,(R u57 Z2932 57),Z3996⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4153,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3505⟩,⟨Z498,(R u32 (R u28 Z1411 28) 32),Z2343,Z3745⟩,⟨(R Z719 u110 110),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2682,Z3899⟩,⟨Z953,(R u34 Z1911 34),Z3007,Z4028⟩⟩,⟨⟨(R u15 Z308 15),(R u56 (R u32 Z1197 32) 56),Z2192,Z3586⟩,⟨Z542,(R u95 Z1487 95),Z2435,Z3793⟩,⟨(R u32 (R u15 Z780 15) 32),Z1781,(R (R Z2747 u119 119) u125 125),Z3922⟩,⟨(R u82 Z997 82),(R Z1982 u55 55),Z3194,Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
