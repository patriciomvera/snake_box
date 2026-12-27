import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2513404 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3691405331) (lf 1876069) (lf 102264782405656)) (node (lf 1187857) (lf 846779546229620890) (lf 70926621024313) (lf 827438)) (node (lf 32437539397643) (lf 15638143177) (lf 3490079) (lf 868454)) (node (lf 56628540153895) (lf 1761367) (lf 3514795) (lf 56628540153895))) (node (node (lf 10134560903) (lf 7852236853) (lf 66527500754985) (lf 117658213859356)) (node (lf 14161207443) (lf 16980091067) (lf 68727329366109) (lf 138550679928886)) (node (lf 51131384569883) (lf 7315628109) (lf 3244337) (lf 51131384569883)) (node (lf 15637749927) (lf 53332287348809) (lf 3309933) (lf 15637749927))) (node (node (lf 1006739467) (lf 100617327796375) (lf 13429788191944442740780) (lf 15369224222)) (node (lf 47830836387863) (lf 811075) (lf 8658067577) (lf 868419)) (node (lf 10671579287) (lf 12322848423588720590862) (lf 3522875) (lf 10671579287)) (node (lf 1417261) (lf 14832787611) (lf 3219847) (lf 1417261))) (node (node (lf 95118293049483) (lf 16711622839) (lf 8121131093) (lf 786467)) (node (lf 118209782145171) (lf 118210990497927) (lf 3383707) (lf 136353804124246)) (node (lf 1400995) (lf 14430150867) (lf 3457359) (lf 1400995)) (node (lf 1360112928808026126) (lf 16980353229) (lf 100065222246416) (lf 1360112928808026126)))) (node (node (node (lf 1204363) (lf 102816619585683) (lf 958565) (lf 10201333784)) (node (lf 7674638247921714299016) (lf 102816283967642) (lf 13872528070709319761976) (lf 16643981358)) (node (lf 10671595675) (lf 58829174300683) (lf 3227941) (lf 16912449642)) (node (lf 56628540137479) (lf 12617996333166656897046) (lf 3408231) (lf 56628540137479))) (node (node (lf 13355835527) (lf 16443154611) (lf 16712016041) (lf 10469851164)) (node (lf 1220629) (lf 16980091061) (lf 14020102025498824769596) (lf 12483035194)) (node (lf 10478164998020038606860) (lf 15906480331) (lf 3408183) (lf 10478164998020038606860)) (node (lf 1400875) (lf 66526963769429) (lf 3359091) (lf 1400875))) (node (node (lf 2885902347) (lf 101167352037526) (lf 1941737) (lf 138549069316126)) (node (lf 47830836371475) (lf 1876169) (lf 3187075) (lf 786510)) (node (lf 1302685) (lf 53331750412361) (lf 3178821) (lf 1302685)) (node (lf 7315267629) (lf 14765605018) (lf 3359103) (lf 7315267629))) (node (node (lf 17043571204103) (lf 16711622837) (lf 112434676557187076642734132) (lf 1335398)) (node (lf 118209782145159) (lf 7047028807) (lf 3326229) (lf 835680)) (node (lf 1384611) (lf 5973385299) (lf 3293523) (lf 1384611)) (node (lf 1450157) (lf 6510338127) (lf 9664462864) (lf 1450157)))) (node (node (node (lf 1105927) (lf 837768498751226002) (lf 57731273482311) (lf 10201415704)) (node (lf 3422740499) (lf 33539064438813) (lf 136904835801273) (lf 12214452278)) (node (lf 10671579283) (lf 13691871370) (lf 3309863) (lf 10671579283)) (node (lf 1384489) (lf 118211661586583) (lf 3211625) (lf 1384489))) (node (node (lf 7305658333200028598407) (lf 1499191) (lf 1630362445917470762) (lf 10940039198)) (node (lf 10182981059645284720658) (lf 9298010295745849426076) (lf 139104664395965) (lf 12483117114)) (node (lf 14832607389) (lf 44535523139599) (lf 3522871) (lf 14832607389)) (node (lf 58827831894059) (lf 53332287234073) (lf 3506547) (lf 58827831894059))) (node (node (lf 11476787339) (lf 66524279136297) (lf 15906709713) (lf 12215148598)) (node (lf 84023517546404981246148614) (lf 125358554317000) (lf 3293443) (lf 868430)) (node (lf 1286289) (lf 14027432081) (lf 3293509) (lf 1286289)) (node (lf 15906218155) (lf 68725987057749) (lf 3473791) (lf 15906218155))) (node (node (lf 43432789811215) (lf 1531963) (lf 1135043461982748852) (lf 16644333688)) (node (lf 10330573028832560988168) (lf 7047159881) (lf 3244315) (lf 835685)) (node (lf 1876137) (lf 6241820693) (lf 3424599) (lf 1876137)) (node (lf 11879653521) (lf 6375989279) (lf 136349106503696) (lf 11879653521)))) (node (node (node (lf 4764852231) (lf 3557187605) (lf 1612345848116068390) (lf 10469359644)) (node (lf 5570453523) (lf 11658900734476825231388) (lf 1121530463204868280) (lf 15369420854)) (node (lf 12550627475) (lf 7315497035) (lf 3457327) (lf 12550627475)) (node (lf 7046897705) (lf 118761685827734) (lf 3441003) (lf 7046897705))) (node (node (lf 92918464454791) (lf 1396146674501828630) (lf 68726792478797) (lf 10603839518)) (node (lf 17044108140563) (lf 12617973936) (lf 139104597278908) (lf 14362001475)) (node (lf 1288081172555055126) (lf 52232104534031) (lf 3391803) (lf 1288081172555055126)) (node (lf 102815948431499) (lf 136903762043081) (lf 3375481) (lf 102815948431499))) (node (node (lf 13624500363) (lf 12416639157) (lf 203417436438578) (lf 639011)) (node (lf 118207768879239) (lf 47834057990151) (lf 3449251) (lf 14362124374)) (node (lf 352291) (lf 5839167571) (lf 3244363) (lf 352291)) (node (lf 25841409253391) (lf 68725987057693) (lf 85771570872336) (lf 25841409253391))) (node (node (lf 25840603750407) (lf 1414163272302936090) (lf 70926621122665) (lf 548910)) (node (lf 17044376608787) (lf 13490512009) (lf 3359007) (lf 16643981413)) (node (lf 1026919682631073954) (lf 16443416787) (lf 3318163) (lf 1026919682631073954)) (node (lf 3691421747) (lf 12987084341976450662480) (lf 10200834072) (lf 3691421747))))) (node (node (node (node (lf 1138823) (lf 3959840787) (lf 827491) (lf 10201096216)) (node (lf 26939175854093) (lf 103366643826858) (lf 13872528070710125199448) (lf 1876014)) (node (lf 32437673615379) (lf 8560262142083443769480) (lf 3522847) (lf 16643981414)) (node (lf 30239724199943) (lf 48934106587159) (lf 3539297) (lf 30239724199943))) (node (node (lf 11208302727) (lf 12416622771) (lf 13282128667113555558440) (lf 10469769244)) (node (lf 12013756563) (lf 103916399665309) (lf 68727329366077) (lf 12482797626)) (node (lf 51131384569877) (lf 7315496973) (lf 3277107) (lf 51131384569877)) (node (lf 15637815465) (lf 66526963769431) (lf 3342701) (lf 15637815465))) (node (node (lf 1812062219) (lf 828762948696850582) (lf 16980484301) (lf 10604036126)) (node (lf 30238247673863) (lf 11953940565911115726914) (lf 8658067553) (lf 16643981379)) (node (lf 10671579279) (lf 12322848423038629232654) (lf 3277117) (lf 10671579279)) (node (lf 3288703019) (lf 14765670602) (lf 3375485) (lf 3288703019))) (node (node (lf 918820095555379338) (lf 101717107875993) (lf 8121131061) (lf 1335392)) (node (lf 100615985488007) (lf 13423403142) (lf 3227913) (lf 138552827412566)) (node (lf 1466531) (lf 14430134419) (lf 3490127) (lf 1466531)) (node (lf 1450033) (lf 16980353181) (lf 102264245534736) (lf 1450033)))) (node (node (node (lf 1335435) (lf 6863008549520194945170) (lf 1908965) (lf 10201374744)) (node (lf 1543675923) (lf 1548349) (lf 136905641238745) (lf 16912449582)) (node (lf 10537361547) (lf 12175202411205714526218) (lf 3260709) (lf 138555109113976)) (node (lf 88858040197222780681601030) (lf 12617996333166656798742) (lf 3424615) (lf 88858040197222780681601030))) (node (node (lf 11208417415) (lf 12685090997) (lf 15638012073) (lf 136349911810076)) (node (lf 15944596496403) (lf 12684992669) (lf 14020102025498287898684) (lf 12483076154)) (node (lf 10478164998020038557708) (lf 14832771277) (lf 3424567) (lf 10478164998020038557708)) (node (lf 32438747504683) (lf 53332287332377) (lf 3391859) (lf 32438747504683))) (node (node (lf 5033385995) (lf 100617260679318) (lf 1941713) (lf 376867)) (node (lf 30238650327047) (lf 1745101) (lf 3195139) (lf 827470)) (node (lf 1302681) (lf 53331750412305) (lf 3195205) (lf 1302681)) (node (lf 7315365933) (lf 120960373571738) (lf 3383707) (lf 7315365933))) (node (node (lf 25839664226311) (lf 12416524441) (lf 139104933028053) (lf 868387)) (node (lf 6715326495144419672198) (lf 5973352521) (lf 3211543) (lf 868448)) (node (lf 1417379) (lf 6241820755) (lf 3342675) (lf 1417379)) (node (lf 11879686289) (lf 6510338079) (lf 15369109520) (lf 11879686289)))) (node (node (node (lf 4764803079) (lf 1482805) (lf 56631493189671) (lf 136349643374616)) (node (lf 5570224147) (lf 68723570860077) (lf 136905574121688) (lf 117659958689846)) (node (lf 102815008776331) (lf 1679437) (lf 3309867) (lf 102815008776331)) (node (lf 3825541159) (lf 118761685926086) (lf 3309929) (lf 3825541159))) (node (node (lf 13745036271623) (lf 31339772698647) (lf 1630362445917274154) (lf 10603577374)) (node (lf 10182981059645553156114) (lf 1548473) (lf 139104127525053) (lf 136351925076026)) (node (lf 8117414155484147122316) (lf 44535523106831) (lf 3178809) (lf 8117414155484147122316)) (node (lf 58827026554891) (lf 66526963769369) (lf 3539315) (lf 58827026554891))) (node (node (lf 13624270987) (lf 66524279136281) (lf 129757943038128) (lf 12482723875)) (node (lf 118207768879251) (lf 1630279) (lf 3326211) (lf 16643981390)) (node (lf 1253521) (lf 14027399313) (lf 3342661) (lf 1253521)) (node (lf 15906349229) (lf 53332555767837) (lf 3506559) (lf 15906349229))) (node (node (lf 43433863553039) (lf 33539064422427) (lf 1117027413064843444) (lf 16912769148)) (node (lf 14563877015) (lf 14027399367) (lf 3440925) (lf 1876070)) (node (lf 1482925) (lf 7852433429) (lf 3473751) (lf 1482925)) (node (lf 1450129) (lf 12986944728738600517712) (lf 138548129792016) (lf 1450129)))) (node (node (node (lf 2617434119) (lf 7852171315) (lf 1612345298024710182) (lf 100066027552796)) (node (lf 12013707411) (lf 12685107381) (lf 136904768684216) (lf 12214648886)) (node (lf 12550627467) (lf 6241787981) (lf 3506479) (lf 12550627467)) (node (lf 11879653543) (lf 118211594469526) (lf 3457387) (lf 11879653543))) (node (node (lf 110510650499207) (lf 1396146674501730326) (lf 68726792478765) (lf 117658348077086)) (node (lf 30238247673875) (lf 581699) (lf 139104060407996) (lf 786499)) (node (lf 1288081172555055118) (lf 52232104501263) (lf 3440955) (lf 1288081172555055118)) (node (lf 102266125508770) (lf 119311441666201) (lf 3424633) (lf 102266125508770))) (node (node (lf 1155085) (lf 136901614297269) (lf 203416228479026) (lf 1335374)) (node (lf 118209782161559) (lf 56630151012359) (lf 3482023) (lf 15369683030)) (node (lf 417827) (lf 5704933395) (lf 3342667) (lf 417827)) (node (lf 1360113478899417126) (lf 68725718556701) (lf 86871082516496) (lf 1360113478899417126))) (node (node (lf 43432789794823) (lf 1414162721943142426) (lf 70926621122649) (lf 639022)) (node (lf 17044376608779) (lf 14564335817) (lf 3408159) (lf 16644874360)) (node (lf 1368103) (lf 14832836821) (lf 3375457) (lf 1368103)) (node (lf 3959857203) (lf 12987084341976316444752) (lf 10939990040) (lf 3959857203))))) (node (node (node (node (lf 1204359) (lf 92484965266054652776169490) (lf 860261) (lf 10201186328)) (node (lf 44531361898505) (lf 103366643826842) (lf 13872528070710125199416) (lf 835630)) (node (lf 32437673615371) (lf 1663051) (lf 3178789) (lf 16912449638)) (node (lf 56628540203047) (lf 47834326425623) (lf 3309923) (lf 56628540203047))) (node (node (lf 13355786375) (lf 12685058227) (lf 13282196222757233557544) (lf 15369207836)) (node (lf 14161240211) (lf 139100906021045) (lf 14020102025498824900700) (lf 12482887738)) (node (lf 10478020865789331144716) (lf 14027432139) (lf 3309875) (lf 10478020865789331144716)) (node (lf 15637881001) (lf 53332287348761) (lf 3285391) (lf 15637881001))) (node (node (lf 2885804043) (lf 101167352135846) (lf 16980484269) (lf 10604068894)) (node (lf 47832447000599) (lf 1679561) (lf 8658034785) (lf 16912449603)) (node (lf 10671546511) (lf 1712209) (lf 3350935) (lf 10671546511)) (node (lf 7315234859) (lf 120960373571738) (lf 3391869) (lf 7315234859))) (node (node (lf 1171471) (lf 136901614297241) (lf 8389566549) (lf 1335397)) (node (lf 118208171532423) (lf 1646665) (lf 3178773) (lf 827488)) (node (lf 434217) (lf 117661972979858) (lf 3244369) (lf 434217)) (node (lf 26941189365777) (lf 1135028616360984732) (lf 9664315408) (lf 26941189365777)))) (node (node (node (lf 1335443) (lf 837769598330101922) (lf 1941733) (lf 15369175064)) (node (lf 1812111379) (lf 33539064504349) (lf 136905641238713) (lf 102266795671606)) (node (lf 12550643867) (lf 12175328511995280900106) (lf 3309861) (lf 12550643867)) (node (lf 100616656707719) (lf 12617996332616565440534) (lf 3457383) (lf 100616656707719))) (node (node (lf 13355901063) (lf 16443187381) (lf 1117020815994978472) (lf 138548935098396)) (node (lf 29139004497941) (lf 16980091053) (lf 139104664527069) (lf 15369453626)) (node (lf 12684861595) (lf 15906611405) (lf 3473719) (lf 12684861595)) (node (lf 58827026571307) (lf 66526426865689) (lf 3424627) (lf 58827026571307))) (node (node (lf 9597722763) (lf 1515577) (lf 1941681) (lf 1335342)) (node (lf 47830836371463) (lf 1876173) (lf 3227907) (lf 1876046)) (node (lf 1302673) (lf 53331750395921) (lf 3227973) (lf 1302673)) (node (lf 11879686315) (lf 14094516378) (lf 3408255) (lf 11879686315))) (node (node (lf 43431850270727) (lf 16711622825) (lf 139104933028021) (lf 1335402)) (node (lf 1253401) (lf 7047094345) (lf 3424537) (lf 16643981408)) (node (lf 1417385) (lf 7852433491) (lf 3359063) (lf 1417385)) (node (lf 11879653521) (lf 6376054863) (lf 9664512016) (lf 11879653521)))) (node (node (node (lf 1543626759) (lf 3825639475) (lf 1612345848116297798) (lf 138548666662936)) (node (lf 3422773267) (lf 68723570860061) (lf 136905574121656) (lf 12214599734)) (node (lf 10671579275) (lf 5436448843) (lf 3408175) (lf 10671579275)) (node (lf 7046766631) (lf 972895731106496662) (lf 3342697) (lf 7046766631))) (node (node (lf 40133852274697) (lf 30239992635415) (lf 1630361895557480490) (lf 100066161770526)) (node (lf 954862087519248530) (lf 1548465) (lf 139104597410012) (lf 138550948364346)) (node (lf 1302559) (lf 52232104534087) (lf 3326265) (lf 1302559)) (node (lf 90068884478223274941366282) (lf 136903762043093) (lf 3277173) (lf 90068884478223274941366282))) (node (node (lf 11476885643) (lf 66524279119897) (lf 203417436569682) (lf 12483584058)) (node (lf 118208171548823) (lf 56630151028807) (lf 3350935) (lf 16912449614)) (node (lf 86871888822416) (lf 114912656949392) (lf 3162439) (lf 86871888822416)) (node (lf 15906218125) (lf 68725987057741) (lf 3539327) (lf 15906218125))) (node (node (lf 25840603750411) (lf 1414163272303001642) (lf 1135041811574325428) (lf 12214255662)) (node (lf 7969822186296669536392) (lf 14564270279) (lf 3490077) (lf 868453)) (node (lf 1876141) (lf 14564368595) (lf 3490135) (lf 1876141)) (node (lf 1466419) (lf 12987084341976450695256) (lf 85772107743256) (lf 1466419)))) (node (node (node (lf 4764917767) (lf 4094107701) (lf 1908841) (lf 102265050841116)) (node (lf 10403111059) (lf 12685107373) (lf 2072701) (lf 12214681654)) (node (lf 1286173) (lf 7315529805) (lf 3522863) (lf 1286173)) (node (lf 12416524455) (lf 1777753) (lf 3178861) (lf 12416524455))) (node (node (lf 900812294115631238) (lf 1396146124410372118) (lf 59930564993069) (lf 10603986974)) (node (lf 17044108140551) (lf 614467) (lf 1056863) (lf 1876035)) (node (lf 1288081172555022350) (lf 12322848423588720623686) (lf 3473723) (lf 1288081172555022350)) (node (lf 94569476931722) (lf 136903762043033) (lf 3449251) (lf 94569476931722))) (node (node (lf 15944059559947) (lf 12416639145) (lf 2007157) (lf 14362001443)) (node (lf 100615985488019) (lf 98530627489893313900199942) (lf 3514795) (lf 14362132566)) (node (lf 811043) (lf 5839151123) (lf 3359055) (lf 811043)) (node (lf 1360113478899417102) (lf 68725718491165) (lf 10939924496) (lf 1360113478899417102))) (node (node (lf 43433863667727) (lf 103916399648923) (lf 66528306077785) (lf 14362001454)) (node (lf 32437673631771) (lf 15638077641) (lf 3440927) (lf 16912449637)) (node (lf 30239724216359) (lf 16443449557) (lf 3408225) (lf 30239724216359)) (node (lf 3557187603) (lf 7181492323) (lf 10200924184) (lf 3557187603))))) (node (node (node (node (lf 1335431) (lf 102816619602099) (lf 893029) (lf 117657945423896)) (node (lf 44533509398537) (lf 103366643761306) (lf 13872528070710125068344) (lf 868398)) (node (lf 10404224881745549475850) (lf 58829174317131) (lf 3195173) (lf 16643981418)) (node (lf 56628003266567) (lf 12617996333166656897094) (lf 3342691) (lf 56628003266567))) (node (node (lf 11208351879) (lf 12148170901) (lf 16712016073) (lf 10469818396)) (node (lf 14161436819) (lf 139100906021037) (lf 14020102025498824900668) (lf 117660227125306)) (node (lf 10478164998020038606868) (lf 14832738507) (lf 3359031) (lf 10478164998020038606868)) (node (lf 8560118009301034123400) (lf 66526426882073) (lf 3482023) (lf 8560118009301034123400))) (node (node (lf 5033287691) (lf 101167352135830) (lf 1135037413527748780) (lf 136350046027806)) (node (lf 30238650327059) (lf 1745097) (lf 3162371) (lf 14362001486)) (node (lf 87421510402190) (lf 53331750412365) (lf 3547567) (lf 87421510402190)) (node (lf 4094042157) (lf 14765670554) (lf 3416479) (lf 4094042157))) (node (node (lf 25839664226315) (lf 12416622745) (lf 8389566517) (lf 835619)) (node (lf 118209782210711) (lf 5973286983) (lf 3227925) (lf 1876064)) (node (lf 10773348927599370633250) (lf 1744981) (lf 3162451) (lf 10773348927599370633250)) (node (lf 1369121227708629008) (lf 6510338135) (lf 117657408552976) (lf 1369121227708629008)))) (node (node (node (lf 89070240874630) (lf 819754100241744018) (lf 2007269) (lf 10201382936)) (node (lf 1812127763) (lf 68723570860085) (lf 136905641107641) (lf 12214362166)) (node (lf 102815008776339) (lf 13758980235) (lf 3326245) (lf 102815008776339)) (node (lf 92370185240710) (lf 119311441748119) (lf 3178857) (lf 92370185240710))) (node (node (lf 13356032135) (lf 16443220149) (lf 1630362445917470794) (lf 10603487262)) (node (lf 46731190542357) (lf 16980091037) (lf 139104664527037) (lf 12483084346)) (node (lf 14832345243) (lf 44535523139655) (lf 3506487) (lf 14832345243)) (node (lf 32438747488267) (lf 66526963769417) (lf 3473779) (lf 32438747488267))) (node (node (lf 13624254603) (lf 66524279136309) (lf 1908913) (lf 12214255651)) (node (lf 47832447049751) (lf 1876181) (lf 3260675) (lf 835662)) (node (lf 1286297) (lf 12396576851988690042896) (lf 3260741) (lf 1286297)) (node (lf 12684992683) (lf 1810525) (lf 3441023) (lf 12684992683))) (node (node (lf 25840603766799) (lf 16711622809) (lf 139104664330421) (lf 16643981347)) (node (lf 10330573028832560988180) (lf 5436416009) (lf 3490073) (lf 16912449632)) (node (lf 1482921) (lf 5704933397) (lf 3408215) (lf 1482921)) (node (lf 1450153) (lf 6376054815) (lf 9664544784) (lf 1450153)))) (node (node (node (lf 2617368583) (lf 4094074931) (lf 1612345848116297766) (lf 86871887822876)) (node (lf 5570256915) (lf 68723570745373) (lf 136905573990584) (lf 12214640694)) (node (lf 12550660251) (lf 6241755211) (lf 3440943) (lf 12550660251)) (node (lf 7046832169) (lf 118761685926038) (lf 3391851) (lf 7046832169))) (node (node (lf 9740205152083120300038) (lf 1396146674501828646) (lf 1941613) (lf 102265185058846)) (node (lf 1237015) (lf 1515697) (lf 139104597409980) (lf 639043)) (node (lf 17044242358287) (lf 43435743043599) (lf 3359035) (lf 17044242358287)) (node (lf 90068884532266470469812234) (lf 119311441764505) (lf 3252619) (lf 90068884532266470469812234))) (node (node (lf 13624369291) (lf 11511308765289616048152) (lf 203417436569650) (lf 1335363)) (node (lf 100615582834823) (lf 56630687948871) (lf 3416479) (lf 14362083414)) (node (lf 319523) (lf 1728595) (lf 3211591) (lf 319523)) (node (lf 8707709976289488486540) (lf 53332555702301) (lf 83572547584016) (lf 8707709976289488486540))) (node (node (lf 43432789794827) (lf 1414163272303001626) (lf 2039929) (lf 12482723886)) (node (lf 1269787) (lf 15638012103) (lf 3522845) (lf 1876074)) (node (lf 1876149) (lf 14832804051) (lf 3539287) (lf 1876149)) (node (lf 32439284441139) (lf 12987084341976450695248) (lf 86871619387416) (lf 32439284441139)))) (node (node (node (lf 9597689991) (lf 7852204085) (lf 66527500755017) (lf 10469621788)) (node (lf 12013723795) (lf 12685107357) (lf 70926889492541) (lf 136351656640566)) (node (lf 51129237069845) (lf 5436448781) (lf 3178801) (lf 51129237069845)) (node (lf 11342766217) (lf 53332287348821) (lf 3244397) (lf 11342766217))) (node (node (lf 1138699) (lf 101717107957911) (lf 13429720636300764741676) (lf 10604027934)) (node (lf 30238650343447) (lf 680003) (lf 25636634718) (lf 835651)) (node (lf 10551960965571011592206) (lf 12322848423588720623630) (lf 3506491) (lf 10551960965571011592206)) (node (lf 102266058326154) (lf 1117012018828214424) (lf 3187075) (lf 102266058326154))) (node (node (lf 24740957921293) (lf 12416639129) (lf 8389599349) (lf 14362632278)) (node (lf 118208171532435) (lf 98531217785703672605851654) (lf 3547567) (lf 14362165334)) (node (lf 1368227) (lf 12470386349580669698066) (lf 3408207) (lf 1368227)) (node (lf 1360113478899384334) (lf 16980353237) (lf 9664053264) (lf 1360113478899384334))) (node (node (lf 87420906365063) (lf 102816351084699) (lf 70926621024345) (lf 786478)) (node (lf 32437539397651) (lf 14027399305) (lf 3473695) (lf 16913309820)) (node (lf 56628003282983) (lf 16443482325) (lf 3490145) (lf 56628003282983)) (node (lf 3959873587) (lf 106993846205060452603936802) (lf 100065759117336) (lf 3959873587))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x772386c2fb05a1 0x172c27c470f80de 0x1c462de851689f3 0xecc30747138b16) (w 0x16ea38ac7030dd2 0xbec1df45bb8b7a 0xeee1dd82d08e2f 0x12fa38cc4f90af5)) (q (w 0x16e2270c4e10b92 0x172c2e4471b8b96 0x1c7625f857b0b93 0x172c29b471f87f2) (w 0x1c8626d858c8a6f 0x17242dc47238836 0x1c6e38d85268b93 0x140a392c3250e19))) (q (q (w 0x6140ed472789be 0x1cae2e984be8e53 0x140c25f84df0ba9 0x14642d384fe8a07) (w 0x1cbe05b82468e5b 0x51a398c1b103b9 0xbec1cc473381ce 0x1cb409d473585e6)) (q (w 0x73c0e884b68e6f 0x139e2db84e68e73 0x5e239dc3bd0935 0xabc324473d84ce) (w 0x1d062c0857e8e7f 0x158a2b0c5a70ac1 0x136429545638b02 0x1d162e385388e87)))) (q (q (q (w 0x198c007474789f6 0x195632a800e8cc7 0x143c16184d50aa5 0x173e2e784be8e93) (w 0xeea135c26b0e79 0x136c28c43b7876e 0xfa41f686d68777 0x149e2e585268e7b)) (q (w 0x140411d84dd0a5d 0x103420784b48e97 0x15c62de85708e9b 0x1d461c5874f89fa) (w 0x13f22b6c5cb0ad9 0x194400747538e86 0x14642d385d08ca3 0x1d560ef8519897e))) (q (q (w 0xb4228ec4df0a39 0x15b42bd475787c2 0x171c2e247598716 0x1d7626e85008eb7) (w 0xfda3afc3bd092d 0x5e226ec4dd0afe 0xb0a2bfc6db0cbe 0x58c141465f8a92)) (q (w 0x103c25b476182c2 0x1d841358763881a 0x1bfc339817884d7 0x59c26a850e8ce7) (w 0x135c2d5845889ab 0xae40e682828a1f 0xa8414246ff853a 0x1d9615082868ec3))))) (q (q (q (q (w 0x1d9e0af81630495 0x9da3b4c7450a51 0x172c2ae476b83fe 0x130c26086ec8abb) (w 0x18f426286468edb 0x1a54262869e8edf 0x1dce39085728ee3 0x4f2295c7110a55)) (q (w 0x193400747118ea2 0x1d463b3800e8c9b 0x191232dc65b001d 0xff4375476787fa) (w 0x2d611380b48eeb 0x1dde37484c50e05 0x1de60ef872d0279 0x8420c7c15f031d))) (q (q (w 0x3f4313477b8452 0x174a3bec6af0c86 0x140628085d38b02 0xa0a281c5030279) (w 0x12523bfc29b040e 0x1a223c0c40b081e 0x9e23c1c67d0746 0xf323c2c2950362)) (q (w 0x16b23c3c30506ae 0x1e2e29d87898b7a 0xc422d4c5cb0b51 0x172e1e383cd064e) (w 0x16ca3c6c45f0951 0xd84168478f89be 0x16ac2e385288f23 0x1e562dc84888f27)))) (q (q (q (w 0xa123cbc40d088d 0x8da3ccc2230456 0x6f23cdc1e10a56 0x73e1428289039e) (w 0x14143cec5bf098d 0x6cc3cfc1670002 0x117c32347a1835a 0x1e962e385aa8f47)) (q (w 0x7823d3c14b0c0d 0x94c30447a98362 0x171c2c447ab8296 0x1eac37647ad8b56) (w 0x1ebe0a586048f57 0x23d1c7a30c91 0x1622263c4c9098e 0x7fc13a44c98e8a))) (q (q (w 0x1ec628a84d70a72 0x1ece08b82b5050d 0x122611d871b0911 0x14e438dc5c70a29) (w 0x1ed609883e48a73 0xae23dbc1ff0471 0x5bc0f787b98562 0x6c434447bb82da)) (q (w 0xfa434847bd8d66 0xfa436947bf8d2a 0xfa437747c18dda 0x61411d47c38daa) (w 0x1f1e0ff827a8f8b 0x15023e4c18503c1 0x52431044df89be 0x51a3e5c2950a83)))))) (q (q (q (q (q (w 0x61420d47cd816e 0x1f4629b85c28f9f 0x1b1a26dc4db0a59 0x18e23e9c6c907ce) (w 0x18f23eac3e907d6 0x1f563ea86c907e2 0x12e23ebc45d0969 0x1d5a3ecc45d0516)) (q (w 0x1f6e1e1875787be 0x11ca39ec73d0fa5 0x8a425c47d386fa 0x16ae38d85aa8fbb) (w 0x1f5e22a84370fad 0xf3c3efc45d0971 0x1f8e08c83c68fc3 0x14f42cdc5a70b35))) (q (q (w 0x12ec11784b48b4f 0x1f9e11484728fcb 0x1f1a26dc4db0b19 0x6140d8841b0992) (w 0xaa425c44c987fa 0x1fa62e385968b1b 0xfa432d47eb8a52 0x94c3d347ed8cc6)) (q (w 0x9e42d384308f4f 0x1fbe15084b88b4f 0xae23f8c37906c9 0xa8425b47f384ba) (w 0x1fde21b84ba8feb 0x10bc2d685bd0b31 0x137c13a45ad88aa 0x1c6e38d85968ff3)))) (q (q (q (w 0x1aa23fdc1170ec9 0xa223fec6a507d2 0xdfc25d47ff822e 0x1ba41f486ce9003) (w 0x94c1f487ae9007 0x159a3d7c7c10f56 0x31430445678b7e 0x201e22f86d4900b)) (q (w 0x73e1448161039d 0xe5c404c2f505c5 0xcd420d480b8736 0x13642cb858b086a) (w 0x78428a851709ae 0x162a19ac3fd0362 0xbc1cd44d78b7a 0xdec16844d98056))) (q (q (w 0x162e1958735072e 0xff4298878f08b5 0x4440a34597847a 0xc9e19383c68f1f) (w 0x124c24d822d08e9 0x1f5e3eb842e901b 0x203e20e845d0925 0x92c123819d031d)) (q (w 0x17ee2fd800e9023 0xb0c000879d0a91 0x2ac01a80330a93 0xce07780f1015e) (w 0x1252057c169001d 0xa741434169883a 0x1d263a481668f3b 0x9da409c37d0969))))) (q (q (q (q (w 0xfa4375481589be 0xfa433f48178da2 0x69424b48198cf6 0x1bc2f041a58926) (w 0xc9e19383cc9037 0x20761f780c10271 0x121a40fc7470275 0x117c2e4c4bf0b92)) (q (w 0x208e38e83f49043 0xf1c1e180570621 0x8e43a9813c904b 0x111e19684468ea7) (w 0xa0a413c1170509 0xfe2414c229045e 0x1c41a5813b0e32 0x20ae07e81388e33))) (q (q (w 0x140625f85010275 0x1d3e1c4874f0279 0x15d2416c34907f1 0x174e1c584bf0ba6) (w 0x208a417c5cd097d 0x98c124483187b2 0x171c2e64263831a 0xb0a2e2c4bf0b8a)) (q (w 0x10a424a45538aa6 0x15d62c085748b8f 0x17522e6c0cf0ba5 0x12fc13d85d389be) (w 0x14c62a385309067 0x20d625f82390baa 0xb61c9802d072d 0xe4a41bc1ef0571)))) (q (q (q (w 0x63a41cc02d05c6 0x20ee12282470056 0x4e2132c2650bf9 0x99433a483d819e) (w 0x15362a682c284cb 0x10922a8c5510585 0x20fe20a841b032a 0xecc1cb80d30bf9)) (q (w 0x7cc2ef4841873a 0x211608d83cc9087 0x8e22e9c5d3097d 0x174c13b4847819e) (w 0x212614582b88ba7 0x4ea425c29f0509 0x98424b407180e2 0x26e04d80b4909b))) (q (q (w 0x11ca05ac1630421 0x103c23a4211881e 0x83e0b1820e88e7 0x6f20ddc1610375) (w 0x103c23841bd82c2 0x8360b1820c88e3 0x6fa105c1630415 0x102c21641bf82c2)) (q (w 0x11d60b1877a885b 0x1f9a3bdc40f0fa5 0x5640da47d3881e 0x108e2028422836b) (w 0xc2a186c2bd0619 0x5640db430b857a 0x10962028424836f 0x812204c40908d1))))))) (q (q (q (q (q (q (w 0x55c0c5415b82b6 0x81620384408317 0xd7a21fc407087d 0xaec16f435f857e) (w 0xb7615d82dc85bf 0x98a0aec15d07fd 0x1e9c37040d781ae 0xffe3d787d484c7)) (q (w 0x1c62220c1590f41 0x1344000446987e2 0x134e269800089a3 0x2265c4cb0001) (w 0x133c00044cd899a 0x133e28281668003 0x59a282c50702cd 0x142c0b345078a12))) (q (q (w 0x59e28681668a13 0xb0a285c54b0585 0x175425f42c38a9e 0x12fe2e884be8a1b) (w 0x13ba276c5bd09d9 0x160427a44ef8b02 0x13de2a384f689eb 0x132a2a3c5bf0aa9)) (q (w 0x170428244cb8b82 0x142e2e0850a8a0b 0x1332271c5b709c5 0x16dc28344cd8b6e) (w 0x152e2db854c8a0f 0x1422000c5a50001 0x169416145098b4a 0x15362bc85688587)))) (q (q (q (w 0x1542268c57909a1 0x1514274454f8af2 0x14d62a2853489d3 0x3a269c54509a5) (w 0x584007415f82be 0x58e0b1800e82c3 0x3a0b5c16b001d 0x199400745458cae)) (q (w 0x1556318800e8aa3 0x3a2b4c669001d 0x19b400745798ce2 0x3e2ee800e8b03) (w 0x5e2003c00702f1 0x340bc400b8016 0x100c160815c801b 0x5e61bc87d282bb))) (q (q (w 0x20f2135c2a104d5 0xfbc2e6440387de 0x16de3b984148b4b 0x16f6005800702c5) (w 0x16fe20f84210e91 0x6f22e0c48d0571 0x284408405580aa 0x2940e745cd800a)) (q (w 0x14c411c45d18012 0xa7402881bc8bab 0x9e22eec2850512 0x134c2b54631903e) (w 0x34003864c8caf 0x1f4413c46658016 0xa8425d46698956 0x19c612688488cdb))))) (q (q (q (q (w 0xf1a38cc19b0489 0x1d261c480f706ae 0x1dce395875d0271 0x1b603682db0681) (w 0x19923d0c5c50951 0x1e9e341826904da 0x12e23d7c1f508b1 0x4e431947d186f2)) (q (w 0x1cbe0fa872e8fa7 0x164a3f3c45d08a9 0x3043a7481f8a9e 0x134c2ca474f874e) (w 0x21263d28454907b 0x10fc2d0c54f0b41 0x45c1e441cb8396 0xb404e864c887f))) (q (q (w 0xf0c1e38057072e 0x444326405786c2 0x100c132409d822a 0x100e23584b484cb) (w 0x1732427c357072d 0x8bc10845cd814e 0x1992428c4b50976 0x1ec2a446658d06)) (q (w 0x168e26a85a280f7 0xe4a409c37b1025 0xd0a429c2d306ae 0xb6616c838b002a) (w 0x18ca42ac4431049 0x53c0a485fd0182 0x215434583d90c32 0xe1c1c58357079e)))) (q (q (q (w 0x215e16b85cf0ae2 0xc5e18d83170679 0x216642882cb1049 0xd141a5884308a5) (w 0x11c00a84d29087 0x24c4218341067a 0xb5c3c1838b070e 0x154c33c864b0cfa)) (q (w 0x117c241841d083e 0x215c18b88590d16 0x158c1c3835706d6 0x173c39585710b76) (w 0x1a2433c868105ae 0x1a143c1867d079e 0x12d41bc88509087 0x2641af485790b2))) (q (q (w 0x177a42cc45708aa 0xf6430c834b02a2 0xcf4023830c90b7 0x216420883fd0682) (w 0x197c2ac856710b6 0x117c241841f0a96 0x16ec3c486790d02 0xf5439585630b9e)) (q (w 0xe04344868507a2 0xec018430d9086 0x274072807f05c2 0x106c09d817b0c66) (w 0xd2c19783310bbe 0xc141e480f707f2 0xb4434283fd085e 0x110c343882506c2)))))) (q (q (q (q (q (w 0xf3c3418857086e 0x135c28687271086 0x1d0441787e90b9e 0xc6186868b0e56) (w 0x18641d9814f0bf9 0x3543e9403b87b2 0xb4c1cc407f816e 0x3dc23e807f082a)) (q (w 0xc141ab83c908aa 0x10dc221842f104a 0xe74344805710a2 0x1434393868707fa) (w 0x1fa42e7878909ae 0xec3458685105e 0xecc2fe8843079e 0xc641186890062))) (q (q (w 0x195a01dc4d50b29 0x115422b88590132 0x106c01f847d0312 0xb4c3268675082a) (w 0xe5c1c9802d01b6 0xe7432586791082 0xecc2fe83a90746 0xc1c21e842e80ff)) (q (w 0x134c2638553099e 0x19341008181007e 0xe6406d80d90cea 0x105420b82d305b6) (w 0x115422d847d08c6 0x1a0403f835706c6 0xebc1ce864b0cf2 0xff41d985fd0752)))) (q (q (q (w 0x135c3c487e90d0a 0x1e0c34385cf105e 0x1caa018c6890062 0x26c07a403f89ba) (w 0x26e03b854880ff 0xa1c06ac225041d 0x2941b240d98512 0x29c2e842e18792)) (q (w 0x7d41ab8458861b 0xf22198c285072e 0xd9400480a50622 0xc433f4411904a) (w 0x10f613082b88063 0x177a23ec4a1085d 0x1152250c34b029a 0xf241ab830508fa))) (q (q (w 0xf6430c8109078e 0x156625083f689bb 0x1e243f4874109ba 0xff42e7882f0e56) (w 0x1a2c34386330d0a 0xc143eb44dd8cfe 0x16ee1e383c906ae 0x92c12482230169)) (q (w 0xe6416b867c8ba3 0x92c0bd802f0836 0x7d40ff867501c6 0x9dc3ec84568c33) (w 0x2741ce86770c32 0x16ec1fc80f7022e 0x1e243a287e90e82 0x173c417872b09ae))))) (q (q (q (q (w 0x1a1c250868507fa 0x276319867f09ba 0x18cc39587410ab1 0x7cc22944a1879e) (w 0x177c2138493095a 0x208c1a2834b073a 0x1d0401883cf07ee 0x27226ec7570e56)) (q (w 0xe3204ec67f0942 0x26a064c35d0192 0xd0c1ac8349068e 0xb640648387067a) (w 0xed4168409b85ae 0x1dc03d42d98772 0x32404d8343073e 0x1ee1a3834905ae))) (q (q (w 0x26e1bd832b0e19 0xe3616384271019 0xf0a250c39d07e9 0x9bc24d42e185c2) (w 0xb2c1bc88248ab3 0x177e341880d0926 0x1dcc04a8077098d 0x119432f86198a06)) (q (w 0x2dc22a845b0626 0x15c1cc835705a2 0xb6c16a867d0726 0x107420a82d305ae) (w 0x1a04341838d0bbe 0x1a2c018864b0cf2 0x173c3c484d707fa 0x216202bc6870d0a)))) (q (q (q (w 0x20fc16b832f08fa 0x153c32f85930ace 0x208c1a4834707a2 0x13842bd83fd07f2) (w 0x1fa42e7878909ae 0x1a1402b839d105e 0x11dc33c86810d16 0x1a1c04e867f0062)) (q (w 0x158c03d833c80af 0x99203dc2d70aea 0xc141e580f7103a 0x117422a835700f6) (w 0x105420e849b0926 0x192c33c868105ae 0x203c20a42658eba 0xe641ab82d308aa))) (q (q (w 0x3dc3b980b7072e 0xc4132867d0b76 0x173c3c484d70e56 0x1a141fe882f0fd2) (w 0x15c343809d0cfe 0xcf615784ba84cb 0x6c0c584d10a21 0x16941c58309032a)) (q (w 0x1ec20a841b0192 0x192c33c868105ae 0x154a00dc57507fa 0x11541a484d306d6) (w 0x208c05e80b900ee 0x1dcc09d845d07f2 0x192c33c8681096a 0x1cac3ae84e10af6)))))))) (q (q (q (q (q (q (q (w 0x3dc22185cf0f12 0xef42dd83130bfa 0x1fa400d867d05b2 0x173c41784d70f12) (w 0xe7434283fd0e56 0xc4341805704ca 0x15e343809d0cfe 0xe7c2a78593107d)) (q (w 0x1ec00d83070742 0x192c33c868105ae 0x2dc30c401b87fa 0x197c16982db0732) (w 0x10741898349082a 0x203416883f708ca 0xd5c1bb845508b6 0x6c33e838d1072))) (q (q (w 0x173c2bd84d70f12 0x1a141fe84e10e56 0x192c33c86810d06 0xf3c343803108ee) (w 0xe74411401b8d16 0x15c26e83cf0036 0x6e04e867f0d06 0xc623682a50971)) (q (w 0xa0c14380a3041d 0x173c3c4845480af 0x27620e841880f7 0xb42064c22f08e5) (w 0x111425b418b8656 0x8be14e82b8832b 0x1022132c429031d 0x86e22a845b0436)))) (q (q (q (w 0x125a184c46b05a1 0x100c168434784de 0x6c33d43cb8eae 0x119c0fc84568037) (w 0x102628585568807 0x106615682a90cc9 0x6062108181082d 0x4f2210c2a10505)) (q (w 0x28c1e34465819e 0x82e112820a88fb 0x214226ec52302b5 0x125a288c2cb0886) (w 0xcb425b452388da 0x10a424582d10832 0x164e1bd86830602 0x12ec25c84430611))) (q (q (w 0x1a0c21384290832 0x12dc1bf82d08613 0x10a418484190656 0x114634182fd08a2) (w 0x12da2d2c4af0571 0x112422784190b82 0x11b424a44498852 0x7a40f787a70cca)) (q (w 0x1e9c2d284948b83 0x1d4a2d2c5c1088a 0x21242b745df817e 0x186626f82788adf) (w 0x16962e085a508a5 0x3143ac43098612 0x1692325c3f305ae 0x131434483090b26))))) (q (q (q (q (w 0x2092184c4c30d16 0x164e22182d106ea 0x19d42d981ff1029 0xff405a824708aa) (w 0x3dc1ab8363071e 0xf0c34286870cee 0x117424782e10792 0xc9414582a90542)) (q (w 0xf2c40984bb096a 0xc2417d809b0b26 0x131426186890d16 0xc2633f801b0d06) (w 0x1a2434584490b49 0x6c33f84c50986 0x1a2c261867e8797 0x9b424d44498036))) (q (q (w 0x106625d84190b27 0x106422287a70935 0x7fc2ea441988a2 0xa1422a86770b66) (w 0x37c0a08357041e 0xbcc39a8393016e 0xe9432542f38cea 0x5541fe82f30cfa)) (q (w 0x98434286870cea 0x117423684b1049a 0x1564249849b0bfa 0xf3c22883450cf6) (w 0x10643ab835307c6 0xf2c34184490612 0x131433f42f38cfe 0x6e00d82f30d12)))) (q (q (q (w 0xbce24a837d08e5 0x28601580a102bd 0x134a184c45f0d3d 0xa221bec103020a) (w 0x19421e5c287044a 0x1c34c800d0016 0xf2405283c28833 0x11260608710814b)) (q (w 0xa0a20cc6990831 0x1f9a228c2870146 0xa2c2cc84b90f12 0x16963ab83c68b33) (w 0x8ea2eac7ad08a9 0x117412684550f26 0xe622fec4930936 0xf1a050c3930142))) (q (q (w 0x27c051839706f6 0x136e26d841a86f7 0x772325c26d000d 0x98424d464d8a3a) (w 0x195e19283548ca3 0x188a32fc0df0f1d 0x27c0b146758292 0xf241bb818a8cef)) (q (w 0x2d4125418b879a 0x1fb233fc7d501ca 0x1a063ea81150222 0x92c12482230cfd) (w 0xff426d823c8cff 0x1a160ff823689b7 0x1efa343c53904f1 0x1c360fa81ff0496)))))) (q (q (q (q (q (w 0x8f229cc53904e9 0x14ae0c287c90a56 0x5bc0ce80b5048d 0x1e7a0cec5d1031e) (w 0x1152388c18702fe 0x1a343acc2790f16 0x1e3e1fe84548f07 0x9dc3c5c78b08b1)) (q (w 0x1e4e34e86b103fe 0x12d4145845d0eb1 0x1e0437d47598976 0xaec20482dc8f4f) (w 0x14a40ff850e8813 0x1f4e28e81da8f5b 0x8ba3ebc229096d 0xfa437347d983d2))) (q (q (w 0x1cd40c547e78d9a 0xc0417b83988e6b 0x200c0c2833485ef 0x1b243548819102e) (w 0x1f5408b881900e6 0x5342f443018d92 0x205a180c7d50602 0xc040a3480d8362)) (q (w 0x203440c43018faa 0x20363ea81170d52 0x106c21a87e90b11 0xcd41fe833b0672) (w 0x205c33f881902f6 0x1b24354880d1006 0x1efc34087d5022e 0xc063ea81470602)))) (q (q (q (w 0x12f41ec82950cd1 0x169c2cc86d4866b 0xcd61f483350862 0x16c1a280890bc9) (w 0x4a41fd81e30106 0x13d43a081db03c2 0x1e1429e853f0776 0x1d643e183d9052a)) (q (w 0x6c41fe8335086e 0xd5c1e0839d102e 0xbc26c80a11006 0x12f42e8817b0046) (w 0x45434080f71032 0xfa430f81170d4a 0x1f540a381090602 0x4261fe880280b7))) (q (q (w 0x1f1c29d878908b6 0x205c0ff88190362 0x132440b433586ae 0xcd41cd82d31006) (w 0x1efc1f486a51032 0x3dc08b830100b6 0x1f5432f87d5028e 0x200c0c284da80b7)) (q (w 0x206416c839305a6 0x1efc0ff80b70fce 0xc063ea805b01ce 0x14b42cd81090869) (w 0x7fc18083ff0472 0x1efc05b88190362 0x205c182832701ce 0x1f5402d8141079a))))) (q (q (q (q (w 0x42406c87fc8213 0x39c0a083cd00b2 0x16c06f80e50fda 0x6142cb41098faa) (w 0x7d4180c8171006 0x39c3df80b71032 0x42402d83570faa 0xa843c687c2866b)) (q (w 0xa2c25e85290eb6 0xcee15984968673 0x200a1c9c4b10191 0x1f041ff83390f8a) (w 0xe4c19d83cf1032 0xa2414280590792 0x1efc0a080b7066a 0x37c07287ed01ce))) (q (q (w 0xd8402d838f0faa 0xc0440c40df8212 0x1ff40ff8357016e 0x39c3df810901be) (w 0x188a02dc7d500b6 0xa540a4861f07d2 0x162c22940df8faa 0xf141cb87c10922)) (q (w 0x10dc1ab845f0492 0x115c0f1817b060a 0x78421a843108b6 0xeec2cd878903ba) (w 0x19413a853d0a76 0x1f5402d81450286 0x37c40c81b10fce 0x1c34013881081cb)))) (q (q (q (w 0x16c0a280e503ea 0x39640183fd0faa 0x3943df87b10f91 0x16c03281b101be) (w 0x116a06fc8031032 0x1fa43d284350f0e 0x3961fe87c90a2a 0x1f8c1bd83270f69)) (q (w 0xa1c112820f06c6 0x1efc07281a90512 0x1f5402d814300ca 0xa440441099032) (w 0x2a180c39b072e 0x1f0414e82b30b8e 0x14c1e483cf0f1a 0x1f9c0a184bd0fda))) (q (q (w 0x37c3fe805b0faa 0x922193c28b0f86 0x32419380270566 0xa241438209040e) (w 0x1ff408483610286 0x16a42e187c301be 0x514180835708b6 0x200c1fe805b0faa)) (q (w 0x1e3413087c08193 0x12442294289897a 0xa2425184870f82 0xe6412683cf073a) (w 0xa412483c90e6a 0x7440e6817b060a 0x78421a84310fda 0x3240d48051037a))))))) (q (q (q (q (q (q (w 0x14742cd85b90b86 0x116c2d985af0b52 0x50c03284bd0212 0xd8c1ab87e71032) (w 0x16c3ea81450602 0x37c3fe880307fa 0x7d42ee40c98f86 0x50c06f87fd0192)) (q (w 0x205c3e187d500b6 0x67401385d08193 0x42629c81e081bf 0x7fc40b81b101c9) (w 0x1943fe80df0f7e 0xd8c40188190286 0x16c3ea81450602 0xf84221866c81bf))) (q (q (w 0xf241c9828681cb 0xa43f6805300a2 0xb6417b83990926 0xd843f3814305a2) (w 0x1f540a2830106c6 0x32407280df00b6 0x5e439c402981be 0xa1c1428051037a)) (q (w 0x32406f80290542 0x16c0a281430602 0x1440df40298faa 0xf241bb836480b7) (w 0x38c33b40c9908a 0x1ba206fc249048a 0xa439e40e5830a 0xf7c3e885a48053)))) (q (q (q (w 0x66c3dc4145858e 0x38c0c7816f02da 0x9d2144c247048a 0x2a0fbc1f7051e) (w 0x89405a428f83ae 0x17402f879e8603 0xc9e1fe845680bb 0xcd6039807d0bb5)) (q (w 0xcd431c806f0bc9 0xcee16b83408673 0x1a521b2c07d0a05 0x33c1c440e581ca) (w 0x18e407e861e86ef 0xbf424c437b8d4a 0x1fe4286439385f6 0x2c003865487d3))) (q (q (w 0xa121fdc00d0d5a 0x2c2aa43ff841e 0x19040068641000e 0x12dc1bf82108923) (w 0x45c143437f8976 0xf641a583f68933 0x13261158282897b 0x74426dc8010421)) (q (w 0x88c26445398e72 0x11c626d84708993 0x1aa4089810f0cc5 0x18ac1d985f489b7) (w 0xbde17b842c8aab 0x172a216c0a70169 0x9a43254589814e 0xffe3cc83fe8b17))))) (q (q (q (q (w 0x165e369834b0be1 0x1a6a2ccc44d096d 0x1cc2f045a587fa 0x16a63ab84ba8b4f) (w 0x17760f581f10921 0x552325c2a10571 0x1543cc465f87c6 0x1d5a334c4950992)) (q (w 0x11b43208669084e 0x9a424a40318062 0x164e21485928cd3 0x125425681ef08a5) (w 0x19042c9809b04da 0x9b4325409b8852 0x7bc32544ad83de 0xc425684908cdb))) (q (q (w 0x124e23684928063 0x109c2c686410ead 0x164c248846d0926 0x1d5c245858c8927) (w 0x190421484270922 0x11b4334448b8926 0x12b404d8490895b 0x9b424a409b8916)) (q (w 0x110c16c8410895b 0x18d2334c64108a6 0x9d40fa81ff048a 0xa2c0ee85150e8a) (w 0x17740cd84bb0672 0x6c433481e3089a 0x11ac31b86450c66 0x552256c4ad091e)))) (q (q (q (w 0xd4417083bd0e7e 0x16a4409872505a2 0x124425682fb0896 0x124c018849d0c82) (w 0x1632018c09b0916 0xc604d803108da 0x55404dc3530ead 0x124e1a982d08917)) (q (w 0x1052256c45d0f41 0x6c4218458d8baa 0x8be130822e8b53 0x1db437784c50e15) (w 0x18ce13082448bab 0x19a61fe8723097d 0x19de1d183a70c11 0x19dc30983a50dd9))) (q (q (w 0x1b5c1d986068cef 0x1a06114842c8cff 0x19fe33b867f0dc1 0x11d612380a308e9) (w 0x924122809f0169 0x7bc0f484908e1b 0x44c08787508e47 0x1602087c0e70e66)) (q (w 0x1bdc2c5800b001a 0x19fa089c26d04d2 0x1a422c5c39d0936 0x169c348473580fa) (w 0x1034223435386a6 0x169e00685bc888f 0xdda2dec4c10f19 0xfc4038437787de)))))) (q (q (q (q (q (w 0xe36164838c80e3 0x119239cc0290035 0xb3c0a2446587de 0x1cf62608820828b) (w 0x1c4239fc3ef0e9d 0x10142df471182ae 0xfbe1f784488b7f 0xb5c1a580730681)) (q (w 0x8b415c43e787ce 0xfee35683fa845b 0x105a224c0650f99 0xaa415c474f87fa) (w 0xd2c2f9475184b2 0xd2c30f47598daa 0x96415c476d8bb2 0x97412c86648f0f))) (q (q (w 0x2d4002818e8f1b 0x11d623a81468f43 0x924122809f0601 0x1ec622784948603) (w 0x1ed624a8229048d 0x1c005800d0af1 0xde41cb45798df6 0x8be0f4822e8f73)) (q (w 0xa123dfc2f30ca1 0xa6c0b9877f00aa 0x1f060f787f28eff 0x185a3e1c0db048d) (w 0xd2c1ec85db02a2 0x111423881948f8b 0xa5e14b816688e3 0x169a031c06303ad)))) (q (q (q (w 0x340af47c7840e 0x11ca3e6c00b0f93 0x2b402e447386f2 0x17609481270156) (w 0x1f4607d80f909a5 0xa023eac18d0485 0x17da140c2a3040e 0x1f1c12342a3829e)) (q (w 0x12e2015c02b031a 0xf0425c47e38422 0xca41e443c182f2 0x132626480568fcf) (w 0xbee17e82fb0935 0x16f217ec7a508ad 0x1efa2dec4c10b8a 0xb5c31c45c58852))) (q (q (w 0x1fce2de86468fdb 0x6923fcc4c31045 0x130c3fc839d095a 0xa6c248828b0fe6) (w 0x18f41ec8029053a 0xa7c30b82a10c92 0xe9c0628488834b 0x342fd448984a6)) (q (w 0x1834003860d0016 0xd5c3c5827a895b 0x17ee1e483c301ee 0x3400580070b01) (w 0x1c0b0478b8dee 0x1c32d47f3801a 0x1fe6366800d0016 0x18e41bd806f0c61))))) (q (q (q (q (w 0x61434846318d4a 0x5ec06f87fd8d9e 0x2b4055879e81bf 0x7840338083024a) (w 0x14f429f83bb09ea 0x114a033c1e504f2 0x20e1888443064a 0x1d5c258839308a5)) (q (w 0x19c07b83c90966 0x18c40a5860501be 0x1b2c32c86cd0bca 0xabc30f828b0d6e) (w 0x44041826d0322 0x10a4368867b0362 0xab415487f903de 0x19e01482a10d4a))) (q (q (w 0xc641c2836d0811 0x8f422d845705d2 0x106c20b84350862 0x1c842cd87430f12) (w 0xff413a853d0a76 0x63434886cf03fe 0x1a9436886cb02f6 0x3dc34340838022)) (q (w 0x18c406f814703b6 0x84157802900ce 0x69c01c85e5003e 0x19ec35281b10106) (w 0x7bc14582a10da2 0x1fe432d842904da 0x76a00fc2ad0552 0x1cc2010c4570b56)))) (q (q (q (w 0xfcc32a85830a3a 0x198c039834b0506 0x1e2c3fc8161001e 0x169c006800b000e) (w 0xf3c236839d0052 0x1e9c24a85c10936 0x7a4227844d0976 0x20dc15c81e303e6)) (q (w 0xcdc21a400f88ee 0x1c842cd81e10836 0x6c413a853d0776 0x1e2c3fc83fd030a) (w 0xa2c0ff86650ad2 0x2c00382a107f6 0xab423b87a7001a 0x106201cc00f0552))) (q (q (w 0x1c0af8039048a 0x1e9c00585a7001a 0x3c15482ad08ee 0x114c39280a48073) (w 0x126c25884af08d6 0x3c2148171092a 0x1f6a033c03903de 0x195c24d83bd0fe2)) (q (w 0x1254257845305f6 0x10a40aa806702e2 0x3c157803903de 0x29640f84248107) (w 0x1e3a055c1710315 0x104c3c140ad8f4a 0x157c0f08341030a 0x178c03980ad0a2a))))))))) (q (q (q (q (q (q (q (q (w 0x7fc2fd40ad8d5e 0x14ec3c4878f0d36 0xf0c1ab80ad04f2 0xf4c16a80a4815b) (w 0x1c8402e8341082e 0x16cc2d784f70ac2 0xff4039818508aa 0x1abc2f186010d1a)) (q (w 0x1aac351861d0d52 0xa405681590362 0x443c983c306ae 0x4541ab80af003e) (w 0x5040a184750786 0xd5418980ab01ee 0xd1417d86570036 0x117425884af08a6))) (q (q (w 0x11dc041814b092a 0x64415782a10516 0x10a403381ef001e 0xb42008c0290072) (w 0x11ac22982fb06a2 0x7bc0b8800f095e 0xe2007c0390852 0x3e008800f0b8e)) (q (w 0x6142d487eb046d 0x9a422286648023 0x4200fc00f04da 0xfea008c1ff07fa) (w 0x7c2b480110842 0x34003878b02c2 0x111420c800b0b4e 0x9a4126840d086e)))) (q (q (q (w 0x7e007826d04c2 0x109418c836d103d 0x116c22b82e9032e 0x76c20b841b086a) (w 0xeec1fe81b10022 0x1e94296859b0e42 0x6140ff82370a52 0xfec01cc1130023)) (q (w 0x15142b4842100bb 0x11dc0b181610aa2 0x9b41308419049a 0xe2033c00f04d2) (w 0x98420c824d08ee 0x3c134826d0073 0x20c3fa86ac8107 0x103c20086bd0de6))) (q (q (w 0x9b41348067000e 0x172033c01f001e 0x100435e86f30fea 0x11dc033800b081e) (w 0x98420c801f049a 0x176007826904da 0x1bcc35e84010071 0x3420787f507f6)) (q (w 0x9a4136801f00ba 0x9b41348665001e 0x9bc2454039801e 0x12dc246845302ea) (w 0x7a400f800f055a 0xffa02ec3e30072 0x45c0dc82850b12 0x3c130805d0932))))) (q (q (q (q (w 0x18a02ec039055a 0x7fc3584063837e 0x1e942fe845907fa 0x19e0c2823b0a52) (w 0x19c35787ad0f6d 0x8141d585a080cf 0xcfc21883f3060e 0x16c42b0859b0e82)) (q (w 0x20e1fe84550b5e 0x1a542ff86910362 0x1a3c34b869b06a6 0xd5c033868d0d3a) (w 0x13c0a383cd016e 0xb941a28029009a 0x17fc0418690809f 0x1a5c34d83530d2a))) (q (q (w 0xd5c033869d0d1e 0x1640a383cd016e 0x13c0eb81a900b6 0x114c1a281c10052) (w 0xd54031811505ca 0xcac1e7814d0292 0x181a027c1e908a6 0x197a02dc0cf017e)) (q (w 0x123c229804f0136 0x127425b845d091a 0x3c1378261049a 0xe415681e902ea) (w 0x12ec02e8739003e 0x7e00f8039055a 0x198a01cc4c5007d 0x13e005800d000e)))) (q (q (q (w 0x1a4a02ec4c50e3d 0x16e02d85ff0182 0x15a2027c6e7009d 0x1bcc005800d000e) (w 0x10dc182843280cf 0x26e3e9850c8107 0x1de2052c0cf0475 0x1cc2f440ab80fa)) (q (w 0x144026828e815b 0x37e037813a809b 0x154a089c06f0c75 0x20b2092c3d507a2) (w 0x128c22b4143875e 0x6fe2cd843082bf 0x18820ebc105098d 0x186428641e581fa))) (q (q (w 0xf641a5803e851f 0x32c26342d58c42 0x54175854885cb 0xc7c02083730116) (w 0x4e41fa83f70952 0x170c09481270276 0x14dc27a875d0e82 0x3f41ec82770a7e)) (q (w 0x5626183eb052a 0x106014867f0b91 0x133a045c1ff0ba5 0xba421241278522) (w 0x8da094c4170836 0x8f2175c25102fa 0x75a17dc1e1026e 0x60c0be84cf0206)))))) (q (q (q (q (q (w 0x9d40fb82fb0526 0x137c298851d1066 0x53c31041d78a1a 0x75c0d886de83ef) (w 0x197431d84c303fe 0xa436b86b90db2 0x1a9c371867d0d26 0xb9606382e48527)) (q (w 0x1b7c189c1b107d1 0x7fc01486d70986 0x19f434986a70f96 0xd7a149c2930dc6) (w 0x115c22d84610126 0xc7e2a6882f0f4a 0x12c21983e30fed 0x3f40a5863a864b))) (q (q (w 0xd4e15c82af0c42 0x8ec12682530c0e 0x4dc0a3863a86db 0x19603280f7016e) (w 0x76c0f081e306da 0x14c436f81b104f2 0x20bc28687450a3a 0x78c1a9436d830a)) (q (w 0x94c032860703be 0x7fc342823d049a 0x574231845686a7 0x18ea1b9c58502ce) (w 0x134408180ff0a82 0x6ac1a9818306e6 0xc4c13a82eb035e 0x147429881ff0ed6)))) (q (q (q (w 0x20bc28687450f4a 0x197436c86b906da 0xa4c33e86930d4e 0x1b5c37084c50052) (w 0x13421a9c293003e 0x76a1b6c07900ea 0x7821c2c1c70356 0x143428e883300ca)) (q (w 0x98e131863a8727 0x133c1c981af05ca 0x1a1411e82eb049e 0x143428e8531070a) (w 0x1b6435c86e1098a 0x7c1c2c1ff0cba 0x19f434986a7030a 0xd4c36b80290526))) (q (q (w 0x1b5c1c283528727 0x1a9c349867d0052 0x4041928620870b 0x150c07f8298864b) (w 0xa662678509098e 0xd7a0fbc29103ed 0x8842e484590752 0x131c0e3856b099e)) (q (w 0x194047873109a6 0x197436c86b90f6e 0x14c428e882f0f4a 0x1960ff84c50a1a) (w 0x93c30381f70531 0x1b7c192806504a6 0x197436c86b91066 0x20bc3f4828b093a))))) (q (q (q (q (w 0x1352032c1ff098a 0x57422c858708c6 0x1e941b9831f0126 0x4fc131408f905e) (w 0xdcc268808f106a 0x6bc0d5827303b2 0x5f40ff80650362 0x1d743d283850306)) (q (w 0x1b84262872b105e 0x1a9c32e86d90d72 0xa4149867d0d26 0x7c1c983530dae) (w 0x16c31d40658526 0x4fe39681dc811f 0x15fa0aec3510925 0x208a0d5c1f103d6))) (q (q (w 0x168c10241c7879e 0x7ae2ca812883b3 0x7c6112822b0489 0x9220fbc06f0e61) (w 0x78409e817b016e 0x8ae1a5871e8443 0x41e26684f1020d 0x98e09e872d03c1)) (q (w 0x1b4a139c24d0e79 0x1cd431a429386ca 0x16c06285f68533 0x1f409e431f8702) (w 0x1fca1a9c0c1064b 0x103425b43738016 0xe4e0c28754870b 0x83c00481bd08a1)))) (q (q (q (w 0xf360b9820e8787 0xf461eb83d30aa5 0xdee1b2837b0ee5 0xa3a1e9c55d07cd) (w 0xc740e5428f8362 0x20ea0e5c4a50952 0x684386431d8f8e 0xf5e3de870687ab)) (q (w 0x782068c4eb01a1 0x7d411e43e98a32 0xd642a443fb8506 0x10060e6837287ff) (w 0x169a207c1850e9d 0x104e150876303de 0x4ea20dc2ad08e1 0xb54371443381fa))) (q (q (w 0x7c38342d58bce 0xe8c2e444518e12 0x18a403e843288b3 0x118635886d10c8a) (w 0x118e2f181b10bdd 0x11ae35287310da1 0x1f0a16ac2d50d8d 0x18da03fc0db00fe)) (q (w 0x422236c6a500fa 0x3f403841098362 0x53c0a586230c7a 0x7960f286a680e3) (w 0xae203fc2c700fd 0x1ebc123447583d2 0xae40f981548917 0x18141d986d2891b))))))) (q (q (q (q (q (q (w 0x124e1d986b2891f 0xd2c2f883b30bad 0x128e1fa83f7091e 0x1c2a252c3730841) (w 0x1802258c6150766 0xf6431544938926 0x187c1ec86d4899b 0x1336266870a89d7)) (q (w 0x37e2f380df0c75 0x13c6339873d0af1 0x1d2227ac7a70b4d 0x3042e787730ae2) (w 0x106a284c3a5038e 0x1dfc1b9441b82e6 0x7c20d87c70506 0x188228cc2a10ec6))) (q (q (w 0x7a400a82b90556 0x197435c86d90d4e 0x202a29bc57f0dc6 0xe6e124839b005e) (w 0xac415c81ed02a9 0x5440f6c16d02de 0xaac03081328563 0x4ce130883a80c3)) (q (w 0x7741fc834b08c5 0x8a43d8843c8557 0x4cc04f80b5044a 0xd94247413384c2) (w 0xd94363446381da 0x14f60a8837a8a77 0x18229fc3650d99 0xf643b6816b0216)))) (q (q (q (w 0x13c41fc80a90eb2 0x128c1e7846301de 0x13f427c84ed0af6 0xce407080e9027a) (w 0x2dc28480ed0a76 0x20ec12c824d0266 0x18405b853c80c3 0x2a618283c480c3)) (q (w 0x15ec23584630555 0x4f427f84f90776 0x78c0f980b70672 0x2d412081f10f0e) (w 0x1860998061013e 0x38613087b50f7d 0x2d4112844f0879 0x384074c265000a))) (q (q (w 0x38613082470492 0x8943c381e30ea9 0xce4124817b048e 0xd8c05185ca8217) (w 0x42c05a85370012 0x18412381f50a12 0xae411287a08217 0x91c124810b03e6)) (q (w 0x19fc39e410b80c2 0x202a099c6e30dc2 0x17441258005014e 0x15e41d984f082d7) (w 0x17c423486d283e3 0x1d641e4873d01ee 0x1c7425183f9079e 0x114c18881d50112))))) (q (q (q (q (w 0xdd41df8717058a 0x13640f48399073a 0xc011802f004e 0x5ac0c782f703e2) (w 0x42c12682590266 0x3b4284806101c2 0xf640a886208047 0x1ad40d88708804f)) (q (w 0x114c3f3879680c3 0x13e42bd83f9068a 0x8ac3634089827a 0x6742e6839b0bce) (w 0x142419c8089016e 0x4c409682b102da 0x3b40f681ef0572 0x97438681a1031a))) (q (q (w 0xe5a044c02302de 0x140c05b819d0b9a 0x162c32885f100de 0x5bc386818d0342) (w 0x974158839d04ba 0x3b401180890766 0x1e04117831c8047 0x14fc3e3408984c2)) (q (w 0x1722070c83b0fb2 0x3841268365100e 0x38604480b70526 0xc01783bf0141) (w 0x15fc0c782c9059e 0x1f6412482070f8e 0x17c2050c0891076 0x208c1a584cd02a2)))) (q (q (q (w 0x13aa085c6d30e3e 0x4ec03e833902a2 0x114c0e8828701ee 0x208c39583450eba) (w 0x7a414e810b00ba 0x96409981f105ee 0x3b407080a1049a 0x38601180890a12)) (q (w 0x1712085c2070efd 0x1e5a096c25d02de 0x8240578453061e 0x91c1e4818d0342) (w 0x4ec05b80f70492 0x13ac3ae807d06ca 0x208c3958345079e 0xae414f816d0e3e))) (q (q (w 0x384098c25d03de 0x12c2a440e18046 0xb4c1a18341062a 0x2e405e813b0732) (w 0x123c149807d016e 0x19fc1d883ab073a 0x1be433786c301da 0x1cac3ae85630766)) (q (w 0x3840118089017b 0x38409680bc8047 0xab423a40238046 0x169c0038810817b) (w 0x2c00387c881c3 0x75627087948267 0x2d40f6c2a90fb9 0xabc1bd409f813e)))))) (q (q (q (q (q (w 0x7c641d81ef0572 0x139c01b81650165 0x2341a7856509c6 0x3bc1778371023e) (w 0x27c0f8824d01e2 0x1dcc281806f00f2 0xc6c1e780b706ca 0x11f201bc72b09de)) (q (w 0x91c0f680b50b9a 0x106c3a680e0811b 0x23412c825d003e 0x208c38f83cf006e) (w 0x97433640378046 0xdc04fc519011b 0x214c10d40378046 0xb0c2c885b5107e))) (q (q (w 0x10d421883190a16 0x173c3f487a509ae 0xf5c38a83fd105e 0x1b0c33f839d093a) (w 0x27c00f87070df2 0xdc1d583b10766 0x12e2011c02301da 0x1ee41084037838e)) (q (w 0x66c3e341658ef6 0x1d8c32582470492 0x974070419b8542 0x1c7c3e28822838f) (w 0x7c601186390c92 0x109c41d86811071 0x98432884970852 0xe9431d83b30c8e)))) (q (q (q (w 0x7c601181f1073a 0x8260f88261001d 0x86e05e87e50921 0x5bc0f783d508a5) (w 0x1d9c2d484370436 0xf3c32186370c8a 0x7c402e8823068a 0x191c41787e90766)) (q (w 0x65210dc0230412 0x1724248845d055a 0x86c126825904ba 0x7c410486470766) (w 0x81c39141958046 0x69408682b9050a 0x7c641183d90c2e 0x191c104c12d0111))) (q (q (w 0x19240ca81f10766 0x9cc32341f18046 0x191c1d9864904c2 0x8e01181f104c2) (w 0x8e011809f0329 0x187206fc1e501bd 0xf642ec862903ee 0x65628688230a3a)) (q (w 0x79607e806f0a01 0x65435a862d0be6 0x1bc110419583c6 0x13ec3a2878483e3) (w 0xbc053819c83ef 0x1f0c1cc83970492 0x1bc219402f81b6 0xe8c35985f10c56))))) (q (q (q (q (w 0x1cbc41540a781be 0x17e430585f5002a 0x1e8438640158c06 0x3f40fb40db9076) (w 0x175a00ac5f5002a 0x1d7428e81f102a2 0x6c400a872b0a1a 0x8c30086150c22)) (q (w 0x92206fc14f002b 0x213424a80f301d2 0x1eec41d80db0452 0x29a074c0df002a) (w 0x1e1c0ca839d005e 0x1eec41d80db044a 0x54074872b0eba 0x5600a815301be))) (q (q (w 0x29e00a80230545 0x191c22e84a11099 0xf6414a85bd0952 0x15ec2e180a70c2e) (w 0x5431b864909c2 0x7840bd816a802b 0x140c0d8851d016e 0x1bc308850d0082)) (q (w 0x17dc12681510bae 0x184c30a845f0c02 0x54130802304be 0xf6414a85bc814f) (w 0x185430980a70bea 0x5412f82610c02 0x1c3c2eb40158046 0xabc15c815103c6)))) (q (q (q (w 0x97420d84ac814f 0x147405380df84b2 0x180430881b10a1a 0x5400f80230bee) (w 0xa3c30840a7829e 0x17d407e848d0516 0x7c06f86010bee 0x37e01180a7002a)) (q (w 0x6c40f081371065 0x92423081f502f6 0x2dc3ae851d048e 0x3a61bd872b0a1a) (w 0x1acc31581e50be1 0x29c06f801f02a6 0xf4401c40f3802a 0x50c1a5806d09a6))) (q (q (w 0x1a942f180f901f6 0x1aac351861d0d5e 0xce4074813b0ca6 0x1d74270857b02a6) (w 0x97c079872b0ac6 0x16ea01cc0a701be 0x97c00740a787fa 0x18ec1ce802e801f)) (q (w 0x190c1a583e700ba 0x97c0a985db0c72 0x3c323872b0ac6 0x3e01c801501be) (w 0x3c01182090c25 0xbe104800e802b 0x133401f81530b2d 0x5600a814f005e)))))))) (q (q (q (q (q (q (q (w 0x1f640f782810959 0x4ec0ee80f70352 0x1cac286875d0a3a 0x5440f185d700de) (w 0x8c007829f0572 0x16f4145848c805f 0x185401785f507b2 0x1842017c0150046)) (q (w 0xe5c1ab845507fa 0x20bc3d28503016e 0x37e03e86048073 0x1cf4020839d0072) (w 0x5423b860f08be 0x8c017824d0c2a 0x17ac2bd84bc805f 0x169c27087f90c4a))) (q (q (w 0x53c3ec81530ce6 0xbc12f883b040e 0x1fc1714039801e 0xb541248399033e) (w 0x140c1ce83a3016e 0x53c0a983390262 0x35c00a800f04be 0x77200ac02f0072)) (q (w 0xf4c2bd402f8e6e 0x3c04f80148073 0xae40f7831c802b 0x97c3ec8641034a) (w 0x3c01180150bee 0x1d641ec876c801f 0x8e411871f002b 0x89415c82290f61)))) (q (q (q (w 0x52414487bb01b6 0xf642aa4041801e 0x15ec01184a30962 0x524020802389c2) (w 0xe943104041801e 0x534020407f8bea 0x106007814b001e 0x3c011c1490045)) (q (w 0x534020826104be 0x1cc3694041801e 0x824011409f8be2 0x8e00780410296) (w 0xcea020c231063d 0xfac41540d787da 0x3ce00f841a81d3 0x2aa098c25b0f69))) (q (q (w 0x7c09640ab87e2 0x50e0b98470825b 0x7620b5c3ed06a5 0xfc41b24195880e) (w 0x3c0a68022834b 0x76602980c88047 0xf94196832b08a5 0x14e02983610792)) (q (w 0xa140e682070825 0x45c01182a10eca 0x736011864b001e 0xdfc24c81d106e5) (w 0x73412e825904c2 0x8c1508763001e 0x7962d384a4839b 0x20ea01bc211006d))))) (q (q (q (q (w 0x11340f8c4b70452 0x19fc0f78145006e 0x8c15c800f0296 0x5141e787e2806f) (w 0x29c36e41459046 0x67405b83890dbe 0xd5c38685cd031a 0x15c43c487e9078e)) (q (w 0x208c2e7882f079e 0x52c33f80370552 0x29e01181cd001e 0x2c00383fd0ad1) (w 0x1fa43a685bb001a 0x173c41783cf0f12 0x19fc053878b1046 0xab4154800f0296))) (q (q (w 0x512005c023006e 0x8c00582590566 0x2e007814b0cfe 0x44405a87d5015d) (w 0x2c0a0816f022a 0x1a006c1cd001e 0x208c0c783cf0e9a 0x1042003c0b50486)) (q (w 0xf3c25c851108de 0x44400382a91046 0x2c0a0814b0cfe 0x8c05e81cd001e) (w 0x1f7c22c4007801a 0xf3c0a185790afe 0x97412c82b31046 0x52c33f8007049a)))) (q (q (q (w 0x8c00f8023001e 0x1d8c0e3819a800f 0xa8408581430542 0x91c216839a8017) (w 0xacc1c280e0801b 0xde0b2800d04ba 0x1e1c123844d0fad 0x3cc01b82590552)) (q (w 0x3c073800b8016 0x8c00f8023000e 0xd0c18280c8800f 0xb5c1c585730ac2) (w 0x198c36b86c900e6 0x2dc0a080e301ba 0xe1a007c14d0bd2 0x240ec40238ade))) (q (q (w 0x51c01183570b96 0x1b5c36482d7022e 0x1ba400786eb07fa 0x71413a400f800e) (w 0x1eec41d85bf03ea 0xf741ed8483094e 0x170c126825509be 0x1cf428685bd0b72)) (q (w 0x3c354829509c2 0x1aec0a486230dd2 0x117c330814b0c12 0x19dc37680070dde) (w 0x3e00386d70296 0x50c085808d009d 0x107422940238542 0x35c20a81e3068a)))))) (q (q (q (q (q (w 0x1b2403982d70e62 0x1b5c1fe8431086e 0x135c286851d0362 0x158441787e90b9e) (w 0x1aa437486eb097e 0x3c0a685e90046 0xdb409e400f800e 0x91c0ad80b70a4a)) (q (w 0x115c1ae81f5042a 0x1434393823100f6 0xde12685cf0f12 0x9c401b83fd0dd1) (w 0x1c36b86610d76 0xd640fd85be806f 0x1ec22b84390876 0x166c22f83fd0b52))) (q (q (w 0x1ba42e78789097e 0x16e424180370d52 0x1aec37584e10b92 0x1bbc22f86d70cc2) (w 0xe0c2454037800e 0x173c2818789016e 0x97c0a985e900de 0x1bb422f80370cfe)) (q (w 0x3c36b863d0dde 0x1f43644037800e 0x18240a78622811b 0x190a053c0c101fa) (w 0x1c31e40af8fda 0x1aa2007c00f016b 0x53c31180fd0046 0x140c09d80c10c12)))) (q (q (q (w 0x1b5c046872b0eba 0x3e0078037000e 0x1d7428180a70275 0x7d414440238e56) (w 0x82435482950626 0x3c13081490c46 0xde00386eb0dde 0x1bc01182090d51)) (q (w 0x1b22011c0070bd2 0x8c0a9860902d6 0xdc31e872b0eba 0x7c00386d7001e) (w 0x8e00d800f801e 0x188a000c00109b9 0x1c37740378aaa 0x1c37640a78036))) (q (q (w 0x3f413b40c18036 0x136c02940d7852a 0x6841868163021e 0xe6c123802b03de) (w 0x9c43ec82490142 0x14e373838101ce 0x172403d839d109d 0x117c1fe8053049a)) (q (w 0x39c00386e90dd6 0x14e00d814b0046 0x29a05ac0b50035 0xff417e405380a6) (w 0x1bac41781f508be 0x1c12f87c30dd2 0x29c029801b02aa 0xe7419840538046))))) (q (q (q (q (w 0x284126845f0e7a 0x140c09d80b701ee 0x20bc037875d0f4a 0x2d400385e90e56) (w 0x53c05387c10036 0xe04029829f0292 0x23409e40538046 0x692046c247016e)) (q (w 0xe743648397016e 0x7d4046824d0e7a 0x1e9422a845706ae 0x20bc22f83fd0eba) (w 0x1c37486eb0e56 0x534053801b016a 0x20e2011c02300a6 0xd5c054405386ae))) (q (q (w 0x1e1403d843501ee 0x143426f83fd0362 0xf3c375882f0fd2 0x188c22f82950b7a) (w 0x52435480a70dd2 0x16fa050c01b000e 0x1cf42428609075a 0x7ec046824d04be)) (q (w 0x115c21a831903ea 0xff40d885a90876 0x1aec33086eb08be 0x1aa405386e90c7a) (w 0x1d7427085b9000e 0x20bc3d287e90e56 0x30401180a10036 0x23638c883a8047)))) (q (q (q (w 0x15fc2bc83a3009d 0x18f40d286c88143 0x3c00580b701ce 0x2e00d80070046) (w 0xff416983570b19 0xbd417c80f4801f 0x29e1ae83fe8047 0x322054c807064d)) (q (w 0xb8205ac0090236 0x1fba060c2cb0652 0x10404740c988ba 0x23e01484e08083) (w 0x37634c80bf0c19 0x386014818507d1 0x38e014874b0271 0x43e36484c50da5))) (q (q (w 0x44602784c50af1 0x6c41eb84c50dd5 0x6e01482710036 0xce240847f0065) (w 0x46e2f681850bc1 0x50636484c30da9 0x10020a2c1a90ec9 0xa409c415b83de)) (q (w 0x4f6014813c8273 0xfe20b1c029070d 0xa41fa41658052 0x4ee014813a82d7) (w 0xfca0c6c02907ed 0xa41c5418f8052 0x676014833e8337 0x140a0d0c0290685))))))) (q (q (q (q (q (w 0xa43a941c58052 0x7360148822838f 0x20aa0ecc0290e79 0xa441a41f78052) (w 0x84601485c88413 0x173a10dc0290a19 0xa441742218052 0x8c6014872a8457)) (q (w 0x20ca121c029097d 0xa43b9424b8052 0x1b6014806c84ab 0x1c7a12dc029062d) (w 0xa433442658052 0x1ee014807a84e7 0x16f201fc029007d 0xa402e42818052))) (q (q (w 0xa26014831280bb 0x26a0ebc02903ad 0xa41c9409b8052 0xa4e01484a2851f) (w 0x22a151c0290bbd 0xa4017408b8052 0x1e0148006805f 0x752131c02904c5)) (q (w 0xa441841d58052 0x2e014800a8557 0x164a014c0290649 0x5bc214826d05e6) (w 0x15d40cd426d803e 0x16c02086348563 0x16e2db81628083 0x22441d822501b5)))) (q (q (q (w 0x9d424f85a88113 0x1cc428a87450fd2 0x179a06dc3fd0362 0xec42a941138226) (w 0x3f409d42c38756 0x2e605c84d2858b 0x4fe037813f0279 0x25e1b580970a91)) (q (w 0x92a165c7270435 0xc432342cf8362 0xb4e1fe87068063 0x1660de80590169) (w 0x860c281ff0041 0x20fa05ac56f02c5 0x16bc28587210b22 0x11fc17882bd060e))) (q (q (w 0x2d42d68455080a 0x2d61fe82d70b1a 0x4ea02cc0590375 0x1bc09d41bb81ee) (w 0xb86287822a85ab 0x44e31d81130275 0xae214fc29f050d 0x166c12142e384d2)) (q (w 0xbce29c84c885df 0xa961528829096d 0x19fa108c2530421 0x192c00f80f304d6) (w 0xbd401386e285eb 0x1b5c01f826503e6 0x44a013c34500ca 0x1b72089c0f7022e))))) (q (q (q (w 0x7cc2f38073051e 0xbd633e869303c6 0x1b7c20784d70441 0x1e5c22380c085ef) (w 0x5cc0e980568183 0x10dc21881a90182 0x1b7436f83fd00ca 0x114a060c2430b36)) (q (w 0x107436380c105ea 0x1a4c33e86dd05ee 0x179c15281aa8183 0xa3c0ed80730352) (w 0x61436381e3089a 0x6ec31d41ab8dba 0x1b5a0ddc43f0792 0xcbc0dd83cf007e))) (q (q (w 0x10dc2178305066e 0x19406081ab08a6 0x1b7c13983fd0d8e 0x1b7417b841d030a) (w 0x1c9c28e86930cfa 0x306121859b0436 0xa7c3b282c707c9 0x6ec089832b0316)) (q (w 0x3840ce81a9060a 0xd1401385e700e6 0x8c439385630182 0x19436e86c70436) (w 0x9e33e86db0d26 0x1b5a032c4c30dad 0x1b8c00f86e1098a 0x13c02700ca))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,100613904670767),(5,16644497536),(6,7932937722393150259350),(7,7785422279210133422183),(8,2434154102740137023413956483932207),(10,9297861653862831333457),(13,136348099371051),(15,2072825),(16,287233222569890881542723854378),(17,7416487435122425118868),(19,14362787926),(20,1288072927291629590),(21,68915671629080378624761991),(22,118761685926023),(23,1771099123350428139534),(24,1139505274328907806),(25,25577717216070220029365154163137664180975942377482),(27,1116978479696125980),(28,106691504047167206748184593),(29,13318999609771288756258),(31,70375254491216),(32,963870386419859479),(38,584376614251204040031361687691),(39,98967590600800),(41,118761685844051),(42,11544125595),(43,846779546498138282),(44,14362706091),(45,31435871780660690543067206),(46,66526963761232),(48,1135009369000632363),(49,4787153802824199158615353953747082),(51,98967590600806),(54,12322888955985366491143),(56,10552226713686711427089),(61,70376529608786),(63,7895909108658951888924),(65,1630433370859986986),(68,1121500223413608616),(69,576493741612130330),(70,101167352135857),(71,3383424),(75,16617236416925606785221221818539524102),(77,576487143736950822),(78,1612416766616059942),(79,1116971880478531599),(80,9150548929847785488473),(82,11437373169657520111647),(83,2028456387020017684960776139390982),(84,111834936018360733971103794),(85,2914801762269296582678),(86,648571128201469967),(87,86867257647134),(90,2616718073605124889658329586614351),(92,1012654900665982928595003195398),(94,16980050093),(100,139102986395765),(104,118477903405421912725274630),(106,103916064104594),(107,11585118260681968443421),(108,842273197286178962),(109,2616740356223452799468303815139342),(110,1031424380426772503),(111,684572983964139535),(112,4722830383870988599310),(113,2066283055127776673814),(114,100062000963623),(116,10551974491763392094230),(121,2072749),(131,163425615864559321056148537350),(132,32340979549720044529565710),(133,12550856885),(135,16644055118),(136,1116991675178483841),(141,819734300173066256),(146,123315045737123898500644930),(147,960671695881713977011655163933),(148,108816532174561988472799270),(150,16711606441),(152,1121523862846480534),(153,1026919682631073959),(156,157232243359766),(157,157232243359758),(158,157232243326990),(159,1771099123350428106769),(160,16912490574),(161,139104865452205),(162,139100771532843),(173,125356406612139),(174,125358554357905),(175,13651153624428450390066),(176,94018043199622),(177,1540279456911474758),(178,1585337444088873040),(179,14905419600110310195234),(180,136905573728361),(181,1585337444088905816),(188,136355885244595),(192,13208413748962376736809),(198,1585337444088905808),(199,1585320401323098192),(202,37480722140563735033741346),(205,1540279456911376406),(206,1504246261309063182),(208,1504245711217672206),(210,576504186167091222),(218,10994736874783114616842),(219,10994736881380184383498),(222,11544125578),(223,1914089222441812010),(226,70370824732686),(227,2066283061724846407694),(229,517250467903347457704092858406200857395266),(230,70375254491224),(231,102816283836554),(234,576527279736946744),(235,174245343079359018887799839951105105870879),(236,68727597629496),(242,9335079424828491792552),(245,123323642009937538569273382),(246,139102986346675),(248,76473265800605983506342056),(251,1288061931101593622),(258,1639378441399271468),(260,576491542320398358),(261,851282596369686674),(262,102266796671155),(263,100067639189650),(264,4722911482202137485337),(269,3539072),(272,3440768),(277,3408000),(278,134702792351920),(279,136901748514989),(280,3506304),(289,3473536),(293,576493191252230170),(298,70370824765462),(301,1504253408134668358),(305,1734183115005848895502),(306,70375254458448),(309,1139513522478481561),(310,2039977),(313,576519583088295974),(320,68727597662268),(324,4722848401019082522671),(327,4722830383871055749134),(329,106394622395774244099989596),(331,1000293334364073782189368819741),(332,819741997224288271),(337,2066283061724846432270),(338,1139540460647653546),(341,576529478290440221),(344,1932092624492609558),(353,123314123386405014953541657),(354,1288061931101593614),(357,2351232),(359,4722848400468722704410),(361,136347495751779),(362,1288055334031802385),(364,1121521666105204940),(366,12027664488512367419398),(367,12027736546106405347334),(368,70376529477682),(369,136901815607472),(370,117570471175457090184601610),(373,11437526291494759424041),(375,2973824),(377,626472620216036572669939187885),(381,6288294709540321106910483858055195),(384,851282596503937190),(388,1116992771535577142),(389,1486230763086635018),(390,14161502355),(410,711647911263723535),(412,86871082655759),(414,139104060407965),(419,136905573990553),(431,1522263958689046546),(438,122406174417886809864421391),(441,1026919682631098536),(443,12617969311018801094687),(446,123615100291544634567647238),(447,1139547061005811892),(454,138555176976585),(475,1026940026482163865),(477,3481903),(480,9335169510015715664027),(481,6936818044912748880044),(485,102816485294234),(486,100067572031634),(488,123314123386407213708361757),(491,136351925076011),(499,100949106403997718168330257),(503,3247018808625449869326),(509,93698687838172068329078806),(512,1026919682966642856),(513,1666400588180938805),(516,247614002861602096447494873094),(519,13208350699117684908079),(520,120960642089164),(524,819754099772031030),(528,139100771729578),(529,1621353597059530792),(530,1621361843598065704),(542,136901815623856),(544,2170465435547780508135207559380998),(547,138554371711148),(548,87421509361679),(552,8322482282),(562,1288077325875011598),(566,837756396002205711),(569,138554908500148),(580,38690090808156164995727385),(585,9150422813660022513722),(600,9298275989428407902297),(611,14351864145614343323654),(612,846779546699481258),(613,14499438098204019736582),(615,14315123789751604543522),(616,14942159955973048975366),(617,15089733908562725388294),(618,15089887040847405711394),(619,3449191),(623,3547451),(628,3350805),(630,3449113),(631,3514649),(634,6789212565475876470904),(635,3547421),(636,3383583),(642,14499591230488700059682),(643,14647165183078376472610),(648,139104865714381),(654,3547439),(657,1139547609419415733),(659,3383607),(661,31131869222130632009891854),(664,3547447),(666,3350841),(675,3187015),(677,14647165200672710262850),(679,14942313105852063088706),(681,15052993570294320398402),(684,136904768684185),(688,3481935),(689,3514703),(691,3187027),(694,3383639),(696,3449175),(698,3514711),(700,1116991675178483832),(704,80273610948714),(716,139104597016753),(717,3481963),(722,100062739587126),(723,1026919683100868776),(724,13355929156955920621615),(741,14094123146),(746,16913465473),(750,810745250310135838),(793,136901480038566),(805,139100771778736),(806,1950085030084952078),(824,11811659833),(825,1135006073687965820),(826,10671095836),(831,136353804386393),(834,1396148323836420134),(895,102816686686381),(902,837770698043064486),(904,2089335797133173826439968242941962),(905,2941231),(909,2973999),(912,3481959),(915,3547423),(916,11142297321521979711530),(920,11142315338119512449038),(921,968374535870169230),(924,46),(925,1121523864993988761),(927,4464503924087350042638),(928,3514721),(929,3449143),(930,3416379),(931,2580767),(934,16980418780),(935,1612347497450889254),(936,139100503318704),(939,139103523545288),(940,1134986279256858705),(941,3416445),(942,3514655),(943,1121530462063755417),(944,139100771729562),(945,16980418748),(946,139100771664026),(947,86868331618334),(948,2580791),(949,1414163272303042586),(951,136350046101534),(952,136351656714294),(954,6913024096),(955,16644055142),(958,837756402579324955),(960,16711983288),(963,103366375415984),(964,3449203),(965,98967590600810),(966,101717107900462),(968,1026938926702100680),(972,102816753819802),(973,16926990841658739207225358),(974,102815948423322),(977,1135043456143368222),(978,3416435),(979,15369437304),(980,11142315338119445266446),(981,1116980125205209143),(985,102816216858783),(987,1396148323836420118),(991,9298280537012527620276),(992,12617965737),(998,8412526040113757872262),(999,13208332681418425950255),(1000,123615100178952994481725446),(1003,1139540460714762419),(1004,12550865069),(1008,139100838338653),(1012,3416427),(1015,139104597278907),(1021,139100771664031),(1022,100060793004071),(1023,102816283967647),(1026,684599925757370391),(1037,6715263390866586460175),(1042,14765670604),(1043,103366643826847),(1052,118761685926088),(1054,13318846477486608433158),(1055,891425031574011810672575840326),(1059,11437373169657520209951),(1061,102816283861146),(1064,1139547061006074068),(1066,139104127516882)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2513404,get4 s2513404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2513404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15614280550505 0x1961cf83a10aa5 0x4ea060c01f0d41 0xf6401f41138596) (w 0xac4118418b8986 0xbbc21a41ab85ae 0x76e28e821a8377 0x74e0e984b3088d)) (q (w 0x92a141c0f30ba9 0x94c2f8424b83fe 0x1d1c06b429f8bae 0xb0421786c081af) (w 0xc342e542b1857a 0xdfa08cc0090232 0x1dd437442bd854a 0x10a43ec85a68583))) (q (q (w 0x8fc3c082070f7e 0x13140034207803e 0x96402785790f1a 0xe40c7423f84ba) (w 0x1bac03981088073 0x1aa20c7c6a90bd2 0xb1e1eb801b098a 0xb2e087801f0281)) (q (w 0x7da177c4c30c91 0x4fc32440d781ae 0x2a09fc0610be6 0x13142f842f58baa) (w 0xb2c00342f78bd2 0x92217cc7390d92 0x81e1308633040e 0xac096810b0f99)))) (q (q (q (w 0x9843c08207045e 0x20941bc84108057 0x1e44412422f8a22 0x6f217ec7570a22) (w 0xf842884305879a 0x8fe130823e861b 0x25a155c4c30555 0xafc0534097857e)) (q (w 0xa9e15382f2814f 0xca044c12d0111 0x5cc1534033880a 0x2261308088825b) (w 0x16a0b9c71b03c1 0x10dc05a847908f6 0x104416084b506ce 0x1ba416b86eb045e))) (q (q (w 0x13142ea830d0dae 0x2d63e0804e80b7 0x16a117c445095e 0x16e00582f906ae) (w 0x5e412c808d0f0d 0x12ec25c8855045e 0x112c0cf830282f3 0x10ac428838f0722)) (q (w 0xbf41b0800d0602 0x1d34186882500b6 0xab402782b30542 0x2c26281790552) (w 0x5cc2d4400d85ea 0x1acc38683fd02f6 0x1c0c21b8445047e 0x2c35987070036))))) (q (q (q (q (w 0xbd43a88689013e 0x1b8433f803880b7 0x18c02681150e66 0xf3c1f083e302aa) (w 0xab405e84bb04be 0x1bec344870302da 0x1bb417c85f10696 0xe602d82f50ea2)) (q (w 0x4a403681011079 0x1d1426b856304f2 0x80c28a85170a36 0x5ec315810903c2) (w 0x1c3414582af07fa 0x8fc2bc82b90322 0x19bc36187510072 0x2c359801b0e06))) (q (q (w 0x1a2404f82f50e0e 0x1bb417c85f10696 0x23421b87d68073 0x14543f483fd0b52) (w 0x7a40f781dd0af2 0xe40f182b5056e 0x6c3448703013e 0xbd4383800b0d66)) (q (w 0x141c29081e68073 0x78410b829102fe 0x1d141dd827904f6 0xb1401784fb09fe) (w 0x191c31580fd00fa 0xe4040814d02a2 0x19bc17c86b30036 0x1a2400587030df2)))) (q (q (q (w 0xbe15081428037 0x1f04017810b0af1 0x6e17a801b0542 0x1fa42d4843703e1) (w 0x1bac0ee851507fa 0x5bc3748271058e 0x1cc0f182a904b2 0xbd43a881f30bd2)) (q (w 0x6c262873905f2 0x42c35440398016 0x6c00584c50072 0xa8401780b48073) (w 0x6c00584c505ea 0xa0c027402f8072 0x6c00584c50072 0xc1c01984168073))) (q (q (w 0x6741fe81010c12 0x158c05b827900e2 0x1d1427684d70eba 0x145428b851b048e) (w 0x1cc0c781e103ea 0x5740d385e902f6 0x10ac229834505fe 0x74c31183df0eae)) (q (w 0x1f040f7828b055e 0xb1c375803904ba 0x198439c802f0d52 0x131437486bb0dce) (w 0x6c006800b05ea 0x1cc4345400b85f2 0x1d8c0f2400d83c6 0x4cc122401b8542)))))) (q (q (q (q (q (w 0x98423b87a709ea 0x35c311402f8016 0x7d405b81510c7a 0x9843198249029a) (w 0x2c10386a90016 0xae015800a8067 0x1cc324814d0be5 0x22421e403980fa)) (q (w 0x130c003404d8016 0x2c130808c800f 0x1ba4160841680b7 0x16c1208131083a) (w 0x1cc0ef851709ae 0x78c0bd82f90bd2 0x7a40f7802f03e6 0x1c12031c00b009a))) (q (q (w 0x904098841d0e9e 0x145c26b870900b6 0xbc003803903be 0x2c00f81e903de) (w 0x18c17c817b03c6 0xf9c371402f809a 0x17cc28d80e70ac6 0x7cc0068705027e)) (q (w 0xc0415c803903c6 0x98412480b705f2 0x7c00387090d6a 0x1e017802b0016) (w 0x1ba439880db03b5 0x98418082b903c6 0xac354863303ea 0x1bbc01985e900e6)))) (q (q (q (w 0x1c017800b003e 0x1ce400386eb05f2 0x99400a81cc800f 0x360f685a68017) (w 0xfa00ac2ef0c79 0xb5c0b1402b8696 0xce10e8296805f 0x5ac0b283490249)) (q (w 0xb7c2a384e4809b 0xdbc10c80350166 0x26427680ef01e2 0xe9c09e873f09fa) (w 0x4c27680f0806b 0xa8c09e803509fa 0x4e12983a7017e 0xd60cc8193082d))) (q (q (w 0x16e35883fd0d5d 0x1092031c5a50d39 0x158c0d0406d8b2a 0x22628981b680e3) (w 0x1142046c34b04c9 0x212a04fc4c50986 0x2fc01440b3821a 0x2e605c82c2816b)) (q (w 0x21e078808702c9 0x152c0fe835b08b5 0x6542ce859f098e 0x640e48197040a) (w 0x78404d82e9008e 0x1c8410d851d0e9e 0xc6411587a50486 0x75a05ec3fd0376))))) (q (q (q (q (w 0x7c30940d78362 0x130c30a80db898a 0x3dc0a281dc81cf 0x1822085c2d500de) (w 0x240de40e781ce 0x3cc1508054821b 0x6a43a183fa822b 0x61409e826309fa)) (q (w 0x19fc06d8264824b 0xd2c30240db803e 0x1040a685d701b6 0xd2c34840db800e) (w 0x1dc42f08265000e 0x7c33f80db018a 0x1c020814d004e 0x10440286948083))) (q (q (w 0x1b22020c007004e 0x14bc2ba819b05ae 0x1a5430482530476 0x1ce437680e50dd2) (w 0x1c013801f0cfe 0xf440b540c58082 0x38c29787d10e82 0x1e430f841f0476)) (q (w 0x4940a8848904a6 0x1b4c35b86590d96 0x1ff42f2810f0d9e 0x19fc39c82a10c72) (w 0x1040038027003e 0x21c0ef40db818a 0x14bc1dd84ef0e82 0xc4129823b0a5a)))) (q (q (q (w 0x21e0c281250ede 0x1d04078808502c9 0x94c11d852f09de 0x21c037876f0062) (w 0x4c1f74085830a 0x214321870300de 0x36c0408155023a 0x19fc39c80f30542)) (q (w 0x1040038027003e 0x1ddc0d24013818a 0xc2040c7390c86 0x14c405a823b04a6) (w 0xb5c0cd85770e4e 0x3cc0098081030a 0x9c00f867f0e72 0xa7a009c041000e))) (q (q (w 0x14c42b0823b07ce 0xb5c0cd85770ae6 0x94c3694031830a 0x121c1e780c88103) (w 0x16e408786d302d6 0x8ec29785270e82 0x1ce40c280310102 0x1c013801f0cfe)) (q (w 0x4c0a680c50082 0x17b404686ce8103 0x4c0a680810eee 0x4e062801f0cfe) (w 0x1040a680310c09 0x1ce4009860f018a 0x1c013801f0cfe 0x17dc06f81248063))))))) (q (q (q (q (q (q (w 0xa84009860f0062 0x1a42009c0410e72 0x104013867f0356 0x4c34d801f0ee2) (w 0x9fc1524013800e 0x7bc226801b00aa 0x9ac018c64b0542 0x1d92009c01301e6)) (q (w 0x4e079801300b2 0x1baa020c01f058d 0x130c0304059813e 0x1640d880410d52) (w 0x8040fc84408083 0x8ec11c817d0306 0x13c261867280c3 0x1ba42618704809f))) (q (q (w 0x1b1426186ba8103 0xa8415e4085803e 0x21436184c10d8a 0x1fa40d482b1086e) (w 0x130c372408789f6 0x854282409f8dfa 0x4a411e80c58b22 0x1ba416080e5006a)) (q (w 0x6b40ac800700c2 0x11dc26b874300b2 0x4a2064c01f013e 0xff411e8199018a) (w 0x1843828185081e 0x11dc02c81ad02b2 0x130c062c01f013e 0x32626b87430192)))) (q (q (q (w 0x71c12687d90061 0x1754210876503ea 0x4f427e80870192 0xc602081a900de) (w 0x93432581f305ed 0x4e427e87430472 0x1d9400f81f501ee 0x61404040878842)) (q (w 0x36e26185e88193 0xa6c15c80c503e6 0x31626b8743010a 0x14840f380ab0281) (w 0x31402781910a0e 0x32411d823d042a 0x1640d681590fb2 0xc4043809f0baa))) (q (q (w 0x2ae3a181a90082 0x1d0c055824d00c1 0x1754042809f00b2 0x6a40208031010e) (w 0x2ae06d85f280c3 0x502062c29b009d 0x21c03084fd0052 0xa60d480410062)) (q (w 0x1a543b884c30181 0x11740074031800e 0x107438283970732 0x9bc39d83bd0ebe) (w 0x202030c5d50c2a 0xe5c1cc845d001e 0x1cec1de875f083a 0x184261860904de))))) (q (q (q (q (w 0x9401e400f8baa 0xedc1ca80f50046 0x89c097844302aa 0x6c00683c1054a) (w 0x1f6432581ef03e6 0x1d8c00f87650842 0x3c15084c90542 0x9c05f80b7026a)) (q (w 0x1640188029019e 0x3602080070352 0x1040d487fb0ba9 0xae2011c00d0ede) (w 0x96003827d0992 0x9b41e5879d009d 0x7c02081a9004a 0xa7406240258046))) (q (q (w 0x5401287fe8053 0x1040068023003e 0x1ecc02040258352 0x8c00f80150352) (w 0x103a006c025001a 0x1a82011c7290e26 0x9600386950986 0x20401281690045)) (q (w 0x175402782690452 0xc60f481ef03c6 0x8a400680590b32 0x164018801f0222) (w 0xc60f781e9001a 0x1c106812d0785 0xc415c801f0446 0x10603e8140807b)))) (q (q (q (w 0x502030c0250546 0x534055808780e6 0x9bc0738061002a 0xc415c824d0baa) (w 0x1e6a030c03d03ea 0x93401280610192 0xc40fa800d0572 0xa841064031807a)) (q (w 0xc401ec225000e 0x106020801480c3 0x131435940c180c2 0x130c35a40c58d52) (w 0x3c01340c98d52 0x2dc05f80cf001f 0x3400380810a56 0x54012805903ea))) (q (q (w 0x8f2030c0c100c2 0x9d43b481090892 0x1c10580c90146 0x306012828b03ea) (w 0x614060826d0051 0xf42ea80250102 0x34018805900c2 0xf613685d48063)) (q (w 0x2ac0ff80870211 0x6141458059029a 0xf401480c9004a 0x209c06440298102) (w 0x125422e8021007b 0x20402c83fd0062 0x175413482b903c6 0x18600680250052)))))) (q (q (q (q (q (w 0x204030841d0045 0x3413482b903c6 0xa401285d500b2 0x934008803c8047) (w 0x2040f482b9010a 0x164018826d009e 0x175423b8025013e 0x98a008c0230052)) (q (w 0x3404081850082 0x5401280e7017e 0x2dc00740238022 0x146c3ae826308ca) (w 0x8c076804103c2 0x4400a8081030a 0x340038059004a 0xab41548110801f))) (q (q (w 0x5bc00f837e8023 0x1dbc0a682f6802b 0x424011c07d00e6 0x1c3b8818503fe) (w 0xa84062828b0eee 0x7c1658059002a 0x1c6c2184015801e 0x1ddc0c283fd03c2)) (q (w 0x5421b8023004b 0x1dc402c82cb001a 0x56003800f003e 0x3400380250ee1) (w 0x96007801f00b2 0x117402a80210189 0xc43bb83fd096e 0x78c003877100b2)))) (q (q (q (w 0x9421b81e9001a 0x5400882cb0046 0x442006c00f003e 0x4407984b7045a) (w 0x9421b800d003e 0x3c00f80150046 0x7ec13b400d8596 0x3439c400f851a)) (q (w 0x3403e8112801b 0x5600682308023 0x8608d80730ff9 0x1b3c011c09d0935) (w 0x135c1a684090042 0xe741d583b1074a 0x1b2c15582210316 0x342f2806b0c0a))) (q (q (w 0x9a4003861f0daa 0xce40a5801f0292 0x8401185ec804b 0x62c1ce84d70666) (w 0xe42ec82ab0442 0x9a4003802500e6 0x3419c801f0292 0x8c05686c88047)) (q (w 0x1f840e6402383e6 0x9600683b30422 0x120a014c00d02d5 0x342424031801a) (w 0xf600684aa8073 0x632020c00d094d 0x34254404f801a 0x16600681c480ab))))) (q (q (q (q (w 0x822030c00d0399 0x34047406b801a 0x216006821a8103 0x8aa043c00d0441) (w 0x34121408f801a 0x27e0068254813b 0x9ca055c00d04c9 0x3403d40ad801a)) (q (w 0xfe006803e80f7 0x26a060c00d0511 0x34147409b801a 0x32600681ca818b) (w 0xa4a06dc00d0349 0x3404540df801a 0x38e00681d48117 0x92a070c00d01c1))) (q (q (w 0x340d540e7801a 0x3d600681ba81e3 0xb82005c00d0015 0x341674109801a) (w 0x4460068210821f 0xaa026c00d0099 0x34046402b801a 0x2f600680bc811b)) (q (w 0x1aa006c00d01ad 0xff40df40d783fe 0x2b43574113813a 0x1d9c2d4411b8d62) (w 0x1a3208ec6430c8a 0x49635886af081e 0xae2087c1ff021d 0x1c06c41298446)))) (q (q (q (w 0x1ce406086f6825b 0x1a643b181ff0516 0x5d4003801b0d5a 0x1ea00dc17102ee) (w 0x28441c83fd06ae 0xb2422f81d9073a 0x19c37b801b0ce6 0x11dc0bb817102ea)) (q (w 0x114c0f180c48037 0xb242f5835500e6 0x1a64206840b059a 0x5d40b88067000e) (w 0x54c039c68302ee 0x3740a6864080f7 0x1cc0c2824d0476 0x5d403380850a62))) (q (q (w 0x1a64341817702e2 0x6a033c07b000e 0x183403387a704a6 0x1b34003869900f6) (w 0x19e0c280ac8037 0x1c001814f01d5 0x214010864c80e7 0x6c16840218136)) (q (w 0x28600d82d880f7 0x56a06ec01b06e5 0x6c20040eb8036 0x6c4072809a8037) (w 0x1c37581e30e72 0xa34093412f8d52 0x40407f80c1098e 0x5f40c1810f03fe)))))))) (q (q (q (q (q (q (q (w 0x1a5437286bb0cc2 0x30207fc739000e 0x3fc0ff86850ce2 0x21c3a187390dd6) (w 0x4bc33a80070d2a 0x19c33c40ff8d52 0x19e15d86bf0d82 0x19e03380070d1d)) (q (w 0xb92093c3b300c1 0x4be03380110092 0x107c20a82e70061 0x4c603384408063) (w 0x134a099c06709a1 0x19c2a7413980ce 0x4fe03384c6827b 0xdf20a0c0670995))) (q (q (w 0x19c388414380ce 0x55603387d0828b 0xb920adc06706d9 0x19c1e8415d80ce) (w 0x41e033810682c7 0x192064c0670191 0x19c026406580ce 0x60338000809b)) (q (w 0x2e205ec0670179 0x19c00640b980ce 0x260048072801b 0x272033c0cf013d) (w 0x133a039c74f0e42 0x1c400a4165827e 0x504068407185ae 0x35e12980d681a3)))) (q (q (q (w 0x155a0adc15b02cd 0x2dc11d41418282 0x1ae0fa806a82d3 0x154145844f0571) (w 0x170c22e870907b2 0x68c00d416b8102 0x148c150864b00ae 0x1c0a7862902d6)) (q (w 0xef42ac826f0ebe 0x160400486288037 0xb405b80d303ee 0x7fc0848357072e) (w 0x543ae801b0d62 0xef4137875f08ba 0x52c32280070d3a 0x144c17581b48013))) (q (q (w 0xa440ae8133099e 0x39c045800f008a 0xb1407e80cb018e 0x18a2007c1ff01d2) (w 0xea4064401b829e 0xaac0c583d9075e 0x2042e186f508be 0xb638387090036)) (q (w 0x74413580eb0571 0xa84003837f00ae 0x17bc0858738808b 0x99c15c815303c6) (w 0x3c35882a1008a 0x1bd4335814f0c52 0x52c32280070d3a 0x137c29887270a3a))))) (q (q (q (q (w 0x240168707010a 0x3e0a985ee8013 0x191400480670dbd 0xb6003869d0296) (w 0x191401680fd0035 0x152022c6b10296 0xd340074055843e 0x2943a184f280af)) (q (w 0x17bc02f81890256 0x54c12b84d50e02 0xa2c14d878b0322 0x7e437f82850162) (w 0x1a7437a866b03ea 0x14d427480ed000e 0x8f202fc14f0c52 0x13e42938465002e))) (q (q (w 0xcc02a4067819e 0x211c11e819304ae 0x1a40074033819e 0x1d0c09e8032801f) (w 0x119402784fd00ae 0x19c2e1800f0af6 0x18a407c815500be 0xe7c1d183a1029e)) (q (w 0x1c34e86f50cd6 0x1b7c0a5864501da 0x2402280130e12 0x15629a802d01ee) (w 0x10c1ae80190271 0x15b423283770336 0xa42c1857b0e4e 0x9bc3834029819e)))) (q (q (q (w 0x19ac01483a300aa 0x52c32280070d3a 0xa601680090dbe 0x2436f83a300c1) (w 0x4ac191803c8087 0x7e414280b10516 0x1394299803303ea 0x1194007813f0266)) (q (w 0x1c9c27b85310eb6 0x15c02785830afa 0x3e4030839f00ca 0x10c0a7862901f6) (w 0x1a7437a866b0052 0x52c32280ed000e 0x11400987090dbe 0x3e01680f70012))) (q (q (w 0x1c2400783d90035 0x2600480450026 0x62c1a5814d0bdd 0x19140a4862908a2) (w 0x1a7400a875d016a 0x11dc0048611000e 0x1a72007c7390da2 0x3c383800701ae)) (q (w 0x2ca009c0090c22 0x94c00986b100d6 0x24308800f0e0e 0x4e31480070d3a) (w 0x4c05f81490c89 0x1844003869d0c52 0x6bc13c40138012 0x94358828b0202)))))) (q (q (q (q (q (w 0x1c243a281390fde 0xbb422e83cf02c6 0x38c03082ab011e 0x1bd4335805d0222) (w 0x1c1c1d982530e72 0x2ec0618013001e 0x2430880070d3a 0x3c09387068037)) (q (w 0x1daa014c0090c22 0x1d14077811f0246 0x1edc297852909de 0x1ac41508024805b) (w 0xa41ec8709005a 0x94c1d980130036 0x24308800f0e0e 0x2b2004c0070d3a))) (q (q (w 0x3d2007c0170032 0x1c2009c0490096 0x29c03b813b0096 0x158412d8349005e) (w 0x2ac06687270ae2 0x214043809d00c2 0x78200bc2d701e2 0x133a00cc15902ae)) (q (w 0xed441c401b82ba 0xee41c6402586c2 0x5e03280168053 0xcf2004c0090dd5) (w 0x20c1e4402d87c6 0x1c14016c3e3005a 0x614378877d001a 0x7fc07b82fb02ae)))) (q (q (q (w 0x1d0c0d88135021e 0x1fa4042851d010e 0x1ea2006c739011e 0x1ce409a80070532) (w 0x5c05c80d0805f 0xc2c35080db009a 0x50c30d855b005a 0x3dc07e81050206)) (q (w 0x2042bd864f0d2e 0x6c434d81130632 0x5e003808f0fd2 0x5c016c0110d21) (w 0x3d428e802f030e 0x1ce40d88063010a 0x24003800d0d36 0x1a540068008802f))) (q (q (w 0xb72006c017000e 0x33c06580c70282 0x79c0b1802a802f 0x65c08381390a3e) (w 0x31400981ad025e 0x1a94236801101c2 0x614092811b05d2 0x1abc32986ab026a)) (q (w 0x21c26b86b10d52 0x1a3406380cb00b6 0xae39c8007001a 0x16439c813508d9) (w 0x222006c00d0056 0x31402481c30266 0x31c065813701c2 0x4741fe815e8057))))) (q (q (q (q (w 0x2f43e7402f8c86 0x190c08e83fd030a 0x23c3f4808709ae 0xce0d8862f0c7e) (w 0xf636780a90da5 0x7fc060802f0065 0x23c3f480870f12 0x860f18020805f)) (q (w 0xce00680ff0c79 0x1ce408781210181 0xbc39c404383fe 0xbe004800d0c6e) (w 0x178c35284930119 0xdc046861e808b 0x10c00440378bb2 0x11400a874101be))) (q (q (w 0x5340a4801f006e 0x62a021c02f0296 0x178c30e86a50696 0xf6406f40458d6a) (w 0xde00580370962 0xff4014805308b5 0xa61ce862700fe 0xa540908759007d)) (q (w 0x21426f80e704ea 0x6c439c403f83fe 0x7fc01f80288093 0x12404387890016) (w 0x543a08045006e 0x52c0a681490086 0x260198009005e 0x2341d9801f0d3d)))) (q (q (q (w 0x1784348814b0bfe 0x1a540068635029a 0x1a82005c0070012 0x52430d800b0316) (w 0x5342f086910696 0x2434a800d0c6a 0x9403d4009800e 0x1092005c0a1071a)) (q (w 0x9c4004400d8076 0x9614d8008803f 0x22014c1170011 0xa1c004402f84fe) (w 0xee14280088067 0x2201fc29d0011 0x4b400440438372 0x1263b28008808b))) (q (q (w 0x22025c7990011 0xa94004404d839e 0x14e08c8008809f 0x2202ac0d90011) (w 0x7c00040578ec2 0x2608a80088003 0x116a00fc01f0055 0x31c048809300c6)) (q (w 0x1a8418484548057 0xb4c381405b80c6 0x5c2c7883e80bb 0x4a4107405f82ba) (w 0x7c09d406181aa 0x434107401f80b2 0x15e024805701e6 0x543ae8019003d))))))) (q (q (q (q (q (q (w 0x8da00fc09d0776 0x59a032c1f9049e 0x103c0998181080a 0x32c0d981ad07fa) (w 0x64070801f0056 0x27439083bb00b2 0x1d0c0c280650f12 0x19640ad4067810e)) (q (w 0x4c4089809b0392 0x1b2c1fe82010302 0x1e403e86d1007a 0x274390806500ce) (w 0x61404387890e86 0x4e40f5403d8e72 0xac06581970366 0x1e2402c80c501c2))) (q (q (w 0x1c840c28417010e 0x1f43694067813a 0x19bc02e870700ce 0xd7a01ec739007a) (w 0xbc4211858f0ace 0x76401c810906d2 0x16e40be8233046a 0xe202ec45f0102)) (q (w 0x7840988251032e 0x32c02e806503be 0x1d7402c84650056 0xeec04085b9002a) (w 0x21c3c48743013a 0xe622f87010de2 0xe402ec07d0d9d 0x1ce401e87030e0a)))) (q (q (q (w 0x10ec02381648073 0x38408980f5001e 0x4c416d8638801f 0x115c0328201001e) (w 0x1d9c0c281810f9e 0x1e8c32386450c92 0xe4317863f0c86 0x1e243a1809d0e42)) (q (w 0x25a01cc739010e 0x85c14080410642 0x2b2000c0990002 0x4c0008187003a) (w 0x543ae80590276 0x21c3c484570b86 0x16e404e87210062 0xc2434e82990102))) (q (q (w 0x16c35080630d3e 0x193c34b869b0c6a 0x1ce404387890072 0xff4033400180ae) (w 0x2741dd8019003e 0xd4098800e8033 0x8ec11e8095042a 0x2b4174805f013e)) (q (w 0x1b2c32c83fd081e 0x1f403a86d10daa 0x11dc0c2801900f2 0x21c3a1809d0e42) (w 0x11cc1a3400f8e72 0x9c30783bd072e 0x16423280b7017e 0x17400780150eba))))) (q (q (q (q (w 0x32007c739001e 0x3140708197035a 0x114c1a8800a801b 0xcdc013842f086e) (w 0xce431c80af0bba 0x10741748403001a 0x19243b3840f0f9e 0x18bc31f86430c8a)) (q (w 0x1c842cd8789001e 0x15c39c809d010e 0xea005c00108ee 0x115c0fa800f807e) (w 0x1a5c0e0814508ce 0x1b200cc0870f12 0x7417481970272 0x76056807303be))) (q (q (w 0x7400c826d0831 0x16409d802b0026 0x1d74350864f08ee 0x1e2404e83bb002a) (w 0x1a74031869b010e 0x400586350532 0x5a000c73900ae 0x61404d400b85d2)) (q (w 0x2741dd81dc8027 0x7cc40d81dc802f 0x7601282e28033 0x6415c401f83c6) (w 0x94019804b0352 0x6604e83bb0c6a 0x96012804b0571 0x5f400d402783c6)))) (q (q (q (w 0x77c02c81ad0366 0x6e04e83bb002e 0x92015c1f30039 0x6c03785ed03e6) (w 0x9c37886670426 0x1ce400086430e02 0x31401583388037 0xe439c801b0002)) (q (w 0x7e0008039003e 0x9c00981a90091 0x1ce4000801b003e 0x4c01380188027) (w 0x183a000c0010e72 0x2fc16a85ed02a6 0x1ce400a875d013e 0x2c056401381ee))) (q (q (w 0x6143688659081e 0x4404e87210026 0x1d7409d8075013e 0x1ce400080f7002a) (w 0x115c10081308017 0x384006845f0302 0xba404387890806 0x1c842078185015a)) (q (w 0x62c30b400d813a 0xcd4199863d02a2 0xb6c31f862f001a 0x18e439c8185015a) (w 0x190c32286490ece 0x1134027400b8016 0x28c017820f00c2 0x2e000800b0012)))))) (q (q (q (w 0x3dc005802d0c69 0x372000c7390002 0x78c00e8061001e 0x14c02281a9002e) (w 0x600380008017 0x152006c16100a9 0x82007c04d060a 0x12403081a9029a)) (q (w 0x1c00087390012 0x374011801c8013 0x114005800d0086 0x2e13680070e72) (w 0x1a5407287ab02d1 0x340288037028e 0x1d0400080450292 0x1c0428531002a))) (q (w 0x240a6800b0e72 0x2602980010296 0x240018005001d 0x8029000e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h57 h59 h61 h80 h87 h95 h96 h97 h109 h111 h112 h119 h120 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u56 := (R u120 Z2859 120)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2840 119) 120) 127)
  have good : Claims4 f s2513404 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u57 Z1251 57),Z2541,Z3924⟩,⟨Z353,(R Z1494 u95 95),Z3089,(R Z4026 u87 87)⟩,⟨Z626,(R u98 Z1839 98),Z3465,(R (R Z4153 u115 115) u117 117)⟩,⟨Z926,Z2170,Z3763,Z926⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1306 18),Z2656,Z3950⟩,⟨(R u65 Z447 65),(R u96 Z1530 96),Z3194,Z4049⟩,⟨Z681,(R u34 Z1922 34),Z3547,Z681⟩,⟨(R u82 Z1000 82),Z2228,Z3816,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1381,(R Z2779 u56 56),Z3974⟩,⟨Z519,(R u34 (R u1 Z1669 1) 34),(R u63 Z3265 63),(R Z4093 u117 117)⟩,⟨(R u80 Z751 80),(R Z1983 u55 55),Z3596,(R u80 Z751 80)⟩,⟨Z1076,(R u109 Z2309 109),Z3868,Z1076⟩⟩,⟨⟨Z281,(R u96 Z1427 96),(R u57 Z2968 57),(R Z3999 u112 112)⟩,⟨Z554,Z1781,Z3341,Z4122⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z2091 109),Z3684,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u109 Z2363 109),Z3901,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1273,(R u34 (R u18 Z2561 18) 34),(R Z3931 u112 112)⟩,⟨Z402,(R (R Z1499 u95 95) u125 125),(R Z3096 u59 59),(R Z4032 u87 87)⟩,⟨(R u109 Z648 109),Z1868,Z3491,(R Z4161 u117 117)⟩,⟨Z937,(R Z2193 u59 59),Z3786,Z937⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1323 82),(R u120 Z2691 120),(R Z3956 u117 117)⟩,⟨Z459,(R u96 Z1539 96),(R Z3200 u61 61),(R Z4056 u112 112)⟩,⟨(R Z695 u16 16),(R u98 Z1937 98),Z3574,(R Z695 u16 16)⟩,⟨Z1023,Z2235,Z3833,Z1023⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1392 u95 95) u123 123),(R u120 (R u119 Z2886 119) 120),Z3980⟩,⟨Z525,(R u98 Z1737 98),Z3318,(R (R Z4105 u103 103) u112 112)⟩,⟨(R u96 (R u80 Z806 80) 96),Z2016,Z3632,(R u96 (R u80 Z806 80) 96)⟩,⟨(R u18 Z1089 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3880,(R u18 Z1089 18)⟩⟩,⟨⟨Z305,(R u96 Z1433 96),Z2991,(R Z4006 u115 115)⟩,⟨Z558,(R u34 Z1802 34),Z3420,(R (R Z4135 u112 112) u115 115)⟩,⟨(R u82 Z901 82),(R u34 Z2119 34),Z3704,(R u82 Z901 82)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R u63 Z2390 63),(R Z3909 u112 112),(R u120 (R u96 Z1223 96) 120)⟩⟩⟩,⟨⟨⟨Z88,(R Z1286 u121 121),Z2597,(R Z3935 u117 117)⟩,⟨(R u1 Z420 1),Z1508,Z3117,(R Z4038 u103 103)⟩,⟨(R u109 Z657 109),(R (R (R Z1901 u97 97) u103 103) u117 117),Z3505,(R u109 Z657 109)⟩,⟨Z970,Z2211,Z3794,Z970⟩⟩,⟨⟨Z139,Z1341,(R (R Z2722 u55 55) u61 61),Z3962⟩,⟨(R Z483 u2 2),Z1551,Z3222,(R Z4060 u117 117)⟩,⟨(R u80 Z713 80),Z1962,Z3579,(R u80 Z713 80)⟩,⟨Z1038,Z2241,Z3840,Z1038⟩⟩,⟨⟨(R u65 Z232 65),Z1403,(R u120 Z2897 120),Z3984⟩,⟨Z536,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3325,(R (R Z4109 u103 103) u117 117)⟩,⟨(R u96 (R u80 Z817 80) 96),(R u120 Z2053 120),Z3639,(R u96 (R u80 Z817 80) 96)⟩,⟨(R u82 Z1109 82),Z2341,Z3884,(R u82 Z1109 82)⟩⟩,⟨⟨Z309,Z1447,(R Z3013 u121 121),Z4014⟩,⟨(R Z590 u16 16),(R u34 Z1813 34),Z3445,(R Z4141 u115 115)⟩,⟨(R u82 Z909 82),(R u34 Z2135 34),Z3719,(R u82 Z909 82)⟩,⟨(R u120 Z1227 120),(R u63 Z2402 63),Z3916,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1296 18),(R (R Z2619 u55 55) u59 59),(R Z3943 u87 87)⟩,⟨(R u1 Z426 1),(R Z1526 u32 32),(R Z3121 u123 123),Z4043⟩,⟨(R u109 Z663 109),(R u34 Z1911 34),Z3540,(R u109 Z663 109)⟩,⟨(R u18 Z985 18),(R (R Z2221 u111 111) u123 123),Z3805,(R u18 Z985 18)⟩⟩,⟨⟨Z173,(R (R Z1364 u31 31) u59 59),Z2761,(R Z3969 u103 103)⟩,⟨Z513,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z3226 u125 125) u128 128),Z4081⟩,⟨(R (R Z747 u16 16) u31 31),Z1973,Z3591,(R (R Z747 u16 16) u31 31)⟩,⟨Z1057,Z2257,Z3858,Z1057⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1421 96),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3993 u103 103)⟩,⟨Z547,Z1764,Z3333,Z4116⟩,⟨(R u18 (R u1 Z836 1) 18),(R u57 Z2067 57),Z3665,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1141,Z2345,Z3896,Z1141⟩⟩,⟨⟨Z317,(R (R Z1471 u31 31) u61 61),Z3082,(R Z4020 u87 87)⟩,⟨Z619,(R u98 Z1829 98),Z3460,Z4149⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2151 98),Z3756,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u57 Z1239 57),(R Z2460 u16 16),Z3920,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 Z1254 57),(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨Z356,(R (R Z1495 u95 95) u125 125),(R Z3092 u59 59),(R Z4027 u87 87)⟩,⟨Z630,Z1850,Z3467,(R Z4156 u115 115)⟩,⟨Z934,Z2174,Z3764,Z934⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1316 82),(R Z2670 u56 56),(R Z3952 u112 112)⟩,⟨(R u65 Z449 65),Z1532,Z3195,Z4051⟩,⟨Z690,(R u34 Z1924 34),Z3559,Z690⟩,⟨(R u82 Z1009 82),Z2229,Z3817,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1388 u95 95),(R u120 Z2793 120),(R Z3975 u115 115)⟩,⟨Z520,(R u34 (R Z1729 u2 2) 34),(R u63 Z3267 63),Z4099⟩,⟨(R u80 Z752 80),(R Z1984 u55 55),Z3602,(R u80 Z752 80)⟩,⟨(R u18 Z1077 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3873,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z295 u66 66),Z1428,(R u57 Z2969 57),(R Z4000 u112 112)⟩,⟨Z555,(R (R (R Z1795 u97 97) u103 103) u115 115),Z3353,Z4123⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z2103 109),Z3686,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,(R u109 Z2365 109),Z3902,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1282,(R u98 (R u82 Z2583 82) 98),Z3932⟩,⟨(R u1 Z408 1),Z1500,Z3111,(R Z4033 u87 87)⟩,⟨(R u109 Z653 109),(R Z1874 u45 45),Z3493,Z4167⟩,⟨Z938,(R Z2195 u59 59),Z3787,Z938⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1325 82),(R u120 Z2692 120),Z3959⟩,⟨Z460,(R u96 Z1540 96),(R Z3201 u61 61),Z4057⟩,⟨(R Z697 u16 16),(R u98 Z1942 98),Z3575,(R Z697 u16 16)⟩,⟨Z1025,Z2236,Z3835,Z1025⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1393 u95 95) u123 123),(R u120 (R u119 Z2888 119) 120),(R Z3981 u87 87)⟩,⟨Z529,(R u98 Z1739 98),Z3319,(R Z4106 u103 103)⟩,⟨(R u96 (R u80 Z809 80) 96),Z2020,Z3633,(R u96 (R u80 Z809 80) 96)⟩,⟨(R u18 Z1094 18),(R (R u109 Z2327 109) u125 125),Z3881,(R u18 Z1094 18)⟩⟩,⟨⟨Z306,(R u96 Z1437 96),Z3003,(R Z4007 u117 117)⟩,⟨Z559,(R u34 Z1810 34),Z3424,(R (R Z4136 u112 112) u117 117)⟩,⟨(R u82 Z902 82),(R u34 Z2122 34),Z3706,(R u82 Z902 82)⟩,⟨(R u120 Z1224 120),(R u63 Z2392 63),Z3911,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1288,Z2610,Z3938⟩,⟨(R u1 Z421 1),Z1509,(R (R Z3118 u123 123) u128 128),Z4039⟩,⟨Z658,Z1905,Z3524,Z658⟩,⟨(R u18 Z972 18),(R (R Z2217 u111 111) u123 123),Z3799,(R u18 Z972 18)⟩⟩,⟨⟨Z146,Z1349,(R (R Z2724 u55 55) u61 61),(R Z3963 u87 87)⟩,⟨(R Z484 u2 2),(R u96 (R u80 Z1644 80) 96),Z3223,Z4063⟩,⟨Z722,Z1965,Z3581,Z722⟩,⟨Z1039,Z2242,Z3841,Z1039⟩⟩,⟨⟨(R u65 Z233 65),Z1404,(R (R u120 Z2911 120) u128 128),Z3985⟩,⟨Z542,Z1746,Z3327,(R Z4112 u103 103)⟩,⟨(R u96 (R u80 Z820 80) 96),(R u120 Z2056 120),Z3641,(R u96 (R u80 Z820 80) 96)⟩,⟨(R u82 Z1120 82),Z2342,Z3885,(R u82 Z1120 82)⟩⟩,⟨⟨Z310,Z1455,(R Z3015 u121 121),Z4016⟩,⟨(R u80 Z598 80),(R u98 Z1826 98),Z3454,(R Z4142 u115 115)⟩,⟨(R u82 Z910 82),(R u34 Z2137 34),Z3721,(R u82 Z910 82)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z2457 u16 16),Z3917,(R u120 (R u96 Z1228 96) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1297 18),(R (R Z2620 u55 55) u59 59),Z3944⟩,⟨(R u65 Z440 65),(R u96 Z1527 96),(R (R Z3122 u123 123) u128 128),(R Z4044 u115 115)⟩,⟨(R u109 Z664 109),(R u34 Z1916 34),Z3542,(R u109 Z664 109)⟩,⟨(R u82 Z997 82),(R (R Z2222 u111 111) u123 123),Z3806,(R u82 Z997 82)⟩⟩,⟨⟨Z174,(R (R Z1366 u31 31) u59 59),Z2762,Z3970⟩,⟨Z515,(R u34 (R u1 Z1663 1) 34),(R (R Z3227 u125 125) u128 128),(R Z4085 u112 112)⟩,⟨(R (R Z748 u16 16) u31 31),Z1976,Z3593,(R (R Z748 u16 16) u31 31)⟩,⟨(R (R Z1071 u87 87) u117 117),Z2258,Z3860,(R (R Z1071 u87 87) u117 117)⟩⟩,⟨⟨Z247,Z1424,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z3994 u103 103)⟩,⟨Z548,Z1765,Z3335,Z4117⟩,⟨(R u18 (R u1 Z838 1) 18),(R u57 Z2074 57),Z3670,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2348,Z3897,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z318,(R (R Z1473 u31 31) u61 61),Z3083,(R (R Z4022 u87 87) u103 103)⟩,⟨Z620,(R u98 Z1836 98),Z3462,Z4150⟩,⟨Z917,(R u98 Z2154 98),Z3758,Z917⟩,⟨(R u57 Z1242 57),(R Z2461 u16 16),Z3921,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1256,(R u34 (R u18 Z2557 18) 34),(R Z3928 u103 103)⟩,⟨Z360,(R (R Z1496 u95 95) u125 125),(R Z3093 u59 59),(R (R Z4028 u87 87) u115 115)⟩,⟨Z632,Z1852,Z3488,(R Z4157 u115 115)⟩,⟨Z935,Z2185,Z3773,Z935⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1319 82),(R Z2673 u56 56),Z3954⟩,⟨(R u65 Z450 65),Z1533,(R Z3198 u61 61),(R Z4053 u103 103)⟩,⟨(R Z692 u16 16),(R u98 Z1932 98),Z3560,(R Z692 u16 16)⟩,⟨(R u82 Z1011 82),Z2230,Z3823,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1389 u95 95) u123 123),(R u120 Z2794 120),(R Z3976 u117 117)⟩,⟨Z522,(R u98 Z1735 98),(R u63 Z3270 63),Z4101⟩,⟨(R u80 Z755 80),Z2011,Z3613,(R u80 Z755 80)⟩,⟨(R u18 Z1083 18),(R (R u109 Z2324 109) u111 111),Z3874,(R u18 Z1083 18)⟩⟩,⟨⟨Z300,Z1430,(R u57 Z2971 57),Z4003⟩,⟨Z556,Z1799,Z3412,(R Z4133 u112 112)⟩,⟨(R u18 Z891 18),(R (R Z2114 u97 97) u121 121),Z3691,(R u18 Z891 18)⟩,⟨Z1185,(R Z2381 u112 112),(R Z3906 u103 103),Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1283 u121 121),(R u98 (R u82 Z2586 82) 98),Z3933⟩,⟨(R u1 Z411 1),Z1506,Z3112,Z4034⟩,⟨(R u109 Z654 109),(R Z1877 u45 45),Z3495,(R u109 Z654 109)⟩,⟨Z951,(R Z2196 u59 59),Z3789,Z951⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1329 82),(R Z2697 u115 115),Z3960⟩,⟨Z471,(R u96 Z1541 96),Z3220,Z4058⟩,⟨(R u80 Z700 80),(R u98 Z1948 98),Z3577,(R u80 Z700 80)⟩,⟨Z1027,Z2239,Z3837,Z1027⟩⟩,⟨⟨(R u65 Z221 65),Z1394,(R u120 (R u119 Z2889 119) 120),(R Z3982 u87 87)⟩,⟨Z530,(R u98 Z1740 98),Z3321,(R Z4107 u103 103)⟩,⟨(R u96 (R u80 Z811 80) 96),Z2026,Z3635,(R u96 (R u80 Z811 80) 96)⟩,⟨(R u82 Z1103 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3882,(R u82 Z1103 82)⟩⟩,⟨⟨Z307,(R u96 Z1438 96),Z3004,(R Z4008 u117 117)⟩,⟨Z565,(R u34 Z1811 34),Z3434,(R Z4139 u112 112)⟩,⟨(R u82 Z906 82),(R u34 Z2125 34),Z3716,(R u82 Z906 82)⟩,⟨(R u96 Z1225 96),(R u63 Z2399 63),(R Z3912 u115 115),(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1290 18),(R (R Z2615 u55 55) u59 59),Z3939⟩,⟨(R u1 Z423 1),Z1510,(R (R Z3119 u123 123) u128 128),(R Z4041 u112 112)⟩,⟨(R u109 Z659 109),(R u34 Z1906 34),Z3538,(R u109 Z659 109)⟩,⟨(R u18 Z974 18),(R Z2218 u111 111),Z3800,(R u18 Z974 18)⟩⟩,⟨⟨Z159,Z1355,(R (R Z2726 u55 55) u61 61),Z3964⟩,⟨(R Z510 u66 66),(R u96 (R u80 Z1646 80) 96),(R (R Z3224 u125 125) u128 128),Z4064⟩,⟨Z724,Z1969,Z3587,Z724⟩,⟨Z1046,Z2252,Z3847,Z1046⟩⟩,⟨⟨(R u65 Z237 65),Z1410,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3986⟩,⟨Z545,Z1752,Z3328,(R Z4113 u103 103)⟩,⟨(R (R u80 Z825 80) u112 112),(R (R Z2059 u103 103) u112 112),Z3642,(R (R u80 Z825 80) u112 112)⟩,⟨(R u82 Z1121 82),Z2343,Z3886,(R u82 Z1121 82)⟩⟩,⟨⟨Z314,(R (R Z1469 u31 31) u61 61),(R Z3016 u121 121),(R Z4017 u87 87)⟩,⟨Z615,(R u98 Z1827 98),Z3456,(R Z4143 u117 117)⟩,⟨(R u82 Z912 82),(R u98 Z2145 98),Z3722,(R u82 Z912 82)⟩,⟨Z1235,(R Z2458 u16 16),Z3918,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1299 18),Z2647,Z3945⟩,⟨(R u65 Z443 65),(R u96 Z1528 96),Z3177,(R Z4045 u117 117)⟩,⟨Z671,(R u34 Z1917 34),Z3543,Z671⟩,⟨(R u82 Z998 82),Z2223,Z3810,(R u82 Z998 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1367 u31 31) u59 59),Z2763,(R Z3972 u112 112)⟩,⟨Z517,(R u34 (R u1 Z1666 1) 34),(R u63 Z3235 63),Z4088⟩,⟨(R (R Z749 u16 16) u31 31),(R Z1979 u55 55),Z3594,(R (R Z749 u16 16) u31 31)⟩,⟨(R (R Z1072 u87 87) u117 117),Z2259,Z3861,(R (R Z1072 u87 87) u117 117)⟩⟩,⟨⟨Z249,(R u96 Z1425 96),Z2965,Z3995⟩,⟨Z550,Z1768,Z3337,(R Z4118 u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u57 Z2080 57),Z3680,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2349,Z3899,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z320,Z1479,Z3085,(R Z4023 u87 87)⟩,⟨Z621,(R u98 Z1837 98),Z3463,Z4151⟩,⟨Z922,(R u98 Z2157 98),Z3759,Z922⟩,⟨(R u57 Z1245 57),(R u57 Z2499 57),(R Z3922 u87 87),(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1262,(R u34 (R u18 Z2560 18) 34),Z3929⟩,⟨Z372,(R (R Z1497 u95 95) u125 125),(R Z3094 u59 59),(R (R Z4029 u87 87) u117 117)⟩,⟨(R Z643 u45 45),Z1855,Z3489,(R Z4160 u117 117)⟩,⟨Z936,(R Z2191 u59 59),Z3774,Z936⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1322 82),(R u120 Z2690 120),(R Z3955 u115 115)⟩,⟨(R u65 Z452 65),Z1535,(R Z3199 u61 61),Z4054⟩,⟨(R Z694 u16 16),(R u98 Z1936 98),Z3572,(R Z694 u16 16)⟩,⟨Z1021,Z2233,Z3830,Z1021⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1390 u95 95) u123 123),(R Z2804 u117 117),Z3979⟩,⟨Z524,(R u98 Z1736 98),Z3317,(R Z4103 u103 103)⟩,⟨(R (R Z776 u95 95) u111 111),Z2013,Z3620,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1087 18),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3875,(R u18 Z1087 18)⟩⟩,⟨⟨Z303,(R u96 Z1432 96),(R u57 Z2972 57),(R Z4005 u115 115)⟩,⟨Z557,(R u34 Z1801 34),Z3415,(R Z4134 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2117,Z3697,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1208 u32 32) u56 56),(R u63 Z2388 63),Z3907,(R (R Z1208 u32 32) u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1285 u121 121),(R u98 (R u82 Z2587 82) 98),(R Z3934 u115 115)⟩,⟨(R u1 Z417 1),Z1507,Z3113,Z4036⟩,⟨Z656,(R u109 Z1887 109),Z3496,Z656⟩,⟨(R (R Z966 u87 87) u115 115),Z2200,Z3793,(R (R Z966 u87 87) u115 115)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1332 82),(R (R Z2721 u55 55) u61 61),Z3961⟩,⟨Z472,(R u96 Z1542 96),Z3221,(R Z4059 u115 115)⟩,⟨(R u80 Z701 80),Z1959,Z3578,(R u80 Z701 80)⟩,⟨Z1037,Z2240,Z3839,Z1037⟩⟩,⟨⟨(R u65 Z227 65),Z1398,(R u120 (R u119 Z2892 119) 120),Z3983⟩,⟨Z531,(R u98 Z1742 98),Z3323,(R (R Z4108 u103 103) u115 115)⟩,⟨(R u96 (R u80 Z815 80) 96),(R Z2034 u56 56),Z3637,(R u96 (R u80 Z815 80) 96)⟩,⟨(R u82 Z1107 82),Z2329,Z3883,(R u82 Z1107 82)⟩⟩,⟨⟨Z308,(R u96 Z1439 96),Z3010,Z4013⟩,⟨(R Z588 u16 16),(R u34 Z1812 34),Z3437,(R Z4140 u112 112)⟩,⟨(R u82 Z907 82),(R u34 Z2126 34),Z3718,(R u82 Z907 82)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R u63 Z2401 63),(R Z3913 u117 117),(R u120 (R u96 Z1226 96) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1293 18),(R (R Z2616 u55 55) u59 59),Z3940⟩,⟨(R u1 Z424 1),Z1520,(R (R Z3120 u123 123) u128 128),Z4042⟩,⟨(R u109 Z660 109),(R u34 Z1910 34),Z3539,(R u109 Z660 109)⟩,⟨(R u18 Z983 18),(R (R Z2219 u111 111) u123 123),Z3803,(R u18 Z983 18)⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1363 u31 31) u59 59),Z2753,Z3965⟩,⟨Z512,(R u96 (R u80 Z1649 80) 96),(R (R Z3225 u125 125) u128 128),(R Z4079 u103 103)⟩,⟨Z735,Z1971,Z3589,Z735⟩,⟨Z1048,Z2253,Z3854,Z1048⟩⟩,⟨⟨(R u65 Z238 65),(R Z1420 u32 32),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3991⟩,⟨Z546,Z1763,Z3331,(R Z4115 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2064,Z3644,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1126,Z2344,Z3895,Z1126⟩⟩,⟨⟨Z315,(R (R Z1470 u31 31) u61 61),Z3071,(R Z4018 u87 87)⟩,⟨Z618,(R u98 Z1828 98),Z3458,(R Z4144 u117 117)⟩,⟨(R u82 Z914 82),(R u98 Z2148 98),Z3724,(R u82 Z914 82)⟩,⟨Z1236,(R Z2459 u16 16),Z3919,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1303 18),Z2655,(R Z3949 u103 103)⟩,⟨(R u65 Z446 65),(R u96 Z1529 96),Z3192,Z4048⟩,⟨Z678,(R u34 Z1918 34),Z3545,Z678⟩,⟨(R u82 Z999 82),Z2224,Z3813,(R u82 Z999 82)⟩⟩,⟨⟨Z194,Z1370,(R Z2776 u56 56),Z3973⟩,⟨Z518,(R u34 (R u1 Z1668 1) 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4091 u115 115)⟩,⟨(R Z750 u31 31),(R Z1982 u55 55),Z3595,(R Z750 u31 31)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z2275 u112 112),Z3866,(R (R Z1075 u87 87) u117 117)⟩⟩,⟨⟨Z261,(R u96 Z1426 96),(R u57 Z2966 57),Z3996⟩,⟨Z551,Z1769,Z3339,(R Z4119 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2086 u45 45),Z3682,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u109 Z2361 109),(R Z3900 u87 87),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z331,Z1490,Z3088,(R (R Z4025 u87 87) u112 112)⟩,⟨Z624,(R u98 Z1838 98),Z3464,Z4152⟩,⟨Z924,(R u98 Z2160 98),Z3762,Z924⟩,⟨(R u57 Z1248 57),Z2511,Z3923,(R u57 Z1248 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
