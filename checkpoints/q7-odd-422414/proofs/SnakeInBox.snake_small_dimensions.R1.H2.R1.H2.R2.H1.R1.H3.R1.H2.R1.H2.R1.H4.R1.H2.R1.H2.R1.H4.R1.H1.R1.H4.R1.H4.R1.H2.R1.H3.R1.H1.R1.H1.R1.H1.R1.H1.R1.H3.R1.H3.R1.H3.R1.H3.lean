import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2577453 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 100067235512366) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005338443943) (lf 15906480269) (lf 1056863)) (node (node (lf 25840603766799) (lf 13825212494) (lf 25840603766799) (lf 25840603766799)) (lf 16174669969) (lf 2040021) (lf 3440955)) (node (lf 30238247673875) (lf 100617260679318) (lf 1612345848116297798) (lf 3424627)) (node (lf 121508719730843) (lf 1646787) (lf 132507057856721) (lf 10469269532))) (node (node (node (lf 4764917767) (lf 12214362166) (lf 4764917767) (lf 4764917767)) (lf 1515689) (lf 113813011087502) (lf 3449251)) (node (node (lf 96217938927759) (lf 16643981402) (lf 96217938927759) (lf 96217938927759)) (lf 92484965266054652776169490) (lf 1810525) (lf 3342663)) (node (lf 12282159251) (lf 16711622825) (lf 66527500755017) (lf 3359103)) (node (lf 87421510402190) (lf 127007486189767) (lf 16309313715) (lf 136349911810076))) (node (node (node (lf 1138699) (lf 12482986042) (lf 1138699) (lf 1138699)) (lf 129205167055019) (lf 114912858316945) (lf 3473695)) (node (node (lf 9731956873) (lf 16643981413) (lf 9731956873) (lf 9731956873)) (lf 4094074931) (lf 6510338139) (lf 3318163)) (node (lf 17044376608787) (lf 68723570860085) (lf 59930564976683) (lf 13087408144)) (node (lf 319523) (lf 13490512009) (lf 136905641074869) (lf 131951999451166))) (node (node (node (lf 7453250302387237781643) (lf 1876035) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218125) (lf 6241820755) (lf 3440943)) (node (node (lf 14161207443) (lf 136355683172466) (lf 14161207443) (lf 14161207443)) (lf 9002857885867424759956) (lf 106994141370980030466244642) (lf 3211625)) (node (lf 87421711769739) (lf 16980091037) (lf 110016824881924623227781164) (lf 95667712540696)) (node (lf 1876137) (lf 1053954476615417994) (lf 2072811) (lf 786467)))) (node (node (node (node (lf 1597575) (lf 113261375242286) (lf 1597575) (lf 1597575)) (lf 127005338427527) (lf 44535523106831) (lf 8658067553)) (node (node (lf 43432789794827) (lf 128656685744206) (lf 43432789794827) (lf 43432789794827)) (lf 1384593) (lf 2039961) (lf 3178813)) (node (lf 30238650327059) (lf 66524279136281) (lf 128108608643239) (lf 3309941)) (node (lf 990895282651873420) (lf 1745097) (lf 1990771) (lf 102265050841116))) (node (node (node (lf 13355786375) (lf 12214599734) (lf 13355786375) (lf 13355786375)) (lf 1400875) (lf 53331750412361) (lf 3383707)) (node (node (lf 113810124955787) (lf 15435874400) (lf 113810124955787) (lf 113810124955787)) (lf 133602945179827) (lf 53332555816989) (lf 3457359)) (node (lf 12282159239) (lf 33539064422427) (lf 108807456308923179341512744) (lf 3473791)) (node (lf 87421510402190) (lf 13893165191) (lf 2007157) (lf 95668115193886))) (node (node (node (lf 5033287691) (lf 126456320278586) (lf 5033287691) (lf 5033287691)) (lf 8633913990596238000266) (lf 1080978823360118928) (lf 3195173)) (node (node (lf 936828446616682632) (lf 128658296356966) (lf 936828446616682632) (lf 936828446616682632)) (lf 7852236853) (lf 6376087583) (lf 3473761)) (node (lf 32437539397651) (lf 11658617006051033448476) (lf 1630361895557480490) (lf 9664503824)) (node (lf 1368227) (lf 1646729) (lf 9298276040562678857908) (lf 11677319203))) (node (node (node (lf 95118293049483) (lf 15436636262) (lf 95118293049483) (lf 95118293049483)) (lf 166029410254862) (lf 14832804051) (lf 3277107)) (node (lf 7748434236364146507923) (lf 30239992635415) (lf 8929278099347788546210) (lf 3457387)) (node (lf 102815008776339) (lf 1548473) (lf 139104396091565) (lf 113259898847256)) (node (lf 1026919682631073954) (lf 6241787981) (lf 1925307) (lf 1876131)))) (node (node (node (node (lf 1335443) (lf 15369355310) (lf 1335443) (lf 1335443)) (lf 8486322021408760414342) (lf 12322848423588720590862) (lf 3162371)) (node (node (lf 43433863536647) (lf 138552290541646) (lf 43433863536647) (lf 43433863536647)) (lf 1080959579624636560) (lf 51133398278219) (lf 3547567)) (node (lf 87421443301511) (lf 136901614297269) (lf 127558852821158) (lf 3424633)) (node (lf 18144022454295) (lf 1876181) (lf 1666395641519816786) (lf 10469720092))) (node (node (node (lf 11208417415) (lf 128655075131446) (lf 11208417415) (lf 11208417415)) (lf 32438747488267) (lf 62127843434513) (lf 3211535)) (node (node (lf 113811198697607) (lf 16643981408) (lf 113811198697607) (lf 113811198697607)) (lf 133602945163411) (lf 68725987057741) (lf 3277139)) (node (lf 10330428900450345598996) (lf 1414163272302936090) (lf 132506789404873) (lf 85771570872336)) (node (lf 18144022437905) (lf 1646665) (lf 68727329415221) (lf 13087522846))) (node (node (node (lf 80396297311661228071944203) (lf 136351925076026) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 7315234859) (lf 63228026200147) (lf 3162407)) (node (node (lf 3422773267) (lf 138553901154406) (lf 3422773267) (lf 3422773267)) (lf 12148170901) (lf 12987084341976450695200) (lf 3162467)) (node (lf 50029859659795) (lf 12685107357) (lf 1941613) (lf 131951059927056)) (node (lf 434217) (lf 50033081278475) (lf 13872528070710125199416) (lf 12482723875))) (node (node (node (lf 112711552966797) (lf 16107724912) (lf 112711552966797) (lf 112711552966797)) (lf 11745452175) (lf 16443482325) (lf 3408183)) (node (lf 117108525670547) (lf 1396146124410372118) (lf 958565) (lf 3375473)) (node (lf 837756402579759242) (lf 680003) (lf 9298226494919463764140) (lf 15369175064)) (node (lf 56628540153895) (lf 14832738507) (lf 14020102025498824900700) (lf 15704809578)))) (node (node (node (node (lf 1543626759) (lf 133052584837166) (lf 1543626759) (lf 1543626759)) (lf 1384615) (lf 114363102478534) (lf 3260675)) (node (node (lf 87420906365067) (lf 15435874394) (lf 87420906365067) (lf 87420906365067)) (lf 63225878454323) (lf 12765570287955625001034) (lf 3260741)) (node (lf 10268893319) (lf 136901614297257) (lf 1908841) (lf 3375485)) (node (lf 10551960966121102983190) (lf 56630151012359) (lf 16443662563) (lf 126454307012636))) (node (node (node (lf 92919001325703) (lf 138550679928886) (lf 92919001325703) (lf 92919001325703)) (lf 90067113590792198824411146) (lf 53331750363153) (lf 3244315)) (node (node (lf 7600842271574581174410) (lf 15704342629) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 8929061900174174208146) (lf 138553297895628) (lf 3440987)) (node (lf 12416393367) (lf 12550758555) (lf 9150634525732254580904) (lf 95667175669776)) (node (lf 53328528777241) (lf 7047028745) (lf 112434676557187076642734132) (lf 10604027934))) (node (node (node (lf 11476787339) (lf 737347) (lf 11476787339) (lf 11476787339)) (lf 1417387) (lf 16309199059) (lf 3244331)) (node (node (lf 12013707411) (lf 138554169589866) (lf 12013707411) (lf 12013707411)) (lf 16443187381) (lf 1859683) (lf 3408231)) (node (lf 50031738707987) (lf 12685058205) (lf 68726792478797) (lf 85772107743256)) (node (lf 1417379) (lf 99740291233316286277107722) (lf 16712114361) (lf 13825064995))) (node (node (node (lf 17043571204107) (lf 16644595832) (lf 17043571204107) (lf 17043571204107)) (lf 1433773) (lf 1728663) (lf 3522871)) (node (lf 954862087250813074) (lf 100617327796375) (lf 2007269) (lf 3482023)) (node (lf 51131384569883) (lf 1728707) (lf 13577380161132188991568) (lf 133051108442136)) (node (lf 56628540137479) (lf 15906513101) (lf 16980549821) (lf 16241680498))))) (node (node (node (node (node (lf 1138823) (lf 102266258800686) (lf 1138823) (lf 1138823)) (lf 127005875314855) (lf 8707854109071898132620) (lf 25636634718)) (node (node (lf 43432789811215) (lf 13825253454) (lf 43432789811215) (lf 43432789811215)) (lf 1417361) (lf 1745049) (lf 3473723)) (node (lf 17044108140551) (lf 1515577) (lf 1612345848116297766) (lf 3473779)) (node (lf 846763051944411276) (lf 1679555) (lf 16175177937) (lf 10940022812))) (node (node (node (lf 4765048839) (lf 13087719478) (lf 4765048839) (lf 4765048839)) (lf 1384585) (lf 1712209) (lf 3482023)) (node (node (lf 113810124972175) (lf 16912449626) (lf 113810124972175) (lf 113810124972175)) (lf 92487031301390908245950482) (lf 53332555817045) (lf 3244363)) (node (lf 100615985488007) (lf 16711622809) (lf 66527500754985) (lf 3383707)) (node (lf 10671571094) (lf 15503794375) (lf 16309182643) (lf 138548935098396))) (node (node (node (lf 2885787659) (lf 12483035194) (lf 2885787659) (lf 2885787659)) (lf 129204361715851) (lf 132505178595529) (lf 3490079)) (node (node (lf 14026940559) (lf 16644874360) (lf 14026940559) (lf 14026940559)) (lf 7852171315) (lf 6510338127) (lf 3375457)) (node (lf 17044376608779) (lf 33539064438813) (lf 1630362445917470794) (lf 113259361976336)) (node (lf 352291) (lf 1712329) (lf 9298276040563618513108) (lf 133051511095326))) (node (node (node (lf 9887797121270329483274) (lf 1597541) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1433647) (lf 7852433491) (lf 3457327)) (node (node (lf 12013756563) (lf 138554706460786) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 133606435250403) (lf 3342697)) (node (lf 102815008792731) (lf 139100905971869) (lf 132507057873101) (lf 100065759117336)) (node (lf 1482925) (lf 1679437) (lf 2072763) (lf 1335392)))) (node (node (node (node (lf 1204363) (lf 11677679662) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 43435743043599) (lf 8658034801)) (node (node (lf 43433863536651) (lf 131955220676686) (lf 43433863536651) (lf 43433863536651)) (lf 1974441) (lf 16711852185) (lf 3244349)) (node (lf 30238650327047) (lf 11511025036863824265240) (lf 128108608413863) (lf 3342709)) (node (lf 8117414155484147122316) (lf 1876169) (lf 64329148555347) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 12214640694) (lf 10134610055) (lf 10134610055)) (lf 32438747504683) (lf 62127843434569) (lf 3490059)) (node (node (lf 113811198697611) (lf 15704342624) (lf 113811198697611) (lf 113811198697611)) (lf 102816485367955) (lf 68725718605909) (lf 3490127)) (node (lf 6715326495144419672198) (lf 32439015923739) (lf 108807751456828358694338600) (lf 3506559)) (node (lf 18144022470681) (lf 127007486173319) (lf 68727597867123) (lf 100066161770526))) (node (node (node (lf 2885902347) (lf 128655343566906) (lf 2885902347) (lf 2885902347)) (lf 8633913991695749628042) (lf 1080978823360086160) (lf 3227941)) (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (lf 93091568025198314593337364) (lf 6375989279) (lf 3490145)) (node (lf 50029725442067) (lf 11658900734476825231388) (lf 15772442827) (lf 15369109520)) (node (lf 1400995) (lf 1663051) (lf 2039929) (lf 11678277678))) (node (node (node (lf 112710479093899) (lf 15704342595) (lf 112710479093899) (lf 112710479093899)) (lf 166029410222094) (lf 1810645) (lf 3309875)) (node (lf 1220629) (lf 1396146674501828646) (lf 827491) (lf 3244397)) (node (lf 102815008776331) (lf 1540280) (lf 139104127393965) (lf 10201284632)) (node (lf 1368103) (lf 7315628109) (lf 138554707361978) (lf 15435874339)))) (node (node (node (node (lf 1597587) (lf 126455514972206) (lf 1597587) (lf 1597587)) (lf 3825541159) (lf 12322848423038629232654) (lf 3187075)) (node (node (lf 43433863667727) (lf 786522) (lf 43433863667727) (lf 43433863667727)) (lf 1466419) (lf 51133398278171) (lf 3178821)) (node (lf 100615985504407) (lf 12416639145) (lf 1044962122311188646) (lf 3449251)) (node (lf 18144022454287) (lf 1026937276964864194) (lf 1666395641519816754) (lf 10469769244))) (node (node (node (lf 13355901063) (lf 131953610063926) (lf 13355901063) (lf 13355901063)) (lf 58827831894059) (lf 62128917192781) (lf 3244303)) (node (node (lf 113811198828687) (lf 16912449632) (lf 113811198828687) (lf 113811198828687)) (lf 6863008549520194945170) (lf 68725987057693) (lf 3342675)) (node (lf 10330428900450345598984) (lf 1414162721943142426) (lf 136904835915945) (lf 86871082516496)) (node (lf 53328528793625) (lf 5436416071) (lf 68727597867093) (lf 113260301500446))) (node (node (node (lf 9597722763) (lf 138550948364346) (lf 9597722763) (lf 9597722763)) (lf 4094009357) (lf 63228026183699) (lf 3211559)) (node (node (lf 5570256915) (lf 131957099724906) (lf 5570256915) (lf 5570256915)) (lf 16443154611) (lf 106390194929471084095471648) (lf 3309923)) (node (lf 32437673615371) (lf 16980091067) (lf 68727060930667) (lf 133050571571216)) (node (lf 434221) (lf 58829979607051) (lf 1693423836756607032) (lf 12483584058))) (node (node (node (lf 774704907479523466) (lf 16241279043) (lf 774704907479523466) (lf 774704907479523466)) (lf 11745419407) (lf 14832803989) (lf 3424567)) (node (lf 99516339658901) (lf 101717107957927) (lf 1876195) (lf 3408241)) (node (lf 837755303000948874) (lf 811075) (lf 9298240007367613317292) (lf 126454038577176)) (node (lf 30239724199943) (lf 15906480331) (lf 14020102025498824900668) (lf 16107044899)))) (node (node (node (node (lf 2617368583) (lf 136351119769646) (lf 2617368583) (lf 2617368583)) (lf 12416524455) (lf 936862535504150670) (lf 3293443)) (node (node (lf 113809185431691) (lf 15704342618) (lf 113809185431691) (lf 113809185431691)) (lf 32439284424723) (lf 12765570287955625000986) (lf 3293509)) (node (lf 12282175639) (lf 12416622745) (lf 66528037642343) (lf 3391869)) (node (lf 10551960966121102983182) (lf 12027628456416746422278) (lf 16443662515) (lf 128653330300956))) (node (node (node (lf 92919001391241) (lf 12482797626) (lf 92919001391241) (lf 92919001391241)) (lf 90068884478223274941366282) (lf 62128917192721) (lf 3522845)) (node (node (lf 7600842271574581174406) (lf 15705350250) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8929061901273685835922) (lf 121510263619740) (lf 3473755)) (node (lf 12416393365) (lf 846779546229620890) (lf 9150666052578913616040) (lf 100065222246416)) (node (lf 53328528777233) (lf 14027399367) (lf 139104933028083) (lf 15369224222))) (node (node (node (lf 13624270987) (lf 1597530) (lf 13624270987) (lf 13624270987)) (lf 1548461) (lf 14295916691) (lf 3309867)) (node (node (lf 14161191059) (lf 133057014022256) (lf 14161191059) (lf 14161191059)) (lf 12685058197) (lf 63229100089443) (lf 3424615)) (node (lf 50031738707979) (lf 16980091061) (lf 68726792478765) (lf 86871619387416)) (node (lf 1482915) (lf 129206509478091) (lf 16712016057) (lf 13825761358))) (node (node (node (lf 25839664226315) (lf 16912449603) (lf 25839664226315) (lf 25839664226315)) (lf 1433769) (lf 1630359) (lf 3211577)) (node (lf 954862087519248530) (lf 101167352135846) (lf 1892455) (lf 3506545)) (node (lf 85837127663781805736280076) (lf 1859779) (lf 1657395039200706664) (lf 136349643374616)) (node (lf 88859811084653856798556166) (lf 14027432077) (lf 16980484317) (lf 16644333688))))) (node (node (node (node (node (lf 1204359) (lf 11677491246) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 1695823) (lf 8658067577)) (node (node (lf 43433863553039) (lf 15369617486) (lf 43433863553039) (lf 43433863553039)) (lf 1974445) (lf 2040009) (lf 3506491)) (node (lf 30238650343447) (lf 66524279136309) (lf 1612345848116068390) (lf 3539315)) (node (lf 990878240020267148) (lf 1745091) (lf 16175145169) (lf 95667980976156))) (node (node (node (lf 9597689991) (lf 113261912113206) (lf 9597689991) (lf 9597689991)) (lf 1908905) (lf 53331750412365) (lf 3514795)) (node (node (lf 113811198713999) (lf 827488) (lf 113811198713999) (lf 113811198713999)) (lf 102816619602099) (lf 53332555817037) (lf 3342667)) (node (lf 10671546503) (lf 9150418326558640242840) (lf 66528037642313) (lf 3408255)) (node (lf 10671571086) (lf 13490512007) (lf 133605898215603) (lf 10603487262))) (node (node (node (lf 1812062219) (lf 12483076154) (lf 1812062219) (lf 1812062219)) (lf 6862972516324592599178) (lf 114912858284177) (lf 3522847)) (node (node (lf 9731940489) (lf 16912449637) (lf 9731940489) (lf 9731940489)) (lf 4094107701) (lf 6510338079) (lf 3408225)) (node (lf 32437673631771) (lf 68723570860077) (lf 1630362445917470762) (lf 9664413712)) (node (lf 417827) (lf 15638077641) (lf 9150688575524852891828) (lf 136350046027806))) (node (node (node (lf 9887797121271134814221) (lf 1876163) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 25841409253391) (lf 7852499029) (lf 3506479)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (lf 31339772796951) (lf 8634112179769926238370) (lf 3359083)) (node (lf 102814874558611) (lf 139100905906333) (lf 139104127639757) (lf 102264782405656)) (node (lf 1876141) (lf 5436448843) (lf 1990891) (lf 1876003)))) (node (node (node (node (lf 1335435) (lf 11677728814) (lf 1335435) (lf 1335435)) (lf 6715398561535624495238) (lf 12322848423588720623686) (lf 8658034785)) (node (node (lf 25840603750407) (lf 133054732320846) (lf 25840603750407) (lf 25840603750407)) (lf 16174620817) (lf 16711753881) (lf 3309885)) (node (lf 87421443301523) (lf 12416639157) (lf 127008828350631) (lf 3252619)) (node (lf 990895282651824268) (lf 1745101) (lf 64329148424243) (lf 13087506460))) (node (node (node (lf 11208351879) (lf 15369420854) (lf 11208351879) (lf 11208351879)) (lf 58827026571307) (lf 62128917192783) (lf 3244301)) (node (node (lf 96217938911367) (lf 16107044960) (lf 96217938911367) (lf 96217938911367)) (lf 102816619585683) (lf 68725718605853) (lf 3211601)) (node (lf 1253401) (lf 1414163272303001642) (lf 108807751488355205353373736) (lf 3539327)) (node (lf 18144022470673) (lf 15503777927) (lf 66528306159701) (lf 102265185058846))) (node (node (node (lf 5033385995) (lf 131953878499386) (lf 5033385995) (lf 5033385995)) (lf 1417261) (lf 1080978823225868432) (lf 3309861)) (node (node (lf 3422740499) (lf 133056342933606) (lf 3422740499) (lf 3422740499)) (lf 12416622771) (lf 53332555735073) (lf 3514795)) (node (lf 50031738724379) (lf 12685107381) (lf 15772442795) (lf 126453501706256)) (node (lf 1466531) (lf 50033081294923) (lf 66528306077753) (lf 12214255651))) (node (node (node (lf 95118293082253) (lf 15705071722) (lf 95118293082253) (lf 95118293082253)) (lf 1360112928808026126) (lf 2007253) (lf 3424565)) (node (lf 86321931657363) (lf 1396146674501828630) (lf 860261) (lf 3342701)) (node (lf 711654513434574986) (lf 581699) (lf 9298240007368016167084) (lf 10201333784)) (node (lf 30239724216359) (lf 7315496973) (lf 2072701) (lf 15436374118)))) (node (node (node (node (lf 873787397950750854) (lf 128654538260526) (lf 873787397950750854) (lf 873787397950750854)) (lf 7046766631) (lf 114912858267791) (lf 3195139)) (node (node (lf 81605370651179753903570950) (lf 827482) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 32439284441139) (lf 51133398212635) (lf 3195205)) (node (lf 10671562903) (lf 12416639129) (lf 127558852591782) (lf 3187075)) (node (lf 18144022421519) (lf 1630279) (lf 1666395641519685682) (lf 10469810204))) (node (node (node (lf 13356032135) (lf 133053121708086) (lf 13356032135) (lf 13356032135)) (lf 58827026554891) (lf 53331750395921) (lf 3375385)) (node (node (lf 6420178585566483398790) (lf 15435874405) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8929061901273753084066) (lf 139103053717661) (lf 3359067)) (node (lf 10268893333) (lf 12685107379) (lf 136905372803241) (lf 9663963152)) (node (lf 53328528793617) (lf 7047028807) (lf 68727597867061) (lf 10603937822))) (node (node (node (lf 10403029131) (lf 13825065027) (lf 10403029131) (lf 10403029131)) (lf 7315365933) (lf 12470404363979179180050) (lf 3326247)) (node (node (lf 5570453523) (lf 133056611369066) (lf 5570453523) (lf 5570453523)) (lf 12685090997) (lf 12987084341976450596896) (lf 3342691)) (node (lf 50029859659787) (lf 103916399665309) (lf 62129722712141) (lf 136349106503696)) (node (lf 10773348927599370633250) (lf 99739700883462732043010058) (lf 1693423836756508728) (lf 1597475))) (node (node (node (lf 918828891648401546) (lf 16241942642) (lf 918828891648401546) (lf 918828891648401546)) (lf 96218744414351) (lf 16443416725) (lf 3473719)) (node (lf 117108525703317) (lf 101717107957911) (lf 1908965) (lf 3441009)) (node (lf 837756402512576650) (lf 1630403) (lf 1974385) (lf 128653061865496)) (node (lf 56628540203047) (lf 13758980237) (lf 14020102025498824769596) (lf 16107462768)))) (node (node (node (node (lf 4764852231) (lf 138550143057966) (lf 4764852231) (lf 4764852231)) (lf 11342766217) (lf 114363102478478) (lf 3326211)) (node (node (lf 87420906365063) (lf 16107044954) (lf 87420906365063) (lf 87420906365063)) (lf 63225878470707) (lf 12765570287955624935450) (lf 3342661)) (node (lf 100615985488019) (lf 16711622837) (lf 62129454243913) (lf 3416479)) (node (lf 10551960966121102950414) (lf 12027736542807803314182) (lf 134706483585203) (lf 131951865233436))) (node (node (node (lf 900812294115631238) (lf 13087752250) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361732267) (lf 101553901283135817486237712) (lf 3359007)) (node (node (lf 1187857) (lf 16108003440) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 138553297895580) (lf 3490139)) (node (lf 828746454143238280) (lf 1548349) (lf 1925227) (lf 102264245534736)) (node (lf 53328528744465) (lf 1646791) (lf 136905641320629) (lf 126454441230366))) (node (node (node (lf 11476885643) (lf 786499) (lf 11476885643) (lf 11476885643)) (lf 1417357) (lf 16309182611) (lf 3359023)) (node (node (lf 10403111059) (lf 136355548954736) (lf 10403111059) (lf 10403111059)) (lf 16443220149) (lf 106993846205060452603936802) (lf 3457383)) (node (lf 85232590957988797898440714) (lf 12684992669) (lf 68727060930637) (lf 10200834072)) (node (lf 1417385) (lf 113813212455051) (lf 136905574121656) (lf 737315))) (node (node (node (lf 17043571204103) (lf 16913031292) (lf 17043571204103) (lf 17043571204103)) (lf 1433745) (lf 14161600663) (lf 3359035)) (node (lf 1237015) (lf 101167352135830) (lf 57731273482279) (lf 3539313)) (node (lf 103914386186389) (lf 696397) (lf 1657395039200706640) (lf 138548666662936)) (node (lf 88859811120682653817520134) (lf 15906611405) (lf 16980484285) (lf 16912449571))))) (node (node (node (node (node (lf 1335431) (lf 13087653934) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 44535523139599) (lf 8658067569)) (node (node (lf 25840603750411) (lf 126457662455886) (lf 25840603750411) (lf 25840603750411)) (lf 16174653585) (lf 1646745) (lf 3522875)) (node (lf 30238247673863) (lf 66524279136297) (lf 1612345298024710182) (lf 3178869)) (node (lf 990895282651873428) (lf 1679561) (lf 132506990739664) (lf 100066027552796))) (node (node (node (lf 10134560903) (lf 12214550582) (lf 10134560903) (lf 10134560903)) (lf 15637881001) (lf 62127843434573) (lf 3547567)) (node (node (lf 96217938911371) (lf 1876064) (lf 96217938911371) (lf 96217938911371)) (lf 100617462112403) (lf 68725987057755) (lf 3359055)) (node (lf 12282224791) (lf 1531963) (lf 66528037642281) (lf 3441023)) (node (lf 10671538318) (lf 15503843527) (lf 1099011914909499570) (lf 10940039198))) (node (node (node (lf 2885804043) (lf 15369453626) (lf 2885804043) (lf 2885804043)) (lf 8633859947400709554314) (lf 132505178595473) (lf 3178789)) (node (node (lf 14026940553) (lf 16913309820) (lf 14026940553) (lf 14026940553)) (lf 7852204085) (lf 6376087631) (lf 3440993)) (node (lf 50029859676187) (lf 68723570860061) (lf 1630362445917274154) (lf 9664462864)) (node (lf 811043) (lf 1908937) (lf 9298262528114529304756) (lf 138549069316126))) (node (node (node (lf 86321394720907) (lf 15435874371) (lf 86321394720907) (lf 86321394720907)) (lf 166029410254886) (lf 1745107) (lf 3522863)) (node (lf 14161436819) (lf 31339772698647) (lf 8929260084949279064226) (lf 3391851)) (node (lf 102814874558603) (lf 9298010295745849426076) (lf 139104396091597) (lf 13087473688)) (node (lf 1876149) (lf 6241755211) (lf 1990843) (lf 1335397)))) (node (node (node (node (lf 1597579) (lf 11677769774) (lf 1597579) (lf 1597579)) (lf 8486285992611741450374) (lf 12322848423588720623630) (lf 8657969249)) (node (node (lf 43432789794823) (lf 136353267253326) (lf 43432789794823) (lf 43432789794823)) (lf 1974417) (lf 136353670561944) (lf 3350935)) (node (lf 10268893331) (lf 101717107974297) (lf 127558852821190) (lf 3375481)) (node (lf 1302559) (lf 1876173) (lf 63228563054643) (lf 113260167282716))) (node (node (node (lf 13355835527) (lf 126456051843126) (lf 13355835527) (lf 13355835527)) (lf 58827831877675) (lf 53331750412305) (lf 3326221)) (node (node (lf 113810124955783) (lf 16241279072) (lf 113810124955783) (lf 113810124955783)) (lf 133603213631667) (lf 68725987057749) (lf 3162451)) (node (lf 31338296188951) (lf 1414163272303001626) (lf 136905372803303) (lf 83572547584016)) (node (lf 53328528793629) (lf 8486430125394151096454) (lf 66528306159669) (lf 10603749406))) (node (node (node (lf 5033517067) (lf 133053390143546) (lf 5033517067) (lf 5033517067)) (lf 4094009387) (lf 1728595) (lf 3326245)) (node (node (lf 5570224147) (lf 136354877866086) (lf 5570224147) (lf 5570224147)) (lf 12685058227) (lf 12987084341976450695248) (lf 3539297)) (node (lf 32437673615379) (lf 12685107373) (lf 1062978719843958954) (lf 128652524994576)) (node (lf 1859747) (lf 58829979639883) (lf 1693423836756607080) (lf 12215148598))) (node (node (node (lf 112710479126669) (lf 16107044931) (lf 112710479126669) (lf 112710479126669)) (lf 11745452199) (lf 1745045) (lf 3359031)) (node (lf 99516339626131) (lf 1396146674501730326) (lf 893029) (lf 3285391)) (node (lf 837756402579759250) (lf 614467) (lf 8855504637150434525356) (lf 10201374744)) (node (lf 56628003282983) (lf 14027432139) (lf 68727329366109) (lf 15704342563)))) (node (node (node (node (lf 1105927) (lf 131953073193006) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 113813078204559) (lf 3227907)) (node (node (lf 81605370723237347941498886) (lf 1876058) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 63225610018867) (lf 50033349713947) (lf 3227973)) (node (lf 100615582834823) (lf 16711622839) (lf 127008761233574) (lf 3219847)) (node (lf 17044242358287) (lf 56630151028807) (lf 1666395090623021106) (lf 15369207836))) (node (node (node (lf 84122371432583) (lf 136351656640566) (lf 84122371432583) (lf 84122371432583)) (lf 58827831861259) (lf 62128917192777) (lf 3490073)) (node (node (lf 7600842263877932630150) (lf 15436914790) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 8929043885775664726162) (lf 139103053652125) (lf 3391835)) (node (lf 10268893321) (lf 12685107371) (lf 8855486620552901755048) (lf 10939924496)) (node (lf 18143888220177) (lf 7047094345) (lf 112434676543674628493180980) (lf 10603986974))) (node (node (node (lf 10403045515) (lf 13826023502) (lf 10403045515) (lf 10403045515)) (lf 7315234829) (lf 12470512450370236071954) (lf 3162411)) (node (node (lf 10403094675) (lf 136355146301546) (lf 10403094675) (lf 10403094675)) (lf 12416622741) (lf 12987084341976316379168) (lf 3359079)) (node (lf 50031738740763) (lf 103916399599773) (lf 62129722712109) (lf 138548129792016)) (node (lf 1384611) (lf 99740291179273090748661770) (lf 16712114409) (lf 1597603))) (node (node (node (lf 1171471) (lf 16643981379) (lf 1171471) (lf 1171471)) (lf 96218677297294) (lf 1728711) (lf 3506487)) (node (lf 117110136348821) (lf 101717107859607) (lf 1941733) (lf 3457393)) (node (lf 1286173) (lf 1663171) (lf 62129722695761) (lf 131951596797976)) (node (lf 56628003266567) (lf 14832771277) (lf 14020102025498287898684) (lf 16241279011)))) (node (node (node (node (lf 2617434119) (lf 102266795671606) (lf 2617434119) (lf 2617434119)) (lf 15637749927) (lf 114363102445710) (lf 3350935)) (node (node (lf 113809185431687) (lf 16241279066) (lf 113809185431687) (lf 113809185431687)) (lf 63225610002451) (lf 12765570287405265141786) (lf 3211591)) (node (lf 10671546515) (lf 12416524441) (lf 62129454243881) (lf 3539325)) (node (lf 10551960965571011592206) (lf 13893181639) (lf 16309313747) (lf 133051376877596))) (node (node (node (lf 900812294652502150) (lf 113262180548666) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082649227) (lf 132505178595533) (lf 3408159)) (node (node (lf 9731956877) (lf 16242221170) (lf 9731956877) (lf 9731956877)) (lf 3825639475) (lf 138553297830044) (lf 3539291)) (node (lf 1269787) (lf 33539064504349) (lf 59930565173291) (lf 9664225296)) (node (lf 1335331) (lf 15638012103) (lf 139104933028021) (lf 128653464518686))) (node (node (node (lf 13624369291) (lf 1597536) (lf 13624369291) (lf 13624369291)) (lf 1941677) (lf 1089987672217763986) (lf 3408175)) (node (node (lf 12013723795) (lf 138554572243056) (lf 12013723795) (lf 12013723795)) (lf 16443154581) (lf 106994141352965631956762658) (lf 3178857)) (node (lf 87421711769747) (lf 16980091053) (lf 68727060930605) (lf 10939990040)) (node (lf 1482921) (lf 129206509461643) (lf 2072819) (lf 1335386))) (node (node (node (lf 25839664226311) (lf 13825163342) (lf 25839664226311) (lf 25839664226311)) (lf 1974447) (lf 14094483606) (lf 3391803)) (node (lf 17044108140563) (lf 101167352037526) (lf 57731273252903) (lf 3391859)) (node (lf 121506572230805) (lf 11953940565911115726914) (lf 1657395039200673872) (lf 86871887822876)) (node (lf 100617059377319) (lf 14832738445) (lf 1139544861982818492) (lf 16912769148))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x239e21684c30819 0x23a61b683730a01 0x23ae0e081c70a05 0x1072476c3c30725) (w 0x1b5a1ddc4210776 0x1c8c31e46d78e46 0x23be38986608c7b 0x146c45848f18db6)) (q (w 0x110420e48f39152 0x1c4247bc0a511eb 0x55c42148f98e26 0x23f61e1848e91f7) (w 0xe4a271c4e30a1d 0x1c8c32e48ff890e 0x1c4438986c68cbb 0x173a388c4d50d8f))) (q (q (w 0x55c42449018a36 0x18f436149039132 0x180a483c19d120b 0x1c3a314c6290e42) (w 0x1c8c36149098e46 0x243639187209217 0x1354487c6030d86 0x19f6391867c9223)) (q (w 0x10ec3a649138d86 0x10ec39949159196 0x1b0432649178f82 0x24661bf81d50d36) (w 0x141c48dc6230db9 0x247e10d82fc923b 0x180c486c90d0e1d 0x19be484866e9243)))) (q (q (q (w 0x14ea484c30305f9 0xfbc4764923843e 0x1bc2493c41f124b 0xe4a494c7210e46) (w 0x1912495c441088a 0x7d413346458c4e 0x24be32e86f0925b 0x24c644e84a90f39)) (q (w 0x1894499c72b0c05 0x1be432049358c86 0x3f417e49378cc6 0x10ec0de84d49273) (w 0x24f60ab819a9277 0x1ed2493c9270841 0x1eda49fc4c1098a 0x24fe49f88930992))) (q (q (w 0x1eb44a0c23304d1 0xe9c44c49438f52 0x251e09381a8928b 0x17221eec3dd0831) (w 0xd042f9494985b2 0x15ea4a5c6050b6a 0xe8c107494d8a4e 0x10fc1c9494f806a)) (q (w 0x254e49b819a92a3 0x25560d981050339 0x1b124abc2cd0565 0x68a4acc71b0e3a) (w 0x4540d3495b822a 0x257e4ad87a892bb 0x1f1a4b0c0b30349 0x1b34365496386c2))))) (q (q (q (q (w 0x1aa637c86a892cb 0x1b3435549678e52 0x19ca4b4c6650d57 0x2414269496b8c42) (w 0x1ad639186b492db 0x1894342496f8d86 0x25ce38e867e92e3 0x25c435e49758c7e)) (q (w 0x216c3ef801492e3 0x21040b281670fbf 0x25e635a871892ef 0x25ee3ff887d0029) (w 0x25f63f1885f0029 0x1f4e41e87d30029 0xd9a4bfc15f02c2 0x1a724c0c36b04b6))) (q (q (w 0xe9c20c49838c3e 0x1c9e3938602930b 0x120c47f46218c42 0x1f7c054887e91ff) (w 0x26263118662930f 0x262e4be80a91101 0x5be0b8800b02dd 0x225a0b8c7e90029)) (q (w 0x1bf23f4c8a70982 0x524c6c57f0c4e 0x1ca23e7c8230f9e 0x180c331898f8df2) (w 0x4f24c8c26b0cc7 0x199a4c9c3150226 0x265e13589958c4e 0x190a4ccc71d0e35)))) (q (q (q (w 0x2a40d2499b8c4a 0x267e13c81e8933b 0x268646387ff103a 0x190c13586250cc9) (w 0x268413d881c8c4b 0x268e349837e9343 0x1ffe46387ff03d1 0x269618d831f0bc6)) (q (w 0x187e0ea861f0c9d 0x68a327c0a70349 0x26a60b489a7821a 0x1b0a4cfc27b133d) (w 0x734180465d8cba 0x5a43ef49ab8392 0xde423f49ad82d6 0x25cc33849af86ea))) (q (q (w 0x1a9a4d8c2f1065e 0x26ce36186a78e46 0x1c7435b49b58822 0x26e61d3841e936f) (w 0x141a4ddc39f083d 0x1aa432049bd8b1e 0x182430288b08c83 0x1edc30687c4937f)) (q (w 0x182c30788b09383 0x20a430688369387 0x229c4cf880c938b 0x23bc33947e38fc6) (w 0x7240e682fa91df 0x106402d80b4938f 0xb3c17d49c9883e 0x267e4e38207133e)))))) (q (q (q (q (q (w 0x271e40484cb0f51 0x272e1ba837b0a2d 0x524e6c51b0a09 0x524e7c7cb100e) (w 0x3ea4d5c9af1356 0x5fe06b847302fe 0x1f6e42b87db0029 0x1f0c4e8c4db0f7d)) (q (w 0x275626d88aa93a7 0x275e3c981471125 0x2766454860d119d 0x276e13589370339) (w 0x1caa107c1c9041d 0x672321c6430d9a 0x183446e472b926a 0x17724e1c9c3115a))) (q (q (w 0x1bda4eec4f509f2 0x12b444946238c46 0x15ca37bc7931166 0x11322b9c4f707f2) (w 0x1b924efc389071a 0xeac20f46e58e46 0xd1c11983308e47 0x7740f1832493c3)) (q (w 0x1c06389870093c7 0x279641381f51131 0x524f3c70f0ba9 0x107a4f4c125023e) (w 0x13dc2b849eb8846 0x27be47782ea93db 0x224a477c8ef04d9 0x18424f8c881098e)))) (q (q (q (w 0x432389f38e2a 0x8b411a89f583aa 0x27e62d685d293ef 0x20fc3d680a30e79) (w 0x27f62d587c493f7 0x9b24ffc71d0dfd 0x1c7436c4a018466 0x30409e46d98dfe)) (q (w 0x281623780fa9407 0x1f1a503c3c90079 0x184400049fd93fa 0x16ac2ca46118c26) (w 0x282612c82488c27 0x19fc505c71d0cbd 0x2144119881a8cff 0x1304261887e941b))) (q (q (w 0x110c1c949f193e2 0x189e3138686941f 0x6a2343c3090ba5 0x7d42834a1181fa) (w 0x73c27984e69427 0x19f633e871889cf 0x25f250ac0af034d 0x10ec2bf4a17824a)) (q (w 0x286e14e88429433 0x171250ec29d0b2d 0x4c47f4a1f88da 0x1bfe50586fe9443) (w 0x1ba2511c0810e8d 0xa7419746e98df2 0x289611985468df3 0x19c4513c71d0dcd))))) (q (q (q (q (w 0x28a6313832c8ce3 0x1b9a497c92f04d1 0x13044c346e79416 0x27c420280af1316) (w 0x282e0fa82ea930f 0x5a442084c11085 0x28b62a885869457 0x28be45484c11131)) (q (w 0x1aba4f7c1f513dd 0x16ac44846af8e2a 0x2bc05989ce9463 0x28d62a985f69467) (w 0x15f251bc29305f9 0x1c4c36d4a398aa6 0x247e48f820e8db7 0x11fa51dc3a70841))) (q (q (w 0xe4a51ec031006a 0x2cc20e4a3f88d6 0x290e1cf84189483 0x29162c382250a71) (w 0x9da523c3a908fd 0x1ba42a34a498486 0x15ce12f85729497 0x199a526c0b30841)) (q (w 0x247c1804667931a 0x1d9c3af8014923f 0x77c0f182908ebf 0x44f986928ecf) (w 0xb3c1b5469386fe 0x27ce4ab82b3131b 0x293e14a829b13e9 0xc920ebc1d70029)))) (q (q (q (w 0x692192c36b0442 0xd740c64a518132 0x295628c85dc94a7 0x69452bc0dd034d) (w 0x296e12d836a94b3 0x12fa272c4f309c9 0x135225ec4bd071a 0x1b3437d44bf8876)) (q (w 0x29761de847e8df7 0x200452fc0810e75 0x298e48284d094c3 0x1c7431f4a658332) (w 0x180c48685d294cf 0x1342534c5ab121b 0x26dc3924a6b921e 0x29be301849914db))) (q (q (w 0x29c62608609094e 0xf361e683d10d25 0x165a1fec3fd0ae1 0x133a2b8c5490656) (w 0x29ce216840f1366 0xfa53ac5530a85 0x662014c0290782 0x299c35b403f82ae)) (q (w 0xf060ab849d007e 0xff62c3825f07f9 0x24941c983f90a9d 0x179422f43f98786) (w 0x299e48284d48d6f 0x175253bc1450331 0x1d62388c51b0e22 0x11fa53cc72f035a))))))) (q (q (q (q (q (q (w 0x129c24e4a7b874e 0x29fe10c827694fb 0x2a0620f802d1391 0x2a0e02f80570839) (w 0x2a1624d896f09a1 0x190e30186430335 0xf5c30e868f0d49 0x1bec3654a878002)) (q (w 0x147421b85788d97 0xbb431086728df7 0x68604c81a08c43 0x662339c9350331) (w 0x12a45354a6794ce 0x1ea40b087849513 0x1352545c1b30372 0x8641074a8d8852))) (q (q (w 0x2a461b0836a951f 0x180a549c1b30ec1 0x129c5354a958e4a 0x2a661a8836a952f) (w 0x1c6e38d871d0e49 0x1c962f8871d8c06 0x4f234ec69d06fd 0x1c642f94a9b806e)) (q (w 0x180c4c786dc953b 0x1b7640b851b0a02 0x133a4c7c0a90351 0x1cb2390c7211216) (w 0x180c199890b8c4e 0x19e63488678953f 0x1c6e301871b0be5 0xbc2550c347065d)))) (q (q (q (w 0x24844804aa38cf2 0xbf4018820e9243 0x61c3c24aa585f6 0x1ce40da87a8954f) (w 0x24a649486029553 0x16dc34d86c10e11 0xa3c39c4aab86fe 0xbea557c1b5155b)) (q (w 0x38417e4ab18626 0x14cc101851081c3 0x1a5e34b837e9567 0x248e28789230a2d) (w 0x43c549ca930f51 0x201c3e5801513d2 0x27a60ab83328f97 0x127255ac21f0a6d))) (q (q (w 0x46c2474ab782ae 0x1a6c1bf4ab988fe 0xdfc4c186548d37 0x141c10a852c8cab) (w 0x1c84301452d8a02 0x1af636686bc8e43 0x205a485c90b0c05 0x1b7440949839242)) (q (w 0x260e4c188128dbb 0xcba226c0a30899 0x243c269490b9216 0x180c536849a9577) (w 0x2af628c85ce94db 0x69a55fc67d0be9 0x180a560c1a300ae 0x20c0cd496792ce))))) (q (q (q (q (w 0x139e1bd84e69587 0xae2272c1cf09c9 0x72410642b9839a 0x170e27c85c2841b) (w 0x171a2e2c4f90b89 0x73c27445c789f2 0xade0e682b689d3 0x91222fc37908bd)) (q (w 0x72c12442458396 0x91e0e582468493 0xaea108c1c90421 0xdd41d742bb839a) (w 0xad60e682b4875f 0x2522159c1cd0565 0x13e42e4494989f2 0x92e0e5824a8b93))) (q (q (w 0x15ba1f0c37707c1 0xddc492456f89ee 0x14de27a8536924b 0x15b229dc4f50a75) (w 0x13d429c456d89ee 0x255e0e689568a73 0x28ca4c3c987127d 0x13e450f4a338152)) (q (w 0x28260e58a08943f 0x8ea35bc3790d6d 0x7244a7423b8386 0x24063058900929f) (w 0x16da294c4ed0a51 0xdb41ce45b789e2 0xf661b783d8873b 0xf521ebc36f07ad)))) (q (q (q (w 0x13b429543d586de 0x16e627885b88a57 0xa82151c1c50545 0x13bc2b042a1838a) (w 0x11561b8845489df 0x8e222bc37108ad 0x7040fe42398386 0x7ee0e081fa83fb)) (q (w 0x137a1cdc36d0735 0x71c26e44df838e 0x13860e384e089bb 0x1a1a2b0c4c512a9) (w 0x132401f46878c1a 0x25560538a48807f 0x24ea524c4c114f9 0x182c4a6493b8c1e))) (q (q (w 0x27ce0e689f2929b 0x267a25fc60f097d 0x183c539499f86d2 0x29f61b78a8694e7) (w 0xf324fbc1c313ed 0x130454b43cd86de 0x299e2628a66950f 0x1c42542c4c11509)) (q (w 0x6c401f47118c1a 0x186e30d8000952f 0x230ec61d0001 0x185c00046158c2a) (w 0x630c80008c2f 0x752028c62b00a1 0x19240ea46198c8e 0x191e32581d48c57)))))) (q (q (q (q (q (w 0xb2a0eac64d03a9 0x1a541bf42cb8cda 0xdfe34c837e8c93 0x180a325c72d0c05) (w 0x1c4c16546038e52 0x18de36686368597 0x18ea028c6cd00a1 0x1c54368463b8d22)) (q (w 0x194638a86508c9b 0x185232bc7150cad 0x1c5c31546158e2e 0x192638b86488c57) (w 0x191a30bc70d0c2d 0x1c3434b46478e1a 0x637780008cdb 0x186a1bfc6ef06fd))) (q (q (w 0x1b0434d461b8d82 0x18be347862e8d23 0x5230ec68f0c39 0x76c00a41c98392) (w 0x73e0e7801483b7 0x520dfc1bf0029 0x73400a41cb8396 0x7660ec8014839b)) (q (w 0x52347c7e70029 0x1fb400a46958f4e 0x1a663fc80148d2f 0x5234dc7f50029) (w 0x1fec00a46c18f06 0x1b463f880148d9b 0x7a200ac7370029 0x340f44007800e)))) (q (q (q (w 0x4600881e8801b 0x137a0f4c7d703d1 0xdcc26e44df86e6 0x13861b984e089bb) (w 0x137226fc4eb09bd 0x13ac27044dd89d6 0x5c6432817089c3 0x13a2272c37b09c9)) (q (w 0xdec0e744e989e6 0x6fe3ea81be839f 0x7a2347c8630d1d 0x1ec434a41e990ca) (w 0x1a5e43486968d2b 0x1a6a34cc8750d31 0x1e34360469b90e2 0x1b3643c86cc8d83))) (q (q (w 0x52368c86d0da1 0x130c53940158e82 0xf0626483c08ddf 0x27b2386c609150d) (w 0x1c56522871384be 0x255a38bc14d1541 0x19f42f9472985ea 0x3400381cc8e5b)) (q (w 0x1e0e4db8a948e6f 0x106a3d3c3cf14dd 0x24a42be441b872a 0x1f9e23c82fc8faf) (w 0x66a3f6c5671489 0x1fd620987f18c82 0x1dc3fcc13f0349 0x21960cd87a88ff7))))) (q (q (q (q (w 0x1064494c05b07c1 0x1c4c2c349ed883e 0x29ce374860294df 0x5840d280530309) (w 0x2a8626c8a74950f 0x2a824b3c967081d 0x26144044aa18dd2 0x273a562c3cb079e)) (q (w 0x34563c011000e 0xc7c18d82851593 0x103a565c81106d6 0x140b947f18fe2) (w 0x20c21887f0959b 0x2b3e3c1849c8fe3 0x2b46158811d05f9 0x273a3ebc5530fad))) (q (q (w 0xbea569c1210252 0xeb423f4ad58432 0x2b6622983cc95af 0xdaa56dc3950819) (w 0xc845644add8606 0x15fa56fc811063a 0x163424d4ae18c46 0xdaa571c5f50e2e)) (q (w 0x15442be4ae5934a 0x24e6149893895cf 0x2b1a574c09d034d 0xdac144825b06b2) (w 0x3f40d34ac79022 0x157c2ae891895d7 0xdac12d82908abb 0x2bb619e836a9233)))) (q (q (q (w 0x2b8e256814d15c5 0x11fa577c31506d5 0xbc23f4af1872a 0x2bd634f839c95e7) (w 0x15242a1825109dd 0x2b264088ac895ef 0x741ce4af986b6 0x2bee216840f11ce)) (q (w 0x2bf628c81eb0a21 0x14a257fc42d0e41 0x24342e78529842e 0x1c9c47c84db0b16) (w 0x19b437086eb15ee 0xf3c3d384510c92 0x2ab2370ca95144e 0x2bde26786eb885e))) (q (q (w 0x2c0625a84b70725 0x2bda581c4d90b2d 0x127a57bc93312ca 0x114c34945718ae2) (w 0x155411b857108a2 0x136c1cb85790a92 0x7449188130a36 0x10b4473840f072a)) (q (w 0x20144078811102e 0x15561e7881b0f92 0x2a9a582c2190a21 0x2432553c13f029a) (w 0x2a9c24f858b15ba 0x159c2a1839308de 0x201c2a885fd0bf6 0x200c2f088151022)))))))) (q (q (q (q (q (q (q (w 0x2a5451389b70bc6 0x1b822c5c5df1032 0x1b862678429084a 0x2a9e23683610bfd) (w 0x63428c83fb0b0d 0x16a450f82df0b9e 0x2a9c1c983610bfe 0x1b8425084a90f0a)) (q (w 0x188c2aa85750b16 0x26dc51386ab12ca 0x24cc301870111f2 0x200c1e78727152a) (w 0x178c40c881509d2 0x201c40e85df0bc2 0x2034402880f1022 0x155640588091036))) (q (q (w 0x2bfa2c5c5530be1 0x10142aa46e1894e 0x178440a45558dc2 0x1b86370881d154f) (w 0x2bec583c51b0afd 0xf3c3018623085a 0x128c324869f0dc2 0x15541d88aff094a)) (q (w 0x201440789330d56 0x178440e43b19036 0xe8c298850e8aab 0xec457b88168a63) (w 0x2bde0de8aac8dc3 0x207457dc3611595 0x2bdc37584d49613 0x24cc4b28b090ec2)))) (q (q (q (w 0x1b8425384a90f0a 0x2b221d8c3b1102e 0xb1c2db46e18636 0x174a2dbc5cf0baa) (w 0x2b22294c5cf0a52 0xd640064b0986b2 0x49408c8a929617 0x4a456b47cb8f96)) (q (w 0x2b5e30f86e29527 0x202a2c5c5ab0b15 0xefc28843b18762 0x19140cc4b0d8a2e) (w 0x3f423f4b0f81fa 0x25b64b681989623 0x2032589c0e305f9 0x2b8430143b18762))) (q (q (w 0xabc17d4ae18a36 0x2ab60dd8aac962b 0x1ce258bc5a90bb9 0x1f2c3b08099037a) (w 0x1ea40d1895f034a 0x2c6608f89ce92bf 0x83258dc0770349 0x2c76288850f006a)) (q (w 0xc0417f82cd0571 0x2c86091820b163f 0xe4a591c4671249 0x23b2592c4850902) (w 0xdaa476c46b07ee 0x142c17f4b278646 0x16fc18885dc9653 0x186432b82389657))))) (q (q (q (q (w 0x1c9c38085908caf 0x2cbe28c8504965b 0x2b22598c13f0ce5 0x18721b2c36306ca) (w 0x200c2b8823708a6 0x129425185e30d3a 0x15243e48805101e 0x143c2118ada9667)) (q (w 0x2b6256dc8170b0e 0x2bdc3864ad988a2 0x2bfc40b84890ec2 0x2cd640584a70762) (w 0x1552594cb2908fd 0x25bc24e4b37966a 0x2a9e1e78aa69673 0x15443c283650bfd))) (q (q (w 0x2bfc2bc84a10952 0x18a440b86f1085a 0x14642eb852f0a66 0xec459a881d1016) (w 0x239c2b58ada8af3 0x143c55983951592 0x20444038b251656 0x15e459a881d0762)) (q (w 0x2c72473c9330d56 0x13a447385110432 0x2a9c2bc8807166e 0x203459a881d1016) (w 0x133c37588168af3 0x1b0c40684a715fe 0x205a375c80b0c52 0x239e2688aff15ee)))) (q (q (q (w 0x20322aac6eb0aa9 0x1d8431486c311ce 0x2cca1d8c3b10912 0x136c1e78399072e) (w 0x10a400d8b3291cf 0x239c20684130a0e 0x136c375881d0762 0x289c2aa8815079e)) (q (w 0x1aac35e86db0e02 0x204c4998727152a 0x2064405880d0af2 0x155609f81a28763) (w 0x20722bcc25d0319 0xec61d885df0dd6 0x133c2f884231459 0x17c625386c30e32))) (q (q (w 0x1862375c1970935 0xd1c571464d8c9a 0x28b605181a491cf 0x1c82553c2250a6d) (w 0xe9c2874adb8846 0x28c3e581a695c7 0x1ea44af87391516 0x29ac4afc1b3037a)) (q (w 0xec440484890ec2 0x28cc4324a8b901a 0x57c0d1486580ee 0x2c643d44b35823e) (w 0x27c04d89ce9633 0x14d4297820e966f 0x165c16185b89677 0x1b2c2be42c38b22)))))) (q (q (q (q (q (w 0x16c414b8592967b 0xac0ce8b18967f 0x1264227847f01fa 0x1b3c36186450d6a) (w 0x23fc3b0895f09a2 0xf2c1ed83df00ee 0x201c1d38985083e 0x20341d888091022)) (q (w 0x2b6e405880d15b6 0x174458cc33d15b9 0x178440e85ab0bea 0x2a544cc872711f2) (w 0x2b6c409851b1032 0x2b6e545881b102e 0x18a447c8abd0be1 0x178440e85ab0e4e))) (q (q (w 0x2b6c405881b1032 0x17522f8ca8b101a 0x126435c88f91212 0x2b4c55c844f01ce) (w 0xf844e7820d071a 0x2b141e3805b005a 0x2a2c40d8985083e 0x145c10f8519102a)) (q (w 0x17c42748ae3074e 0x202c1d88809100e 0xe9c2c289228d73 0x2b8c35c83c51516) (w 0xec440485f109d2 0x17d235cc8071022 0x1b1c26849098b56 0x8c34f839a8d8f)))) (q (q (q (w 0x10cc2d685030c92 0x1b744c1851b086e 0xec4402880f102e 0x2af639386db1026) (w 0x1f2c569c44f08fd 0x107c1e5805b0932 0x2c243c244998832 0x1ce40dd8acb0516)) (q (w 0xf2c3d4841d0146 0x15442a1825f155e 0x204424c839f148a 0x133c55e895f0ec2) (w 0x136c1d8880914d6 0x24cc35e86290d86 0x206c4098a95144e 0x133a3e5c8191016))) (q (q (w 0x18a436187cb0846 0x7542ab857a8f97 0x175428186910426 0x10dc21985ad0b5e) (w 0x203c40b89830a36 0x1bc426d87c9100a 0x1c9c36d86290e1e 0x1f2c40a49839026)) (q (w 0x2abe324869e8f97 0x20342f886b90f95 0xd7c57c45f19516 0x12ee1c484ba8d73) (w 0x148e29181f10a05 0x14023e5c3cb0839 0xb41064a8b872a 0x2b6e18b836a957b))))) (q (q (q (q (w 0x2be64af84890ec1 0x134440d83b11012 0x28fa584c80d121e 0x2a844914b4187e2) (w 0x2b1424c84870d76 0x133c4af84230ec2 0x20441d3890f09a2 0x172c40b83b11012)) (q (w 0x18a4378857a8933 0x12644098aa18a36 0x179440588150aa6 0x17c4584881d102e) (w 0x12662f885df101a 0x26922f8c5190a29 0x26961a9836b0506 0x23d2562c157159d))) (q (q (w 0xfcc2c348f587b6 0x10fc29789851613 0x2d1649e87a89687 0x290a507c43f141d) (w 0xa2c5644a438886 0x2b2c3c2835906ba 0x29ac4af8761155a 0xec44048499101a)) (q (w 0x2614494841e8933 0x17c0d24929874e 0x27b2565c421155b 0xfcc3894b47873e) (w 0x2d2616782b28e27 0x2912584cb0914dd 0xefc53747138e26 0x110c1c385e513da)))) (q (q (q (w 0x6ec57d87849697 0xa8257bcaf70ec2 0xa0c37042a18cd2 0x1b8634887088cd3) (w 0x140257dc52f15c5 0x30401e4b4d876e 0x2d461d58420969f 0x126440e84a71015)) (q (w 0x1dc5a24b53901a 0x108c39c841f0146 0x1b0c4cd84d5097e 0x178c40186291266) (w 0x2d1640b83b11012 0x29ec5aac46708bd 0x16c4e7802b16af 0x2d661d38985083e))) (q (q (w 0x203440583a71689 0x2d161d8880916a6 0x62c10680db1571 0x2d641fa802d071a) (w 0x87c4c2841f1252 0x201c274850f0a2e 0x11b42ff4b5b874e 0x2d6c21f85810726)) (q (w 0x2bec298821f06ca 0x178427485170a1e 0x12844088807168a 0x202c254878516a6) (w 0x20241d3880d0932 0x37453d45318762 0x17841f0458181ca 0x2194210805f07de))))))) (q (q (q (q (q (q (w 0x108c26a86cf0c8a 0x14c409f858116b2 0x20244068b53074e 0x17845a945318762) (w 0x140c0118500968b 0x12442a18b330aee 0x17b426d89830586 0x289c49986bd1026)) (q (w 0x1c9c36d8a9513fe 0x205c21b86910e12 0x12942518805101e 0x2052384c499101a) (w 0x1b0c26a8709168a 0x1c264068b530c52 0x1bb422980230c39 0x15c411b85030a02))) (q (q (w 0x944401851909de 0x150c2a485e30b0e 0x10644f683cb0ace 0x12942f687c9100a) (w 0x205426d85751016 0x11ec0af80e889df 0x116c0788293016a 0x107443285970016)) (q (w 0xf2c24a8491017a 0x1ab42a18393087a 0x161c32485510ace 0xea42808519076e) (w 0x108c2778395073e 0x289c4ff86db09aa 0x1c9c361899b0d7a 0x136c3148933152a)))) (q (q (q (w 0x1c242ba85e1102a 0x204440385311026 0x128c2528805101e 0x202c25487851032) (w 0x202424c8b53101a 0xf1c49140b58762 0x1c3c2e740e98a1e 0xe7e10c820c81e3)) (q (w 0x2d2161c6e10585 0x15fa05acb530bbe 0x28cc554443d8d96 0x19a43b0445b966e) (w 0x1ea456381b30442 0x14c64dc84ef8146 0x3b41b0815f030d 0x6f40da87610f52))) (q (q (w 0x2d6400585310e72 0x12a43c28b530942 0x203405a880b0932 0x5d2298c3b11012) (w 0xd840c3818d00ce 0x63c0d9876101ea 0x273c1f08b508ae3 0x15c43d48a2d02c2)) (q (w 0x116e2f185e108b6 0x2c1f080c31475 0x1104222839308b6 0x116e2f08811100e) (w 0x2b242b8c25f0bfd 0xc8c18d831f0b8a 0x6f43b0836106d6 0x128422d873913be))))) (q (q (q (q (w 0x202c25487850a62 0x203405a8b530932 0x1d8222dc3b11012 0x2be440d45318906) (w 0x136c20f83950dba 0x2d4c40985e1102a 0xec4404880d016a 0x13be04d84ee8c93)) (q (w 0x11141c9895f0a61 0x201c27786490882 0x1e1440c80b51022 0x1264406880b0952) (w 0x14c622d83b11012 0x624064822306c9 0x206a324ca8300ce 0xd841b58323160e))) (q (q (w 0x14c439c81bd0ec2 0x116c40986290de2 0x1e145a980b5099a 0x203424c880b0952) (w 0x177c5a9445b902e 0xb7c0c6445b88b6 0xa341b28ac90bfe 0xf842b383f5050e)) (q (w 0x1784277841d0c92 0x12a43c2845b088e 0x12642508b531016 0x203405a83b11012) (w 0x2d422d8af70e72 0x68a05acb53101a 0x25c419842df823a 0xec614982fa86cb)))) (q (q (q (w 0x8942ed86b906d5 0x2b7c1b543f58b0e 0xfd422dc5690bfa 0x183440d8609103a) (w 0x17fa1fac60f102e 0xa1435c8ac90b7e 0x204440388ed0516 0x183440d83f508b6)) (q (w 0x182440e860f102e 0xcc205ac0b5101a 0x14bc28743f58c4e 0x12662eb858688b7) (w 0x13be1e382250a75 0x1774298c46d0b8d 0x10ec59e84be8bfb 0x19a616e85dc8c93))) (q (q (w 0x126a356c0a3034d 0x57c3e746b9829a 0x1bb64da84ce8dbb 0x1c26210844107c1) (w 0x249a39cc3470bed 0x1ea652383a908ce 0x157629285270ab9 0x1b723e4c125034d)) (q (w 0x54c30e46dd82c2 0x55430d4803829e 0x343e7480782a2 0x1642404c82d0022) (w 0x9cc1cf48118b56 0x1c4044865805a 0x55c59c84ce9013 0x29fc108827692bf)))))) (q (q (q (q (q (w 0x260e01a827692e3 0x14424daca0904ed 0x2cc20f49cf8402 0x28ce1f783e09413) (w 0x16da554c9b3081d 0x20b440445b78dc2 0x202618d836a8dc3 0xa2563c35906d5)) (q (w 0x1b82014c0c90446 0x63256fc35d06b2 0x209257bc18901ae 0x10b439d8af98146) (w 0xc7c3704b078876 0x13240cd4b338636 0x6ec3bf4b37828e 0x278433e8a349673))) (q (q (w 0x7ac135467d868e 0x2d1636d8502967b 0x164a59ec9951679 0xc8400346d98db2) (w 0x2d4e4ca826896a3 0x1804333c66704d5 0x106452189508c03 0x28e4119892e92a3)) (q (w 0x24fc05989f0925f 0x2d665aa8a469487 0x694515816b142d 0x2d6e421893f034e) (w 0x24fa5aec0df0399 0x28cc20f4b5f824a 0x9dc02e89b49467 0x2c8e591841e96c3)))) (q (q (q (w 0x2d8e1d48a47149a 0x2d9652181a7127d 0x25c25b3c1610349 0x17c02e8a4d074e) (w 0x47c4be8b69834a 0x27c45b28b5f024e 0xeba521c93f1486 0x2d7e23f83af877a)) (q (w 0x9da5b5c20705fd 0x29325b6c1cb0392 0x2d8a526c37506ee 0x1f7a5b1c0b3024a) (w 0x2d94093811f16d2 0x27c4059889716c6 0x290e49f8a430982 0x1f7a565c0a91595))) (q (q (w 0x261a5b1c125023e 0x2d8c0d381a30b02 0x27c41d3893f1596 0x145c10f820c96cb) (w 0x38c48f420d8a1e 0x69c0d18987015e 0x290c49f8b69824e 0xd9a5b7cb6513e2)) (q (w 0x22842ee836b0bf2 0x10ec30085190a36 0x1804145889c8c03 0x7d40ef81dd0442) (w 0x13642d3889e8c03 0x1b6c1978507053a 0x197c33082dd12e6 0xa1419e826b0022))))) (q (q (q (q (w 0x202c48c81f506d6 0xb642ec85c896e3 0x227c2ef85a708da 0xbac283829d09b2) (w 0x1766181896b0db6 0x2dc42ec866104d5 0x39423f83950c02 0x26b4515815f01c6)) (q (w 0x2d8c3a281a3027e 0x2a44c380a3015e 0x27c43f4893f00ee 0x290c40581f51126) (w 0x2dbc4138b65145e 0x18064c4826a8bb3 0x153c2f085830ae5 0x99c119889b0ae7))) (q (q (w 0xe5428384d91082 0x262448d8a831596 0x7d418182ef0cea 0x1740d380fd1016) (w 0xcc22c1c1a500be 0x8cc133867f8cfe 0x227c2f2889b0fd3 0xdac19e89b1053a)) (q (w 0x4fc4d688410b06 0x69407e812516c6 0x209c0fa85d9034e 0x202c5b28a2f16de) (w 0x160e4f88a43127e 0x22bc2f287e91155 0xdac19e89b1053a 0x13045ad8a43101a)))) (q (q (q (w 0x24fc0d2813f0b06 0x2a0c27385728bb3 0x15ce02f805d0bca 0x22ac3f4c23304cd) (w 0xbbc33a89890ae6 0x6945ad85d90606 0x49408f898b12fa 0x13ec49f89f1080a)) (q (w 0x160c260880d03ea 0x180440645739486 0x8cc45545d99486 0xcf42f283310c03) (w 0xc0c14e836b115e 0x19d434182ef05e2 0x261c09f8a2b0bb2 0x15cc0d381a300ee))) (q (q (w 0x130440681f5127e 0x22aa2b9ca430b06 0x26c6457880b8bca 0xcbc198829d0466) (w 0x22ba5adca43101a 0xc0c2ef82eb053a 0xcf41a3836b1166 0x176433a868316b6)) (q (w 0x4fc515815f0f26 0x69c0d18077130e 0x20340fa857301fa 0x24fc52185830982) (w 0x47c2c081a28ae7 0x261c3e4897c8bb3 0x24fc1d38acb0bb2 0x17662c184c113e2))))))))) (q (q (q (q (q (q (q (q (w 0x17644f88a4316d1 0x15cc414493f927e 0x13042ec8a2f127e 0x23cc45645738b06) (w 0x17662338a468b07 0x1522300c6011085 0x2b7417648f389b2 0x151a49fc66112d6)) (q (w 0x47c0d146e78dce 0x27c61e38514930f 0x145a515c11f0ebd 0xe542834a2f874e) (w 0x2d6e1d3820c9487 0x77c10d82b905f9 0x27d25b2cb1f041e 0x135a0f7c1f703de))) (q (q (w 0x249a26bca390d96 0x27744614b698902 0xdb4557839a96df 0x16564ff8594955f) (w 0xbaa5b8c99504cd 0x2b8c45b4b73853a 0x29ea5bac4f309ea 0x2c8e1d38a3b1646)) (q (w 0x2dde2338477124d 0x27d61b984eb13e9 0x13725bcc3a70a29 0x2141354b7b83ea) (w 0x185c316806296fb 0x11fc01783ae80c7 0x2d940168b1e875f 0xb401785168c5b)))) (q (q (q (w 0x10ec218898a96ff 0x2e0e21d88da9703 0xf0e1c383c3168d 0xec25a3c4230f95) (w 0x189c133832d03d6 0x48c5ae43b1932a 0x22a25c2c2ff05f6 0xefc20f4b8783ea)) (q (w 0x1442221c44314de 0xd041964b898a5e 0x2bc3914b8b852a 0xe861d089f0971b) (w 0x27c630a865303f9 0x14da5c7c4db0b25 0x24c3994b918a2e 0x2043a14b93810a))) (q (q (w 0x2d25cacb930f66 0x10c42bf49c7938e 0x2e66331826c972f 0x26425cdc0930e55) (w 0x2e1c4144b9d83ea 0x10b455484d4970f 0x282c05a4aa98c1e 0x2e7e0b181a29417)) (q (w 0x20fc3d981450f1d 0x2e8e25984d09743 0x192a5d2c42d081d 0x186c32d4a299452) (w 0x9f43a94ba78472 0x3400386989753 0x9e40034bab917e 0x9e439b4bad84f6))))) (q (q (q (q (w 0x1c3e94baf84f6 0x1f7a5d8c847001a 0x69a5d9c00d000e 0x2ec25dac111015a) (w 0x179c15b4bb18022 0x11a422f42b78676 0x1c0068694976f 0x2ee63dd80110f76)) (q (w 0xb7a2e9c6c70ba5 0x145a363c30101c6 0x10ec4454bbb872a 0x12a43d14bbd885e) (w 0x5a44be4bbf894e 0xeba5e0c84302d6 0x49c0d34bc39526 0x1e140dc8760978b))) (q (q (w 0x6f421d87108f0b 0x210c2548788978f 0x2f2e01881a69793 0x2f3630f86d509bd) (w 0x103a206c3cf0819 0x9f439e4bcf879e 0x261e0b4898697a3 0x2b405080a70029)) (q (w 0x2f5609389aa97a7 0x2d425ebc2050601 0x2744d54b51863a 0x2f0a5ecc1270132) (w 0x5ac4d580af16aa 0x49401781a897b7 0x119c2f3845e97bb 0xe342474bdf88fe)))) (q (q (q (w 0x12cc4514be1870e 0x22325f1cbbf0f22 0x16ac3a94be59462 0x16ac44f4be78eae) (w 0x2fae166833a97d3 0x2fb619d80df056d 0x1cea5f7c4db105d 0x281409e4bf1810a)) (q (w 0x1f22502c1110072 0xd341b54bf3815a 0x2fde111813c97eb 0xcea5fcc27b03d1) (w 0x9ec008834d0556 0x1d25fdc27104f2 0x2ff60c1818707fe 0x1efa37bcbe30ded))) (q (q (w 0x178c41c4bff8aa6 0x179c27485109803 0x17942734c038bd2 0xf1c55a4c058a9e) (w 0x30262988c078bba 0x112622483870895 0x112e04d809f0d29 0x15ea605c42d09a5)) (q (w 0xa345dc4c0d8a36 0xf3c4b34c0f850e 0xf3c3da4967898e 0x304e1e7849c9823) (w 0x89c60ac3c70a75 0x8cc2a24c178bb6 0x306e25387b49833 0x5d260ec5330a21)))))) (q (q (q (q (q (w 0x18344724c1f80be 0xbea4dfc9bf1166 0x24743014c21862e 0x534567491d89b6) (w 0xf161e2853a959f 0x1b1a611c12705fd 0x39c15c46c7823a 0x2362612c2d30b3a)) (q (w 0x37c15c4c27879e 0x17fa614c2ff05f6 0x46c17f4c2b8ade 0x2ee2617c219185b) (w 0x2ee2618c35d06b2 0x2ee2619c28b050a 0x1f0a61ac321063a 0xcd417d4c378bca))) (q (q (w 0xe1c22143359852 0xe1c1f083ba8887 0x3400886d08777 0xc8418e88bb16a2) (w 0x30e61918a9896a3 0x30ee14582850dc1 0x30f6419842d1049 0x30fe14182890dc1)) (q (w 0x1f3a620c0931049 0x13a2621c10d0222 0x3945db44e986f6 0x2ad627a8ab4976f) (w 0x2d02599c3151665 0x28c2254b4186ee 0x310e0898c428897 0x28e255bc4c9156d)))) (q (q (q (w 0x4439b4a398c0e 0x242630289088e6f 0x2ba251ac6071469 0x4a45eb4c458222) (w 0x2b0e2658ac297af 0x2d2264c4c91279 0x71c4fa493d8ae6 0x302e3078c0a93eb)) (q (w 0x2c82623c00911fd 0x181c33e4b21800a 0x2e9e0e18ba68cfb 0x301a5bbc37916ed) (w 0xac5e14c0793ba 0x28160ef8a049787 0x29a2490c60b1241 0x183c57f4a698c0a))) (q (q (w 0x1fc626587f095ff 0x1572324c60f0c91 0x243d4455d89da 0x7be0e081ee8f53) (w 0x2ea26bc60709ad 0x1cda05cc0b90006 0x183c37d40bb83d2 0x1cde2618ba48df7)) (q (w 0x162a5d2c4c31815 0x130c554458b8c16 0x28160028a049553 0x1e9a57fc4c315fd) (w 0x181c49747a7898e 0x185c3198096925f 0x312602f83e09817 0x312e45981af0f45))))) (q (q (q (q (w 0x2bca5d8c8471761 0x57c5fe4af38056 0x3be005835901de 0x2ff618e866906d5) (w 0x140a626c1250db9 0x10bc3ab4c4f89b6 0x10bc3c74c519122 0xb3c17e4c538e62)) (q (w 0xc4c1868ac898ab 0xae4002820e98af 0x316e167833518b3 0xb7a62ec02b05fd) (w 0x81c6034c5f82be 0x340f481c898c3 0x319663082fe98c7 0x14ea633c54d09d1))) (q (q (w 0x68a634c511161a 0x19ec1854c6b81c6 0x146c472430b8c56 0x2c4c16f462b91a2) (w 0x29c5b3411d823a 0x19ee2568a3485bf 0x30a2295cad70a55 0x177256bc1df0432)) (q (w 0x10c44404b138a5e 0x2840d34c6d8e8e 0x177416982fc98df 0x31ce618836a98e3) (w 0x238263ac35b06d5 0x2db263bc8cd0a36 0x7a45d6800d0022 0x1a5a63cc27904f6)))) (q (q (q (w 0x9e45d6800d0022 0x443664c7b84f6 0x230c63ec007001a 0x9e4186831718ff) (w 0x154c3244c818442 0x320e09389ae8c93 0x3216186898d05f9 0x29ba643c3cf0a91)) (q (w 0xdaa644c5870802 0x46c17e4c8b861a 0x22fc2d588c6991b 0x16ac5d54c8f9186) (w 0x3400886cd12f6 0x73a648cc8f000e 0x13cc003800d0022 0x32561038c689927))) (q (q (w 0x72264bc2a50175 0x7a40068c998022 0x237c2d588da9937 0x1e8425688a0993b) (w 0x32861278656993f 0xd26323868b0691 0x1742323c5ab106d 0xd420f468b8a36)) (q (w 0x50c0a0861c9947 0x50e5768a348283 0xd34652c2891771 0x325a653c36b069e) (w 0xcea654c2830512 0xbf2655c35102ca 0x11ec28b4cad8242 0x26bc1de8a3e995f))))))) (q (q (q (q (q (q (w 0xb462e4cb188fe 0xabc15285c698bb 0x81610282769967 0x140a65ac3c7154d) (w 0x81c17d46d98db2 0xbfc1018c96996f 0x1c744844cb985fa 0x2564484471d8c0a)) (q (w 0x14d42fe495989a2 0x1f0c2f287be9977 0xc8429985fc997b 0x330614e82ec997f) (w 0x330e49986ab0825 0x28aa33fc67f04d1 0x443af4a2b824a 0x1dc40038771001a))) (q (q (w 0x3400386d0998b 0x1322663c8bb0022 0x72a664c083126a 0x1f6a665c011000e) (w 0x2214008800d000e 0x333e1a181ee999b 0x1324668c1450f21 0x1b9c4a04cd38336)) (q (w 0x14bc58e46e78466 0x164c37f826699ab 0x335e4ca89408dff 0x140c2c98519162d) (w 0x136c0fa891b0e02 0xcb434b86830d02 0xb8c131823319aa 0x9fc5644b17853a)))) (q (q (q (w 0x17846638b1719b3 0x2eac1a98bb1067a 0x340038c930bbe 0xd7c2e58b6f0022) (w 0x1b8258bc36b06b6 0x1c0e48b1705f6 0x2dbc00680bb0022 0xd6c1af81e90b96)) (q (w 0x16ec2ee4b1786d6 0x22041e788928b77 0x33460ab8cd099b7 0xbaa58bc28b162d) (w 0x136c0fa8c190ce2 0x26243f44671853a 0x7d414e82eb0cea 0x1fa42f08b508fd3))) (q (q (w 0x2eac2f18bb116a3 0xc0c34b8cdd8bbe 0xc7419083170dc2 0x2d445d54cdf962e) (w 0xc5c37083030bbe 0x2d4658b831d0642 0x22dc5a885e3108d 0xc8418e8cdf000e)) (q (w 0x337445b4b51962e 0x1b841818b51001a 0x2c5c18e8321062e 0x17843f48cc696a3) (w 0x178c5d885df117e 0xc0c5a88011116e 0xc5c190831d0dc2 0xc5c1318cd5162e))))) (q (q (q (q (w 0x2c5c18e83211926 0x2c5c190831d19b2 0x2144464b17850a 0x207c119883096a3) (w 0x17fc16c8a1e99b3 0x2aea66ec5df162e 0x1fa44674cdf8c1a 0x31f41868b1d106e)) (q (w 0x13a4470885111ae 0x27145394c7d8606 0x136c2b986711832 0x338e3068a6a99c3) (w 0x29aa672c5731086 0x339e2b988a913b2 0x33a62b98ce3115d 0x33a46708ce31155))) (q (q (w 0x2c742b98ce519ce 0x2d463e830309d2 0x338c4be4ce78ae6 0xc340068011000e) (w 0x15cc05a8c7d19ce 0x25f425487de99c7 0x440038ce78d82 0x33843cc4ce9801a)) (q (w 0x2f24254879f0f36 0x2264338882699d7 0x33b644d889f1082 0x22bc41486711151) (w 0x33b45e48ceb1156 0x13a4674830d163a 0x19c62b980b50606 0x34008800712f9)))) (q (q (q (w 0x6dc3b6831b19d3 0x52675c7470f26 0x4400386c10376 0x6e43974ced801a) (w 0x33843c44cef8376 0x33bc3cf879b0f32 0x33b418d830d163a 0x13a43388ce319d6)) (q (w 0x19c62b980b50606 0x6340c3805500e9 0x30643068a7299c3 0x144434b84db12fa) (w 0x7a45d88bab0392 0x340088007198e 0x31f43388ce105ae 0xa3c13f8573016a))) (q (q (w 0x154427b84e90442 0x29ce30689108ce3 0x34008800712fa 0x55c3bf4ce38ae6) (w 0x51c3c44ceb829a 0x7d4082877299e3 0x20c45e7882499e7 0x15a42b38670979f)) (q (w 0x178c2f08b1719ba 0x6cc3a346718bbe 0x337c4504cdd8362 0x132266fc5731126) (w 0x1d5267ac269126e 0x33d4040874b19c6 0x2c5c6198cdd19be 0x3314211828f0942)))))) (q (q (q (q (q (w 0x2ec42f08cc70466 0x5266fc2850bc6 0x1dc5e24ce3801a 0x33e630684ce99ef) (w 0x9a2674c8a719d1 0x15cc67b84cf0cba 0x33a421184a10c1a 0x2ec41198cdf18fe)) (q (w 0xc541868c57198e 0xa2c2f085e3162e 0x17ec2c3828504fe 0x1a5a32ec3690ce2) (w 0x22dc0068011000e 0x262413381f518af 0x15cc674860d0c06 0x2ec45648c7f0466))) (q (q (w 0x178c2f086e1198e 0x24cc4b28cf89593 0x15cc05a8c7d0c1a 0x22ac3f488a898fb) (w 0x203445788291086 0x2c7456481e718fa 0x9fc14284230cba 0x12842fd828b0b0e)) (q (w 0x2c5c18183690ce2 0x177c2f084e90bc6 0x2dcc2e6850286d3 0x27fc4b586db0b26) (w 0x7d4133865f0cc2 0x2264119829d09b6 0x227c42088271142 0x31d45d845cd9136)))) (q (q (q (w 0x197663a8cc68bf7 0x103a338c0111755 0xdaa4b4c26912d2 0x33d2564caa518b6) (w 0x49c17e4bab8102 0x31f6199829318b7 0x337e13381eb1845 0xa2c1b48c7519d1)) (q (w 0x262466f4cf7850a 0x8cc63e82330d06 0x250403b894698fb 0x1e84306864b132a) (w 0x15cc63e813f029a 0x2dc65b8864a98fb 0x1e1c3cc860d03ea 0x238266fc5730f42))) (q (q (w 0xccc4e2860d053a 0x197c4c489730c06 0x7d44674cfb8ae6 0x2bb41984cfd906e) (w 0x33f43068a9512e6 0x337c0a68cfb04ce 0x15cc1198c7d163a 0x17842748b170cba)) (q (w 0x2d4142828b0bbe 0x2a4413f8cf70ae6 0xa1414585fb06d2 0x7ba2fdc3690bc6) (w 0xd0c19f8a9f0292 0x2a9444c83b10526 0x1ec0f585110b9a 0x192c4ca894104ce))))) (q (q (q (q (w 0x22843c882330c1a 0x210442c88950e8a 0x2c5c54885fb1136 0xda42ef85e109d2) (w 0x15cc05a828f0516 0x52613f85e319ee 0x2042e6ccd70c95 0x1d1445087b50c1a)) (q (w 0x17ee2b9889b1082 0x7bc54f80d30b2d 0xec417d82550526 0x7d426d87ab1832) (w 0x30cc28882bd0f7a 0x1ec0f587af0f72 0x8cc4a082670102 0x2a5451387270e02))) (q (q (w 0x132232ec64b132a 0x19743df8081036a 0x19762b989331336 0xa4c14e82fb0e75) (w 0x55c133833303d6 0x19743a787330466 0x2a543258973132a 0x19763068573051e)) (q (w 0x31f611981b51755 0x337e46a87530f86 0x235c3aa8c7d0f89 0xa3c2748cdf0cba) (w 0x7bc28888488cbb 0x5540a8822d03d6 0x26540cd826904d6 0x6d4499864b1336)))) (q (q (q (w 0x1eb430682bd0102 0x20ec428873d1762 0x17ec32e884b108a 0x33dc2b980b50292) (w 0xa2c147828504fe 0x178c2ef84e906d2 0x1fd20a4cb170bc2 0x181c30143698996)) (q (w 0x197623689488bf7 0x7523fac0fd1961 0x337e2788213058e 0x276a67bc0931101) (w 0x11b42e14cfb8126 0x20c40fa88c88b87 0x306267fc26b1282 0x10c43eb4d018aa6))) (q (q (w 0xd9424e4d038c0e 0x55c040819a9a0b 0x2eae1198baa9a0f 0x28d2684c4af0d21) (w 0x12bc34e4d0b899a 0x12c46844d0d8962 0x343e36984de9a13 0x99c134801b03f9)) (q (w 0x7e00f81fa83fb 0x3446288822518d1 0x344e18383050c3d 0x269a68ac1631459) (w 0x19440fe4d1782be 0x27c39146518c32 0x346603b87ca8e47 0x151268dc0a10349)))))))) (q (q (q (q (q (q (q (w 0x129c2694d1d8dd2 0x34860b08a509a3f 0x3072691c1530c21 0x34742fd4c1d8402) (w 0xfd43254d258aa6 0x17dc2a0849c87eb 0x349e1ac88088a83 0x347a694c6230bf5)) (q (w 0x184268fc6070876 0x25942684d2b8216 0x514259832f0d0a 0x1a1630484c5068e) (w 0x13140ab84a712d9 0x9740c1496d8c12 0x16e623185b89a5b 0x2b0a345c60b0d15))) (q (q (w 0x19145614d2f926a 0x34ce2548aba9a63 0x34d618381ed05d5 0x34de136819705e1) (w 0x1864691c14f1a45 0x34dc1a281f303da 0x265454f832d1716 0x2e2e32586270cf2)) (q (w 0x293a695c1091a55 0x8ac11881f303da 0x34ee18e836a9a73 0x28a269ec4a70be9) (w 0x34fe1498a298466 0x16e62c985b90b2d 0x75426e85af0b25 0x21c30d4d418da6)))) (q (q (q (w 0x24dc1344d43811a 0x3516119832c926f 0x351e60382d31811 0x14da6a4ccb50b75) (w 0x35365958d4b878e 0x353e16782d505f5 0x25026a8c0930991 0xf3c5124d538102)) (q (w 0x35560ff8c28944b 0x63233fc2330cfd 0x298c6834d5780da 0x18a6acc609094e) (w 0x40c1f6804304ae 0x5ec19885f701fe 0x18ec313899914ee 0xd1c36786c50c8a))) (q (q (w 0x9fc5524043828a 0x1e8a031c3170a5e 0x22820bdc79f0b56 0x135212bc8e5094e) (w 0x18e40ae43ed920e 0x10ec46f415d8c2e 0x18ee0558a7e8c73 0x1d42362c0b104ed)) (q (w 0x2ef65de8743085a 0x201a532c14714c9 0x181c4564807811a 0x129c217887e9ab7) (w 0x1eaa6aec4d109aa 0x1f740ae4c419882 0x2c4c2368cb282bb 0x357e049819c9967))))) (q (q (q (q (w 0x332e0f4800d1995 0x5b6008800d02d9 0x29926b0ca890f35 0x22fc3384a658952) (w 0x358e0e482fa8ce3 0x35963ab84a70e89 0x227260dcc1b0f8d 0xbfa6b3c79d028e)) (q (w 0x55c3394b3d967a 0x192c07e8b3c9ad3 0x80c6144b3d8e56 0x13c427685ce9ad7) (w 0x35be1498c8c9adb 0x35c61bd83750a1d 0x2aec4db83e50939 0x2a926b9c4a5152a))) (q (q (w 0x446714d75992e 0x140ba4ce3800e 0x55c40f4d778006 0x35ee079813c9af3) (w 0x235a6b1c1cd1ac5 0xdd41064a0d941a 0x32326bec37b0012 0x25f2187c30f0552)) (q (w 0xbc26bfc16702ca 0xa7448548ef91de 0x360e21484ce9b03 0x2b6624e8ad90935) (w 0x361644485531115 0x3400380110d81 0x6860b081a09b0f 0x3400380110d35)))) (q (q (q (w 0x2364253889a9b13 0x363651287be9b17 0x17726c7ca490695 0x8cc4f44d918b7a) (w 0x364e12c8cca93d3 0x313a6cac1af0f11 0x24c4444d9783ea 0x366e1448bb09b33)) (q (w 0x23644698b1711ad 0x24c0d78cd29b3b 0x210443f87b50f22 0x36861428c929b3f) (w 0x1cc24c8cb951321 0x367a6d1c1af036a 0x6d439e4da5966e 0x183c30488de9b4f))) (q (q (w 0x312e62587c69b53 0x36ae426823311a5 0x36b642984c90f8d 0x24ba404c35b1011) (w 0x22043a38c6d010a 0x36c668187469b5f 0x2ce66d18b390e65 0x36ce41f80930f59)) (q (w 0x1f026daca390f8d 0x36de3d687c7125e 0x29da6dccc2f1231 0x36943c44dbb835e) (w 0x1e4a6deccd31b4b 0x6d46834dbf835a 0x370e07e8dba9b83 0x2eca6acc1b51ab1)))))) (q (q (q (q (q (w 0xa0c6624bb38022 0x37160da81b30e5e 0x371e4508a650f41 0x37260d981af0eb1) (w 0x37243ad81b90efd 0x362645e8d889b97 0x27c26e6c42d1221 0x15fc13585270382)) (q (w 0x21346a8889c93e3 0x1c4638889f09b9f 0x27c6450815710a1 0x14525d9c8971765) (w 0x1d2c6714dd1872a 0x1d640de87309ba7 0x6e46c34cef99de 0x20439e4dd5998a))) (q (q (w 0x1eb46d98da49baf 0x376637b8a6a9b4b 0x31426edc4b30f41 0x377626a84d1094e) (w 0x1e3c44887d90085 0x10e36786451aa2 0x377e141828f1b11 0x17f26edcddb11c9)) (q (w 0x77c10c8225162a 0x6f43ad4b158626 0x6cc3974de1836a 0x235a6f1cde10e66) (w 0x1d1226bc8dd09ae 0x22426f2c87f010a 0x6e43c74d859b0a 0x129c3be4de78ed2)))) (q (q (q (w 0x37a66b281bd0ed6 0x1e726f5ca690ce1 0x1e5a6f6c7770372 0x37566ea8cc50372) (w 0x221a6f7cd4f1851 0x223c3a1888b178e 0x11cc07c4bc78ed2 0xfa239c1830312)) (q (w 0x37ce2538df194c6 0x19c26facb6f0175 0x15dc2e74df786b2 0x37e639388f90e4a) (w 0x37ee1ae83591765 0x37ce41f8df310fd 0x37f65ca8bbd07d9 0x35946c586491139))) (q (q (w 0x19ca324c5ed094e 0x16da6ffcb9b1742 0xd45af45b788ca 0x2e82700c2ff08fe) (w 0x2e860ce81990126 0x380e040843b125d 0x38162ee84850a6d 0xfc6cf4e07862e)) (q (w 0x382636786451b4a 0x1ffc5d884a70781 0x38242684e0b9766 0x1a40c64e098dee) (w 0x1bac6cf4e0d86ba 0x1b0c32286b51b7a 0x1bdc70484d10d9e 0x331c1e78e0a8dd7))))) (q (q (q (q (w 0xf02704cbb3199a 0x357445143c18796 0x35762688ddd1aca 0x298a6eec4b90315) (w 0x55c5424a638dee 0x382e0d986ea950b 0x1ffc5d884a71509 0x228a542c1b31766)) (q (w 0xd746964dad9b5a 0x2e544838d5c9a5b 0x33ec6f98890920f 0xbec07e81eb19f7) (w 0x2e541354df385fa 0x13438884d69c1f 0x1044207864906da 0x188c0cd8dad1b9e))) (q (q (w 0x40c4ca86450d4e 0x1b3c36186c901fe 0x2ef46ae8907178e 0x135e0d9812d172a) (w 0x169a388c5a30fcd 0x2462284c5dd0a12 0x175c28747e784c6 0x3084284859908f6)) (q (w 0x32ba284c71105fa 0x166c2ee8b2905f2 0x142638885090b42 0x31a2388c1b31be5) (w 0x3f417c8907051e 0x2040214b298366 0xdc46de8da51b3e 0x1bdc3758a6309a2)))) (q (q (q (w 0x11bc23580bb1c1a 0x26ac1d1848f0722 0x168c5498b2908fe 0x1c4415482b10b42) (w 0x10e0d9812d0a12 0x1bae17b847d0a2d 0x1b3c4ca82831c1d 0x72470684a109a2)) (q (w 0x1bac18081eb0416 0x167c7058a8501f2 0xde4227845d08b2 0x10c18681b3025a) (w 0x241c1418e088dd7 0x11b42d347118366 0x11fc1d1850d091e 0x4b437583010747))) (q (q (w 0xc3418b871101fa 0x2ea375c5e50086 0x144427a8a93850a 0x1bac2d082f318d2) (w 0x10e021830d062e 0x37d4179c2851c0d 0xc5c55282a90b36 0x1bae02182630b96)) (q (w 0x168c38880fd1c01 0x17941318aa50552 0x3e46964b298086 0x113c22c8e0b150a) (w 0x247c0028d77147a 0x10c09682630602 0x2ca4186871101fa 0xa0c26b4bc78bca))))))) (q (q (q (q (q (q (w 0x123c1c880bb050a 0x168c23f8b5f074a 0xc3438880fd178e 0x10c3758b290606) (w 0x10e09682e30bca 0xe9607e8289120d 0x2e546ae89970d9d 0x1bae10c82fe89af)) (q (w 0x6cc0218313074a 0x129c0d98df08087 0x35943248638874b 0x1d3a31cc4d509a2) (w 0x2043a2873d13d2 0x1b3c3228627033a 0x55c45146498c72 0x166c179471190a6))) (q (q (w 0x142455282a90176 0x1922179c26313ba 0xe945d8459b8366 0xa0c1d2cbb30ffe) (w 0x283c07b82e09653 0x1614571837b0b32 0x324c57140f786b2 0x2ec22ccc2850b0a)) (q (w 0x3dc2cc4bc792da 0x1d141e0873c81ef 0x67403b80810842 0xf060d986f714c6) (w 0x3dc2ccc9df11f9 0xe9c5408b750782 0x98c55282fb09f6 0x166a07bc043025a)))) (q (q (q (w 0xa4c15483a5050a 0x3f417985e501ee 0xdac1ac8c6281ef 0x25b446c459b8506) (w 0x214a631c84b1136 0x318c53a85490466 0x1114372892309b2 0x107c36183cb0846)) (q (w 0x1dc6b384d10842 0x1bdc531819d0332 0xe9c5ba828f0b36 0x98c55282fb09f6) (w 0x48409480fd0366 0x11141548b28888b 0x10c2f282f301ee 0x168c53d40f781fa))) (q (q (w 0x83c2d18a4685e7 0x3dc17e82ff05e6 0x62a07bc04304c6 0xd740348a67027e) (w 0xf04237846b0846 0xe84147848f1392 0x14540e78c93182e 0x4b413183a7145e)) (q (w 0xbdc18b830d0366 0x3f4090812901ee 0x79450743a18086 0xde42278459150a) (w 0x169c2368ab8888b 0x2eca237c9c9088a 0xa14531c7ff178e 0x25241c68a6f0846))))) (q (q (q (q (w 0xa3c237847d0b4e 0xc340d98b4b0a72 0x1794272812901fa 0x3772237c31705ea) (w 0x12e2533cc1f07de 0x108402b818b07ee 0xde40ec806914ce 0x252407c835d0b4e)) (q (w 0xf0421189df14c6 0x6cc09682631392 0x298e0d98dd88783 0x2a0c1ae80690315) (w 0x11c44ef83a503b2 0x11f42d3894908ea 0x2ca407e83c106ea 0xe84272846f14c6))) (q (q (w 0x3f417a81290242 0x3dc18b830d04c6 0xc02034c0430bca 0xe9c14784451502) (w 0x2a021d0ca7b05e6 0x247c52383a9088a 0xe4454943a58602 0xe8414783a5091e)) (q (w 0x10c09682631696 0x3dc186831700d2 0xf0c2cf89228743 0x13ec53d83a716ea) (w 0x243c31c43a58bca 0xeec24743c18366 0x247c00185d9013e 0xe4414180ba8777)))) (q (q (q (w 0x17941e18445891e 0xe841d283c10776 0x4b413185e500d2 0x3dc18b830d0086) (w 0x1d140ab873c8087 0x1a60ce81990102 0xa2c31c86cf0c8a 0xa242f281b301fa)) (q (w 0x10c18986eb0086 0x48409481ce8087 0x10e2f3804281ef 0xe860f581b319f5) (w 0x2bec5a1837b1649 0x25b4211898486f7 0x7244bd87df06ee 0x26c48c43bb8fa6))) (q (q (w 0xdec1dd83df1476 0x27740d98cad0742 0xc5c1318aa51842 0xe8623d845a86f7) (w 0x28ea1e0c3171231 0xdec2f543c38136 0x3f40218c210062 0xae41678ada86f7)) (q (w 0x10c1bd80df08df 0x1dc21183ec86f7 0xeec1ef8a3b130a 0xbec55281eb19f6) (w 0x3f4094812104c6 0x37ac63f43bb8366 0x24d403443ed8ffe 0xa0c1f644718366)))))) (q (q (q (q (q (w 0xc0c186847108eb 0xdec07e80430776 0xeee1ae8b0a86f7 0xe9c57185851391) (w 0xc402184e904c6 0x11f65cd888488e3 0xdee021837b0bd5 0xdaa2cfc4e9145d)) (q (w 0xbe415c89239a9e 0x10c1bd80df05ea 0xc5c63885fc86f7 0x2234217875293bf) (w 0x1614540899094c7 0x98c59d8035051e 0x39c237499183d6 0xc5c17e847f08df))) (q (q (w 0x277c4c88d470a16 0xc5c4ee82fd05fe 0x299e0d984d69323 0x2a1617e82a716ad) (w 0x2a1415c80e714f5 0x17645074a8585fa 0xd415c8a8103ce 0x2a1410780050012)) (q (w 0xbf4021826314ce 0xa3c1bd82ff03d6 0x299e14283ec8bb3 0x2dd45408467141d) (w 0x26bc27d8a7b074e 0xdec4c88a669503 0x176418683030086 0x239434287a08bb3)))) (q (q (q (w 0x35643aa4a8590a2 0x2a4e42888e51142 0x20442684c91139 0x134426a8d650876) (w 0xa0c55cc935121e 0xc04153830307da 0xdec4c88b1f05fe 0x2bee2ec81b30086)) (q (w 0x39c23f894f0889 0x11d2222c2fd0572 0x135c64284450606 0xdec4c881eb04c6) (w 0x253e09681b30086 0x119c2a588fd1309 0x29ec1d38b7501d2 0xdec4c884fb129e))) (q (q (w 0x2bec2ec812d0086 0x237c53488da91fb 0x2ca65de8910929f 0x2242554c0931551) (w 0x1ada59dc88d14d2 0x83c0028a3d08ce 0x1ade1318afb11fa 0x23f60d985d91651)) (q (w 0x98c17f8c850889 0x4b4021837b1322 0xc0c1868474947b 0xdec4c88a3d15f7) (w 0x3a247ec8fd0086 0x23f4074c3a716ea 0x176435b84e909f6 0x23f6021837b1322))))) (q (q (q (q (w 0x1d5446b8e0311b9 0x2f9a51ec85111ca 0x253c488890d0876 0x264448c8303147a) (w 0x1adc02181b306f6 0x23622ecc2630bb2 0xae235bc8530466 0xbfc1078005131a)) (q (w 0x176457d826305fa 0x10c1bd899111fa 0x3a627d80e886f7 0x176658f820b1355) (w 0x2c7c3168ca316c9 0x26360ef8d6a91fb 0x2ae251ec28b06f5 0xdec51e81b30512))) (q (q (w 0x32cc1d082fc86f7 0xe545694a3d862e 0xa3c4834ab981fa 0x135a483c1b301fa) (w 0x135e17f828f03d6 0xfb4141890f1ab9 0x135c1f6c303061a 0x13a451e81b3120e)) (q (w 0x135e1bd80430bd2 0x10c2f484710b3d 0x2a04517447186f6 0x98c26b828f08e2) (w 0xdec02185e909d2 0x27741428d7488e3 0xc3453344d7862e 0x1c345d9459f8606)))) (q (q (q (w 0x2a9414282a50ffe 0x98c23884d70b3e 0x11c61bd80430366 0x24c3c7814710fd) (w 0x1b3c322819d0332 0x30842cd86f709a2 0x37f409481211952 0x167e18b89dd01fa)) (q (w 0xbfc28582ad17bd 0x241e18b89df05fa 0x108422083771649 0x19140ce8077083e) (w 0x166c37b84d10d9e 0x28bc09481211232 0x241c07e859f074e 0xc5c4ee85e909d2))) (q (q (w 0x166c6ec444184c6 0x11f623e8ca905f6 0x11f42cfc2f718d1 0x3f46fe81290242) (w 0x13a423881b30882 0x11f6021837b0bd2 0x32a44428dcd1179 0x223a483c2fd0fce)) (q (w 0xfb4483490f9676 0x10c1bd844108fa 0x33321f6c4710366 0x237223ecd891b9a) (w 0x13a40744907929e 0x6cc22083ed0bd2 0xfb6238837b0086 0x2a941528d4b0bf9)))))))))) (q (q (q (q (q (w 0x240445b494f862e 0x362463f8c971922 0x2f9c4804a3d854a 0x299e3aa89150ea2) (w 0x2a9451e81e51951 0x18a43878afb129e 0x24cc4b28639129e 0x11c41f682630bd2)) (q (w 0xfb61bd80430366 0x11c618981df1975 0x18e6487842d120d 0x13a451782891bf9) (w 0x80c65c85e901fa 0x28f618981e103ba 0x1cac040828914cd 0x18a4387891101fa))) (q (q (w 0xc4c51e8b150dd6 0x10c1bd83ed0516 0x1c48f40438366 0x1c64c437b8176) (w 0xcd41f6c00d03d2 0xa2c142836b06b6 0x31fa19ac14909ea 0x279a375cb17050a)) (q (w 0xc3437589e78c52 0x177c14583350606 0xcd602181490a32 0x10b443f8a650f1d) (w 0xf3c55446eb9262 0x36cc0ab887e947b 0x299e0ce81990126 0x29963cc8a651131)))) (q (q (q (w 0x123a554c93514cd 0x279a569c47f077a 0x177c0214afb8a36 0x3f40d98aa8963f) (w 0x249e1bb89269653 0x276a59dc3a71476 0x7ac2408b3b00ee 0x13a407e89dd145e)) (q (w 0x178427480e90bc2 0xc5c189859e9697 0x2ca42f084e91696 0x2c7c19a80430366) (w 0x134437584d48b3f 0x299c548863d0d86 0x17742fc8ada8dd7 0xbf4237847f0a16))) (q (q (w 0x2c7c0218b2985fe 0x11a42ff4b4b8b3e 0x117c0f1835b0ade 0x39c61282b917c2) (w 0x78c1ad8c2a88d3 0x2d5c222891896af 0x2b4c1c6846d08d6 0x11a417f898d0bc2)) (q (w 0x4b413182fd1696 0x10c2f0859f163e 0x305c2874445866a 0x28f4663447788ee) (w 0x28f66668bb31b12 0x11de2f084e908ed 0x2b4c50f846b0ae1 0x178451e835f08ee))))) (w 0x11141898317061a 0x2c7c19a81b3025a 0x222c59f0086 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,10847144907794660253719),(20,7674741834561635860620),(31,10551947470165694996502),(33,5111620353931892074176886505463833),(40,129660024460957366941220875),(49,9187564044322940010664),(52,708157922834935254932917575702),(90,11677712430),(92,927837191354318991),(93,1026919683100868776),(112,950360688727310483),(116,1117024664487215311),(119,6678496061240477114512),(120,1855553423341944936),(123,124806851911818),(142,101167351980179),(160,123615100178952994481725446),(161,14020354227077756313692),(164,16980517096),(174,222849156487340519047714390022),(182,68915413320611903885770907),(183,102265185861787),(184,125903880405126),(189,9298248970029465772060),(191,121508115734677),(208,716158662482206859),(223,80273610948643),(228,873790146729820294),(229,873792345753075846),(230,873796743799586950),(231,124804368777350),(234,14905419600110310195234),(235,873791246241448070),(236,873793445264703622),(237,873797843311214726),(244,107214464712872),(247,2089335797133173826439968242941962),(253,10847144907794660253702),(254,91284746525816695866867752),(258,824254950485901447),(262,8523413684433464967302),(263,1035923583082487942),(264,1035927981128999046),(284,10994520702001000833034),(285,10994736874783114616842),(290,837765199746654346),(291,1053937981860438154),(292,1053944578930204810),(293,1053944579064422538),(299,1135043453593067613),(336,14757656497436332810258),(337,11289920813158069854226),(345,837769598330101906),(346,1089973376620331187),(347,56826413423925238221193362),(348,1089973376486105234),(349,1089973376620322962),(353,503638508511097500995821946896978467684418),(357,127243722429311588778786836),(367,96217939026059),(377,1094501716937040022),(389,247605237042488134778759692312),(391,133602945179801),(402,1116996073896181912),(410,4888513848291723699513466741317657),(420,247606446115881701997610811420),(434,1562782060006162458),(436,23879015370781403396653070),(445,569521333595312034896233693334),(447,14794739153262386675778),(461,1468216364308684806),(462,1468229558448218118),(463,100067236438150),(464,1121528813870399639),(465,614091710252431820915632963734),(466,9150679567226287808662),(471,1035943376841785487),(472,130873009199294454394380330),(477,1026924630164873355),(480,9187559513234917884048),(481,1040445326933237899),(482,1117024664621293736),(486,2028466290842674116885172300431366),(490,12175256455500821782538),(491,12175328513094859710474),(492,12175328519691929477130),(494,936862535705477259),(496,128656552321162),(502,1026919682631073959),(506,4722789854223926640666),(508,71032804635587153615143082),(510,76171219020335037466517712),(518,100949253964441708053258310),(525,936862535503691847),(542,1589841044790116432),(544,1544941851221444679882161518792748099039314679632880730143),(545,9298244509316563935374),(546,314455138428819921914767236495123966844953),(548,131955422773392),(549,932325396946477086),(550,72543260848257847549747343),(554,1522266157712302098),(555,1522279351851835410),(557,1121528813870399686),(559,133055135768722),(564,5132063721132225743673773960618136),(567,9187568535828140843187),(568,9298280542513910964393),(569,56826155056903920744022156),(570,623996742129682637535048351800),(574,4868288390580594797715380348108832),(588,1121531013564825808),(605,121509726724252),(606,16913244316),(607,12987016787982039646225),(612,10551947470165694996494),(619,75264524637584925044097192),(622,194620672491619),(623,194621209362531),(624,194621209395299),(625,1094503917638443206),(626,15705358563),(627,16242229475),(628,16242262243),(631,16644964585),(644,1121529913381683383),(657,13208413748962376736809),(660,931039717589282765553613455432),(661,2434149150677748454006948261855266),(662,7302553858654636807934968194465862),(664,138554908754100),(667,1080992019110232232),(668,1117020816129196200),(669,1117024664621220008),(672,517286689427102108695301729244003095109658),(682,10671538203),(686,2535600816102142132265419658395682),(688,10551974489564368805902),(694,1135039063399415980),(695,1080994218401956012),(697,95),(700,990895283725639828),(704,127007485812883),(705,1117024664419115104),(709,114852565094406983399596124),(714,1878064824006098994),(716,1117024663010214032),(717,564556274700693874521679208582),(719,314451815297921331696545512366285500178457),(731,4192714342501109067042673581198383764789067842),(732,921139219441970303187357696050),(733,1139547611231748280),(737,138555110105330),(738,1117027414004367540),(739,1135041812513849524),(740,1135043461982617780),(742,4722848419710780170254),(745,316949224343182218854402555936),(748,73148535320217264954949770),(760,127006881923177),(765,233104854622302),(766,9298280542513306992820),(768,1053944573828915243),(769,28455207006),(776,14351864145614343323654),(777,13651153631026661179442),(778,14499438098204019736582),(779,14647012050793696149510),(780,14315123789751604543522),(781,14942159955973048975366),(782,15089733908562725388294),(783,15089887040847405711394),(784,4722789852024635015190),(785,3481969),(786,157783073013774),(787,3547451),(788,27717009502),(789,9298276032309361516649),(790,599232499111764944048062873743),(791,3350797),(795,3514649),(796,5111781311528573947086358805356600),(797,932341341543014539),(798,3383583),(800,2744607),(801,4722789838828884672526),(802,3547423),(803,9150404784419448447030),(804,23021327195920747546369346393054758578463501967382),(805,28992077918),(806,13097638680886774136866),(807,96217939001483),(808,50180425894264476946815888659252052002),(810,10884029409635961733186),(811,2028384577127457100133599765872650),(814,138555110105273),(817,20335034462),(819,38689795660247136815333390),(820,1121523863249158325),(822,14647165200672710262850),(823,3088695),(824,1089970077414260850),(825,4722789838828884672534),(828,3547447),(829,114852565058373786857340957),(830,309519165923766777377276010522),(831,3947873480190233624590),(834,37782510797047329315872797),(835,13872496542762679066649),(837,13872496542763753201720),(839,80273610948709),(840,14942313105852063088706),(841,2028448957264014187361744988487686),(842,711649014735487006),(843,1035908187906162790),(844,1089951383434608754),(845,1080944184179867760),(846,15052993570294320398402),(851,3383631),(852,3481935),(853,3514703),(854,113810125013137),(855,3187027),(858,3383643),(859,9298212957725321977899),(860,104575551798932480008347677),(862,3514715),(864,702641815480746012),(866,932341341542989959),(867,100616455315603),(869,3023201),(870,1116972981198831736),(872,1053922586415644778),(875,3383655),(876,35063091988392191935791142),(877,3449191),(878,6715331001493094449206),(880,819754099772031030),(882,3383659),(883,3984978645767281827854),(884,3481963),(885,23112671010142304694982638704911490645419922546710),(886,316941969976585266140543500302),(887,4169401060405050687502),(891,16912711773),(892,11585073225236054728730),(893,13577312604388663763017),(895,35063091961341453690814502),(896,3449203),(900,70729872118832601561677962),(902,68725987041312),(904,1135009369000501275),(905,5111781311226121239412233716981960),(906,5111781311226121239412233716990152),(907,11585118278274758623261),(909,4722929496601989464124),(910,4612231017210527318076),(912,576514084926357584),(913,1040445877024596103),(914,4722929496601989464156),(915,28186771550),(916,837771247530205330),(917,4722789838828884639758),(918,11622025295916583190588),(923,12322934001327489499150),(924,114852675792881974466011165),(943,684627416971264024),(947,131953543463056),(961,23287824478),(962,6420169582762187407393),(979,4722848418613416312911),(980,1026934524561440903),(996,10671472775),(997,114363101986891),(999,819735405792378934),(1001,837749804301860922),(1003,4722929494952654913616),(1005,927821796849270862),(1007,80273610948698),(1009,12080381998),(1011,1080965076914143279),(1012,34760565381055563587575855),(1014,626472622171585122908373622984),(1016,34155069322960886986653713),(1018,1026942225169874967),(1020,10671472667),(1021,10670530575),(1023,1135006073687965820),(1025,123615100291544634567647238),(1027,1002758937318736161087940681743),(1028,16980025497),(1029,16308322400),(1032,13651153631026661310546),(1074,12215181455),(1139,63145348290971402350547985950191345693),(1140,196819561537603),(1141,196819561537571),(1142,125359158337730),(1143,16624574905800796888285198),(1144,2941231),(1145,1630427866859126826),(1146,1058459725644046478),(1147,932357836364963985),(1148,3449209),(1149,837722313356206107),(1150,4908912639373555927299068930474130),(1151,125358017364121),(1152,1693419988130340967),(1153,1035930175721955355),(1154,2892063),(1155,76171477310785256680046648),(1156,14020088512500852293692),(1157,4722789854223926706202),(1158,576527280542302264),(1159,76171477310766563774283832),(1160,576514084926259232),(1161,2892091),(1162,8855473062466563088465),(1163,8855148803293056737310),(1164,1080965077316993168),(1165,3481959),(1166,38689869460746878073749542),(1167,8486326530506415587462),(1168,544999334170386526),(1169,101167352160422),(1170,125358554357963),(1171,8412670174545636278414),(1172,1053969320358043852),(1173,8412670175645416308881),(1174,1360143716006092842),(1175,37783101309046964621795342),(1176,1080949679992873053),(1177,28723642462),(1178,19261292638),(1179,157783073046542),(1180,101167351095319),(1181,12987016787982039588881),(1182,1425454),(1183,1364694044877668374),(1184,1360145915297783822),(1185,91280762353413126405472270),(1186,113812808974426),(1187,100615985512590),(1188,1135043461982617785),(1189,14020088512500382261301),(1190,1657391190910009385),(1191,5111783787408652625982783657197736),(1192,72846193301955953345216706),(1193,11179150264627227738126),(1194,1058442130840871051),(1195,837771247731761298),(1196,2596457950851484390714305753350176),(1197,10671571097),(1198,10671562894),(1199,2596388618048186549763478280167455),(1200,113811198828698),(1201,851267201528725534),(1202,3514721),(1203,4722848418062922276878),(1204,28412708595820634780811278),(1205,3449143),(1206,309514329630138465305336471574),(1207,2892123),(1208,8486322025257252274310),(1209,3416379),(1210,2580767),(1211,707150362641645626),(1212,3121499),(1213,1134987379708313724),(1214,80273610948704),(1215,6862904954082770862138),(1216,1135009373028253852),(1217,896312544523829383),(1218,127007553347786),(1219,12550660243),(1220,3481903),(1221,5866722219609308266574),(1222,8929264565456276480169),(1223,932332544376094859),(1224,41875732786435360079361600762984251439),(1225,824246153252077704),(1226,3547439),(1227,238047421841422),(1228,3416445),(1229,3514655),(1230,113810125045899),(1231,1040456870933225647),(1232,138550545711150),(1233,14315123807345938333762),(1234,1139513520330776700),(1235,87421510426771),(1236,102815008759955),(1237,824241204979908742),(1238,842260551895662682),(1239,1597590),(1240,7651278944),(1241,2892111),(1242,8633913992245169733770),(1243,3416411),(1244,127007553347726),(1245,114363102470286),(1246,108203104070562660382826534),(1247,16913465473),(1248,136350046101534),(1249,16644964481),(1250,136351656714294),(1251,113261375897646),(1252,62871780463815627174445190),(1253,15503745190),(1254,13208413754460270542886),(1255,1044962122311000233),(1256,8633787858466026315806),(1257,8929278060856559296542),(1258,1053905541636317280),(1259,85768349671451),(1260,136354877939814),(1261,28411490926041094410125326),(1262,16711983288),(1263,9298280542513306984598),(1264,94905289007684416478355482),(1265,1116994424628682904),(1266,1035927975893524519),(1267,576527279736995896),(1268,94904624852840169098043423),(1269,113812742193233),(1270,1053956675907190982),(1271,11179190810219624415279),(1272,1116994970222583835),(1273,102266796662930),(1274,29922832695026112912244742),(1275,2170465435547780508135207559380998),(1276,13872528070710057934904),(1277,6862832853051513225232),(1278,9298275992726473170974),(1279,3416435),(1280,11142315338119445266446),(1281,6789090952341408063631),(1282,6789163014883785252999),(1283,92368641532038),(1284,936862535235526815),(1285,93698170950993854387904562),(1286,9150639005139001606187),(1287,8892357580805304344770),(1288,87421510336535),(1289,13208332681418425950255),(1290,113810125013127),(1291,716155363678830688),(1292,13577380161131920498705),(1293,837732759052410931),(1294,13651108582383788974135),(1295,136355885498548),(1296,125358017028243),(1297,648571126053855247),(1298,109411771653779054783848495),(1299,3416427),(1300,38689574254271261716135983),(1301,716155913770188824),(1302,113810125045905),(1303,127008761307302),(1304,9298086821201158496334),(1305,8634008583232654786698),(1306,14020088508102268911676),(1307,101167351906355),(1308,1657393389933256784),(1309,127007486197902),(1311,1026942224767189186),(1312,936862535503962271),(1313,1612398074918617126),(1314,74962293209726508034818248),(1315,115462613680263),(1316,12765709902292852490266),(1317,1914089222441615402),(1318,113812541137055),(1319,16616688732438838669006218255830958086),(1320,87421510361227),(1321,990887036314615948),(1322,136905573728361),(1323,87421577486478),(1324,10671513742),(1325,1507501),(1326,14094508182),(1327,6715263390866586460175),(1328,6715398548333900587023),(1329,8929151952371149709393),(1330,4665340484821531036513649710850070),(1331,5801279234161443524493926792945686),(1332,563016481593081912),(1333,576514084926357536),(1334,4722789871818260496410),(1335,9298244509318241714380),(1336,563003285842837578),(1337,544988887534665760),(1338,13356005721448725102666),(1339,86441664356061815668711446),(1340,5756068777307792465944),(1341,127007687565462),(1342,262466865186225991416331452422),(1343,96218677321870),(1344,596756922039371802006959341712),(1345,114363102093451),(1346,5111781294600513032167596247744543),(1347,990879339733221515),(1348,4722803383716653826077),(1349,1612398074985767010),(1350,106390194929471083222999072),(1351,126455515504774),(1352,16980050077),(1353,5111781294600070310309830171418655),(1354,27918336094),(1355,86441553675596823252877329),(1356,12550865053),(1357,6789090952341408063623),(1358,15200693646216236204092),(1359,4722789853673566847002),(1360,4722911480554212614238),(1361,1950088878576943126),(1362,8486331036855090659496),(1363,131957033582792),(1364,4178636939804150933420323929055254),(1365,2515308503280075497729613917339700),(1366,111611101692043),(1367,30226244894692669781499910),(1368,100617260703910),(1369,1121523315976364201),(1370,1080992019110232231),(1371,12765561280205473407007),(1372,5570617367),(1373,4722803383716721328160),(1374,819750800968704143),(1375,11622025295916583059516),(1376,10671538315),(1377,10551893412126692425745),(1378,38689094629935189449990175),(1379,12349513885),(1380,73148498426729669506482344),(1381,113812742332555),(1382,837755303000883335),(1383,38689094629935189449990173),(1384,1094475876803010707),(1385,1117009269914534038),(1386,101167352135849),(1387,1089973376754573481),(1388,470969905499491962500187657180306317983750),(1389,16711647415),(1390,1540153),(1391,851280396406726710),(1392,4722911480553876996176),(1393,127558852821199),(1394,846779545826828412),(1395,1657454963591094352),(1396,87421241925767),(1397,10671472663),(1398,1507389),(1399,12617965721),(1400,14094090311),(1401,14094033031),(1402,1765467133854670854),(1403,990895282651816076),(1404,6715330994895218917430),(1405,4722911480553876996152),(1406,127008760471591),(1407,62128917282895),(1408,9335079443521531822237),(1409,1666456664415027250),(1410,127558852821161),(1411,55011991501157942717718582),(1412,9298244509318241714379),(1413,8412566572510404124811),(1414,127008761258150),(1415,15975560463055398887450),(1416,14094483479),(1417,1121530463808970936),(1418,1135044007845879977),(1419,16980582641),(1420,499769),(1421,10671570959),(1422,8560329705972183711912),(1423,4929078667499027040361361243889689),(1424,8929264565456209174663),(1425,1040456872140914830),(1426,136904500150466),(1427,16711647385),(1428,626472924439937995221358796950),(1429,1139547610493149365),(1430,4722888963654916227154),(1431,1612416766616059942),(1432,5719067175281458667542),(1433,101716369547318),(1434,10671595667),(1435,10551947455322220896270),(1436,711654512695975969),(1437,1040456872476926094),(1438,455617247536057157522909552654),(1439,13651153627726985224245),(1440,125359158288584),(1441,1121528813870244045),(1442,1896072624640639014),(1443,113808983597131),(1444,851282596369686674),(1446,13208332681419164295238),(1447,900812294048522374),(1448,8929151935873978343439),(1449,238047421874190),(1450,16242073746),(1452,1089984919344660615),(1453,8523413689381267292294),(1454,873796744135131270),(1455,1035943376841785478),(1456,8633913992245169840270),(1457,87421308977242),(1458,599232499111764944048062873734),(1459,87421711663243),(1460,9187505483235139797134),(1461,1040432681274695830),(1462,7158124910807975280774),(1463,15369437304),(1464,576512432504389670),(1465,11437499272096421175334),(1466,15369625702),(1467,125358487232654),(1468,127558852665510),(1469,13060772240176380764199),(1470,1360130521329614865),(1471,127008760782983),(1472,48060188423039454460649489),(1473,8929305058264664907793),(1474,7158165463547197513866),(1475,1035927976296177703),(1476,1121528813870399654),(1477,1427417850506677007530128195947216313386287135),(1478,1040445877024710791),(1479,13651113095330943262770),(1480,72544146377539579370864806),(1481,711647911263723535),(1482,927828394320977935),(1483,13577380161131920351249),(1484,4722789847075960176654),(1485,38689094571364202219560982),(1486,4722830405312002252814),(1487,102815008792726),(1488,47524079486250547640262190856686264342),(1489,106390195055573523063111709),(1490,12987016787981905813536),(1491,163425616307353245215308726278),(1492,133052651946000),(1493,32342123247850964247633937),(1494,125356406595719),(1495,8412589094907325833362),(1496,837768498281513018),(1497,98967590600794),(1498,96217938993287),(1499,133055739748507),(1500,810742502202261534),(1501,127008760971335),(1502,1080977169931051089),(1503,1134992874514653275),(1504,716157561896435770),(1505,945869183727558791),(1506,12282224782),(1508,837755298839748666),(1509,91819892392071),(1510,282281160255261575416230772770),(1511,6774904225824438227951665614864398),(1512,102266325909520),(1513,788217355763310608),(1514,824246152782233734),(1515,100617260753031),(1516,824246152782291087),(1517,599219503048415525505760116879),(1518,109412078534791),(1520,16644677784),(1521,138548934877277),(1522,9298248997517256466510),(1523,9298248963432396005392),(1524,1089939837421527130),(1525,6936818046562083356826),(1526,56826413423925238221193367),(1527,8486321992267675230262),(1528,6715263404610951700495),(1529,11745353863),(1530,12550865077),(1531,828755250437603476),(1532,107214464737452),(1533,8412557566959477219471),(1534,16712007861),(1535,8633787863964255625246),(1536,102816552026166),(1537,1044962120163614886),(1538,1062978720112394410),(1539,9187577558973266985127),(1540,5111783787408652626005323712725159),(1541,1582191371073917348503010435743750),(1542,13577380165530571079783),(1543,1085466476847177758),(1544,711627570298839070),(1545,104576031423286146071388186),(1546,136355549880488),(1547,16108036281),(1548,13355929156955920621615),(1549,1134993974026280990),(1550,1121523315976298665),(1552,136901480038566),(1553,101167352037535),(1554,134704335896755),(1555,9298212923638247186507),(1556,8929061902373466046630),(1558,101167352037529),(1559,101167352062105),(1560,851272699154243614),(1561,132503232036894),(1562,1121498023584841758),(1563,129203220398110),(1564,136901748301977),(1565,132503366434870),(1566,8855364996965891448886),(1567,100067638911030),(1568,7600878300365559554063),(1569,716156463526002742),(1570,87421443252359),(1571,125358017028231),(1572,128656552321179),(1573,1134993977985957921),(1574,6715331001493094588470),(1575,13208386729564038815782),(1576,9298086833846011830353),(1577,7600761199081552486428),(1578,851281496925184150),(1579,1035926881885814886),(1580,599232499111751435999570624679),(1581,101167352135839),(1582,101167351849095),(1583,100615985537171),(1584,75264635363083714307678375),(1586,75264635363083714307678358),(1587,16242204843),(1588,9150666051479267508390),(1589,98416962224275),(1590,927820695659610193),(1591,96217938968721),(1592,9187523484988258820246),(1593,828754701017391134),(1594,16980050101),(1595,9150675058121249792105),(1596,125356406595726),(1597,1035953270701809766),(1598,32342344752901634914508817),(1599,1116991675178483832),(1600,101717107925112),(1601,13087727775),(1603,13355924648408021327914),(1604,9298244509318241714317),(1605,12617965749),(1606,101167352135833),(1607,1135043461781430389),(1608,76171477310752275358351477),(1609,124806650757288),(1610,74962256293718160435437736),(1611,8412557571359201657000),(1613,8412526040113757872262),(1614,9298249016208954138736),(1615,1116978477884440669),(1616,2028392006581302911773276692037642),(1618,810742501531066398),(1619,842274295992426526),(1621,842270998262947987),(1622,101167352135827),(1624,1026942225169875094),(1626,16108036326),(1627,1040432681274720431),(1628,69823878640316744065187990),(1629,76171514204273958687506601),(1630,86869069873182),(1631,9298280542513239851177),(1632,11437499272096421175318),(1633,4722789864670293966862),(1634,810742502202212376),(1635,1053941280395296874),(1636,316941063171481532383222816785),(1637,1026919682631098536),(1638,927840490828922958),(1639,140212951860164038754699212614269315203082),(1640,85765866643483),(1641,86443951909967786085179406),(1642,75264524642109965081100456),(1643,1950117466483318798),(1644,8633913996085943459883),(1645,113256879095883),(1646,79167052046361),(1647,14905496164052754554914),(1648,66498447197157976588845200),(1649,8412526040113757683728),(1650,837736057318883360),(1651,702641815480746077),(1652,98967590600800),(1653,711654509138894875),(1654,564555065922452715531917860897),(1655,702645114417979425),(1656,6862891406993494630427),(1657,69518842685763405895426071),(1658,27505239323725785829990414),(1659,927794302950825999),(1660,12987052816779059101776),(1662,9150620988537844391975),(1663,91282533493058972573622286),(1664,109412398870107956040917039),(1665,4612194984015461736465),(1666,232760536037143348928926007322),(1667,708130115585571620661728894993),(1668,122408351372412926619615298),(1669,940872212958198065235281543201),(1670,123315045737123898500644930),(1671,222109000056931),(1672,1117024664487215270),(1673,123617129618052973334986786),(1674,932347937874485393),(1675,87421711753363),(1676,114363101437967),(1677,96217939001489),(1678,1914089222441812010),(1679,871547570758171732196060299281),(1680,87421711687819),(1681,117570471193471488694116358),(1682,4612194984015730294826),(1683,12147990681),(1684,202868284858462),(1685,117570471175457090184601610),(1686,95118293155988),(1687,38689094571355955815202833),(1688,15975236169797300600849),(1689,38689205319406831364472861),(1690,11437526291494759424041),(1691,6288294709540321106910483858055195),(1692,2028404386284037923464322595741730),(1693,16711647413),(1694,114852675792886372848328764),(1695,54104153276174366415478831),(1696,549957784193497929607120731413282958934050),(1697,122406174417886809864421391),(1698,11585037196439035723823),(1699,5111783787408652626005323712716967),(1700,9335174031211019157688),(1701,131957033582760),(1702,76473745650164369345388712),(1703,103916131229862),(1704,86441553765684210439553055),(1705,11142315338119445209105),(1706,73146875104243433854066857),(1707,8117414164280441471121),(1708,309514329740868469344501489681),(1709,131950053400672),(1710,871585957584250582256921067552),(1711,86441664446142054620454934),(1712,579403091215366856953373089824),(1713,7158165463545855164550),(1714,1134986277444886544),(1715,1080949679992332315),(1716,38689094625413994817773590),(1718,206716776947813),(1719,101167351930931),(1720,15571148995),(1721,38689205319406831163146266),(1723,102265185853575),(1724,6863008500583537827867),(1725,6789217056979600720008),(1726,127006680727726),(1727,842259452384034912),(1728,38689869402176441069002778),(1729,106390194929471084095463497),(1730,9298240005716868702286),(1731,8412526040113757782044),(1732,1080962878159519856),(1733,1135035756072149085),(1734,7342811680216845032806332179537950),(1735,57495520299320238845096499909224529946),(1736,1121529913448792245),(1737,125356406562984),(1738,6862891410292029530143),(1739,108203104088588605979025455),(1740,8634004026296579121167),(1741,837768498281324602),(1742,1053910490579599466),(1744,132506386333864),(1745,702640713216827423),(1746,47524079486250547640275727495836590112),(1747,6862837367096501084191),(1748,138554572284001),(1749,8855491099955487432747),(1750,86447494099215536036773902),(1751,510074822127277783924324393007),(1752,43525941701110665885499471),(1753,7600896314764337471503),(1754,111230473275189904399794206),(1755,5111761487559958194503351493967886),(1756,8855265918329013084304),(1757,86441775194167088290963478),(1758,389317259151364486269138759639845025603598),(1759,702614320642777105),(1760,708131022390760917862019489809),(1761,86443767456057091137200157),(1762,6641584554842230366239),(1763,5030423857687925186931353777856534),(1764,702645111263338527),(1765,711654513232846881),(1766,4722875442960160907296),(1768,127558852329543),(1769,810742502202146832),(1770,54408008319310178454085665),(1771,6862837345655286128655),(1772,9297861645066738319392),(1773,9298275991627162722397),(1775,98967321976944),(1776,711652310518079505),(1777,711652313672720417),(1778,927820694115704847),(1779,7600761203479598972961),(1780,9297843639464321851425),(1782,8855139800492855271457),(1783,8929075414271926919334),(1786,6789212565475876470904),(1787,8929075406574271570034),(1788,316950433453554853059087794257),(1789,103915124400218),(1791,34231393810884068181906870472183898134),(1792,8486448143090188738710),(1793,309519165923789295375412879377),(1794,9187577558973266985128),(1795,9187577558973266976936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577453,get4 s2577453 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577453 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17842748b2901d1 0x11dc18b80e888ef 0x2c7c274859f088a 0x111619a80430bc2) (w 0x3f417e846f1c01 0x11a4700446f8dd6 0x178455480fd05fa 0xa0c5de446f88de)) (q (w 0xc34189847d1222 0x10c0d9812d08de 0x11be2228b1f066a 0x2a9470385bf0571) (w 0x2a3a23bc12115ae 0x301c612847d948e 0x98c23b82fd05fe 0x200c0a0878888ef))) (q (q (w 0x23ac47484650d3a 0x35b421b851b1242 0x2346e3893114ca 0x1c3c339872b1522) (w 0xfa439386db0c52 0x21020a0c91114d6 0x11a423e44659792 0x50407e82fd05fe)) (q (w 0x4b423b82630bc2 0x2bec53241418366 0x11a65358dc71262 0x3ac2348361030d) (w 0x18dc3398131027e 0x6cc53584a11266 0x1dc66984648263 0x38c06c841d0316)))) (q (q (q (w 0x15ac130891f07c2 0x23f41bd80050016 0x12842f085ff09ee 0x2ecc544879684c3) (w 0x9841b0835f06f6 0x108c09880fd143e 0x24cc4888a6b1336 0xc3418182630366)) (q (w 0x11bc0a083170626 0xcd40218b1f088a 0x1ed2021c0430bc6 0xc5c28441318e1a) (w 0x4c609887c68283 0xa2461842618086 0xdaa1bdcadb066b 0xf860218335866a))) (q (q (w 0xc3418982831771 0x3784399804307c2 0x10c09682611b96 0x37841bd873284c3) (w 0x37e4267437b9b96 0x1dfa1f0c93312ca 0x11163da8a911512 0x4b4130804306f6)) (q (w 0x177c130437b862e 0x11be5488dca88d3 0x11de6f082830e65 0x11bc021844504c1) (w 0x1f02222c261025a 0x17fc0ea85690a4e 0xedc25083e90d22 0x1e943d784d514d6))))) (q (q (q (q (w 0x93449989650f72 0x16a42d7835f08ee 0x27e44f3890d1772 0x1114181830d0626) (w 0x11a43e186290e1e 0xdec3e28261025a 0x10dc2db40438086 0x29ac490870f0866)) (q (w 0x4b628d862914e6 0x3622130c47109ad 0x331a1bdcd2706ba 0x370a222cd2706ba) (w 0xa4c36782fd0c8a 0x1e6c259868509a2 0x11a642588d9088a 0x11be00881c91841))) (q (q (w 0x340f480bb000e 0x372a238cd2706ba 0xd9a23bccc506b2 0x244c198447d861e) (w 0x135e253815709a2 0x8cc1b5833d0ed6 0x10c3b2877d0eea 0x8cc26b45098bca)) (q (w 0xd746fd8bb10ffe 0x369226bc33d1a4e 0x323414982f31a8a 0x1b3c32286270236) (w 0xcf426b86f709a2 0x1794284836b08d2 0xa2c144864888d3 0xbfc17d80fd0526)))) (q (q (q (w 0x11a62f284690406 0x96c397828908ed 0x349c671447786d6 0x135e0da8da30e96) (w 0x1bf438f8d0b1471 0x2ec43ff82330762 0xcf4693844506f6 0x135c147836b04b6)) (q (w 0x30b2284c36b04b6 0x11dc23e85090406 0x11a40da836b04b6 0xa42234c5e50086) (w 0x1a143ce447d84be 0x2b6a284c8df109a 0x2c3c367456985ba 0x55c23b84d11322))) (q (q (w 0x1df43b584a71ab2 0x1cc22b5c0430eca 0x249c21045718d0a 0x6745d080770b3f) (w 0x191407e848b0a16 0x353c36782fd0bba 0xd9c26882cf05ba 0x2b6c238825b0dee)) (q (w 0x11a44c6856b13ba 0x16de1678c8c8917 0x2b6c238825b1b0e 0x27742b5848b035e) (w 0x1cba245c469131a 0x1dac6ac856b851e 0x256231bc7650efa 0x1ffc338833d094e)))))) (q (q (q (q (q (w 0x349c1b5835d1bf6 0x1bae5ca8dbc8c93 0x1c7e3c481471081 0x3f417f8a810dd5) (w 0x1344367864500d2 0x98c54986490dee 0x11a431b848b131a 0xd741b546eb8086)) (q (w 0xa3c3758da309ae 0x11a44c680430c6e 0xf8625383e08c6f 0x1ddc3bc876b0b56) (w 0x31fa375c77d0ef6 0xd9a324cd270c92 0xdac12d86490b6e 0x1ffa2dbc0430dd6))) (q (q (w 0x37ec6488c7f07c2 0x1e7a1bdcd2706f6 0x312c37b87a10e3a 0xdac19e825b06f6) (w 0x18dc37585b7035e 0x11a44c680430916 0x14bc23d89de86f7 0x8cc5b843e188b6)) (q (w 0x2ec466381eb08b7 0x349c1b5835d1852 0x1e6c6a9878888d3 0x29ac4ca84b30e62) (w 0x204321448b8c96 0x214c3d18757028a 0x2b1c662448b8916 0x2774238836a8b6f)))) (q (q (q (w 0x190e2a9871a8c6f 0x18fe31f897313c1 0x1ddc3ba8e030e5d 0x341a375c7650efa) (w 0x1cbc0da876b126a 0x18da38dc0430eca 0x18de69385fd044a 0x23a64ee8c091851)) (q (w 0x2b6a489c4890e35 0x1d641418cc506b2 0xa2455282930d0a 0x2f43b2877d08ee) (w 0xd9c1678aa488ef 0x2b6c144828308e2 0x98c4ee891308ee 0x2862238c37b0086))) (q (q (w 0x135c32444778a36 0x19261b5835d0516 0x17943248b391bb1 0x36e2324c4710e36) (w 0x1926324871b04c6 0x36ea38dc035041d 0x37243ac86851272 0xa0c14485b69227)) (q (w 0x2a9462c8c288b6f 0x249e1448ac8923f 0x19241bd82630bca 0x1cbc63e876a8c93) (w 0x10c32487650eea 0x18fa2dbc0430b6e 0x16dc3ac8913028a 0x10c3b2877d0eea))))) (q (q (q (q (w 0x28a45d845b78c92 0xdac19e844506ba 0x154c60644458526 0x1d5c31fc74f0ea2) (w 0x2a9415484449227 0x2a82222cc2f04c6 0x1ffc45b89358aa6 0x37d405d8d89198e)) (q (w 0x24e61318aa50552 0x16dc324837b0889 0x23443428798888b 0x1a143cb49599092) (w 0xa4c05d8bb10ffe 0x98c55282a9050a 0x1a161bd84451672 0x11dc3ab85710e79))) (q (q (w 0x18a437886850a12 0xa4c4ac8471150a 0x111459c8263154a 0x11162db8c2f06f6) (w 0xa3c1b5825b1271 0x19241bd84450512 0x234c64e8b8e888b 0x3b409e447191b6)) (q (w 0x323415c82f90a13 0x11a40ef8c29043a 0x87622285b70c92 0x8743248b390915) (w 0xdec1318445124e 0x1bf421d8a38843b 0xa241d887c10e66 0xdac19e8c311866)))) (q (q (q (w 0x10c3ad82331a4e 0x1eb42f287bf0f8e 0xbcc646437b843a 0x34141e787b30236) (w 0x17943df87b519d6 0xdec3bf84b3068e 0x1d6c2f287bf0466 0x8743d687c70086)) (q (w 0x263410e8c7285e7 0x1c743e2444585e6 0x1dfc25983470912 0x1d6c17987c3088a) (w 0x8743d687c70086 0x1efc6b78a2885e7 0x1eb4021875b0bca 0x1f1c1bd877f068e))) (q (q (w 0x30ca1bdc21d0f5a 0x24843e044459a4e 0x18dc3e289fd088a 0xdec3e180430eb6) (w 0x11a610e82f30f7a 0x2ce414782890a6d 0x16a42ee848d09a2 0xd1c38e85f50f8a)) (q (w 0x1c64234877f0966 0xdec3e186290d86 0x1d6c3d687c705e6 0x331210ec043043a) (w 0xc54189830d050a 0x1baa179c043043a 0x33143ad85e50506 0xc541798313061a))))))) (q (q (q (q (q (q (w 0x1de2179c043043a 0xc0c179837b94d2 0xc543be83170ef6 0x1daa10ec043043a) (w 0x3314141872f1b82 0x266c548830d0626 0x10c3ad87651266 0x8741b08aef043a)) (q (w 0x3724544876a85e7 0x10c17987590eb6 0x122e2ef821c88d3 0xd6c246c2891b0d) (w 0x368c1b58a5b0f2e 0xfc3c84571835e 0x358444d45b794ee 0x19262f0821c8c6f))) (q (q (w 0x65c07e8a370665 0x1a1666985b70466 0x1a143c48a891081 0x189c499899b0c6e) (w 0x11a417983150c96 0xbcc10e85710c92 0x11a22b8c469062a 0x26143d946378912)) (q (w 0x2b3c2c28c130796 0x5243da84a919d6 0x1af4179877f0f5a 0x8742f087bf1266) (w 0x10b453946498ae2 0x3462342c7c10f66 0x34cc567826d0846 0x31a43da81eb0952)))) (q (q (q (w 0x192c4ca86490d0a 0x1f142ef898d09d2 0x17843df82330c6e 0x1eb42348315043a) (w 0x18de17985710efe 0x114c281833f199d 0x126c1e985190662 0x1ed40a484a919d6)) (q (w 0x8cc3bf87b90f5e 0x1efc4e982330a92 0x189c49986bd0bc2 0x1b6c54a8a270c96) (w 0x122c3d687c30e4e 0x87417986370f7a 0xd6c65243d38ae2 0x1f12245c36b06be))) (q (q (w 0x18a424486f108ee 0x18dc1e987bd0f82 0x15c424587331672 0x8741798469062a) (w 0xbce18b8a98843b 0x13a41f08ab30881 0xf4e10e85e70bd2 0x179c1308b15129d)) (q (w 0x10c131877b07a6 0x325c6464261843a 0xc545b782850516 0xf862a9872487a7) (w 0x1c6454c8ddb0285 0x239446e88d70c52 0xc542f483d30912 0x1dea0a1c21d04c2))))) (q (q (q (q (w 0x361a130cdc905e6 0x2b6c1a6834f162a 0xbce18a8c3913ba 0xc541798a990f41) (w 0x10c0a181af04c2 0x2bb438e4143843a 0x2a6410e42618ef2 0x12cc2f3826085e7)) (q (w 0x1df410e82f30eb2 0xdea130c1430086 0x98418181430bce 0x50e021877d043a) (w 0x50c18a8a991bb1 0x8942884261843a 0x254c13442f38406 0xf4e3cb8d8686f7))) (q (q (w 0x2ce2220c9151471 0x50c13083151532 0xd3c2464469843a 0x2a643cb836b069a) (w 0x9840d78469091b 0x178c10e8143062a 0x2ce40988143843a 0x10c3ad83151532)) (q (w 0x329a130c143043a 0x178c1304469862a 0x8740a1875b08d2 0xe4456940438086) (w 0xbf415485a30176 0xa2c0a08285024e 0x34fc55241418086 0xd741458bb1198e)))) (q (q (q (w 0x98c563836b067a 0x31740b989468287 0x49c17f820f0006 0x5040a1826315a2) (w 0x50614580430bca 0x317c56382b918b5 0xddc1ef8d628287 0x1bdc6778a6a843b)) (q (w 0x50602181410286 0x314a0a1c1270345 0x29ac4888c510966 0x1684179426199de) (w 0x1cc421d879c85e7 0x11a651a889c87bf 0x308a2b8c1611339 0x50402189190432))) (q (q (w 0x264556414184c6 0x168e2d589208b43 0x379a31bcbd91789 0x19265358ded15fe) (w 0x504021811d0c6d 0x1a1662e89aa8283 0x68c0d3805715a2 0xf44c946eb8226)) (q (w 0xae41688381131a 0xbf462e8d630c5a 0x68c0d38057023a 0x26aa375c6eb0226) (w 0x68c0d38057023a 0x50408986eb188a 0x2f52089c04304c6 0x50a0a0c04318be)))))) (q (q (q (q (q (w 0xd742bc414382c2 0xe2c25c80070af3 0x116424780f9070e 0xc5c18a830d15e6) (w 0x48c0d38c5f0626 0x10c08981430282 0x48e672885081f3 0x26aa0a0c5a50a25)) (q (w 0x50e02b80b70b02 0x68c0d38057159a 0x3e40218263024e 0x1410786c68717) (w 0x69c02b817288b3 0xe2c22c81270346 0xc4c021826301f2 0xe8c36340f98226))) (q (q (w 0x49c31b82b108ba 0x3e40898317062a 0x116431b438b8086 0x10c13180f90716) (w 0x228207cc1130626 0x23943d088e111ce 0x5840d1438b90a2 0xe8e62f81270bb2)) (q (w 0x49c0d18143034d 0x3e402182631642 0x116431681a68b4b 0x98c2d28459824e) (w 0x3e408983130086 0x18da375c28f0b4b 0x18e437646fd98be 0x160423f8395121e)))) (q (q (q (w 0x1dc37b845901ca 0x49c31b81a3034e 0x3e42d286eb0dfa 0x44c18183170626) (w 0x1d4a07cc04304c6 0x45451545a596a2 0x1bae0e08cde8c73 0x31ea376c2891bbd)) (q (w 0x131c20647af916e 0x13162628dba881b 0x3ba188c31118e1 0x77c65f40ef83c6) (w 0x249e2618a8c921f 0x3032031c53500c5 0x130468f49398c16 0x251e3068d828983))) (q (q (w 0x315223bc60b08ed 0x13b4295494f85aa 0x195e0e186568a57 0x34e24a9c1c31941) (w 0x21640ae4959838a 0x26460e28a4e82bb 0x30224c9c4cb1735 0x131c66149d393ba)) (q (w 0x27e64ee8d4693c3 0x29aa265c4cb1a5d 0x18344934a2b8c12 0x130e2618946924f) (w 0x304a4a3c6091a79 0x181c3eb4a37898e 0x28f62638ad88faf 0x103a263c4c71991))))) (q (q (q (q (w 0x2f6c0d34a47885e 0x232a527c9870346 0x2bca238c8dd08e2 0x293c07c4a6596aa) (w 0x3e42f38043024e 0x1d14254873081f3 0x1cf40de8764949f 0x91e12c824694e7)) (q (w 0x2272540c30d18e9 0x22643a288a108ee 0x18b4189811c950b 0x116609381a708b2) (w 0xc5456983910021 0x47407282830512 0x116459085d90286 0x69c02b8a810bc6))) (q (q (w 0x1a121c8c1270346 0x68c0d38057023a 0x177c1c8411d824e 0x3e408e83170723) (w 0x22aa07cc2630086 0x155c0ea45d98aa6 0x1a1614787468c5b 0x2fd2544cd2112f9)) (q (w 0xa2c1428ce9061a 0x2a4e4738892951b 0x1c72550c98d1231 0xab46554aa9895a) (w 0x279c534862a955b 0x1dd40d8874e9567 0x1cc60d887309593 0x22bc45986f70e39)))) (q (q (q (w 0x6b459b4acf9162 0x228c3d1808115a3 0x19fa569c7c70eae 0x29e43ad467f82ae) (w 0xd3c1a68c7e94f3 0x2b661ac8ce895af 0x31fa53bc1ab14ed 0x6ac3984b0f86b2)) (q (w 0x34237473194f2 0x2c540f48df5000e 0xc5c4ee85cb069a 0x442cd446f84b6) (w 0x2c561b38c29000e 0xb3c16e80630bb9 0xdcc32a4063862e 0x34042a381fd07ca))) (q (q (w 0x16cc2a982331472 0x18ac293851b0a4a 0x1bc44f3890d1ada 0x2a5451386290e1e) (w 0x24e20fec6031312 0x13ac5e645b38aa6 0x154c680894d1296 0x252e218892e8cab)) (q (w 0x2c7e3cc814d1131 0x22bc45685a31151 0x415045a39166 0x279c5598c768543) (w 0x17cc256817a9567 0x5ee2f98be90bee 0x13cc649899f1915 0x17de13c827b192a)))))))) (q (q (q (q (q (q (q (w 0x2ce43a38dbf0f6d 0x2ca655989069643 0x1f0259bc27f0169 0x9e45874b4b952e) (w 0x3622587c36b04f6 0xdac13d827906b2 0x22cc49a88aa96a3 0x24d645688a91162)) (q (w 0x254a594c3031651 0x1744109804f058a 0x140c2a185450be6 0x1b5c372899911f2) (w 0x15ec37886f30dea 0x146c2a984db0b56 0x20744098819102a 0x1b5e40b880f1036))) (q (q (w 0xc9c36b80f91269 0x140c0118aae8dcb 0x1bce0d587928047 0x69c4c38b55075d) (w 0x17a437243af824e 0x2cc1d746e58bce 0xebe3728127034e 0x1ebc66385b31b11)) (q (w 0x1bc45fa86f584f6 0x2eba407c2790c52 0x7ac17d82ad054a 0x234431584db0a06) (w 0x231c43e88df11b2 0xab639386db11c6 0xcec0d880fd1661 0x325c56b875505fa)))) (q (q (q (w 0x8a4461827b04fa 0x1f1426d85530a8a 0x2374467877b11ae 0x9e4156880f11c2) (w 0x2a5451383af0dca 0xebe13c86f4855b 0x32442e8851b18ad 0x1c3c37282791b12)) (q (w 0xc4c18683030c52 0x1b941568c81055a 0x168a156c5e90bce 0xc9c15786d701f2) (w 0xbfc10c836b15ae 0xab418a8c8d0236 0x146c26d86d88b47 0x36246488c97116e))) (q (q (w 0x7fc63f8cc70ce2 0xa9414985a304f2 0xabc08d82ff03d6 0x17a41568315191a) (w 0x30a410c891e8237 0x362469483ae855b 0x9e413d82631342 0x168e08d85ea875f)) (q (w 0xbe40738af10a09 0xb3c61482b903d6 0x1adc57683b08573 0x3e445546d790a6) (w 0x1bc432586d70b66 0x10ec6b246d78c52 0x49c54b87c68db3 0xbf4451877d01fa))))) (q (q (q (q (w 0x9f4154830f0eae 0x192c3228853075e 0x49c54b87be8dcb 0xbf444d877501fa) (w 0x9f4154830f0c7e 0x1b942d9884b075e 0x191437886d7016a 0x168c08d864b0c52)) (q (w 0x19541a283b08b67 0x2a5c3de463f8466 0x22643b980fd024e 0xaa4187874d05fa) (w 0x18fc05a87af04fa 0x1c6432287eb0b12 0x192c31486230dd2 0x234442488c90bf6))) (q (q (w 0x16ce2d1811b0b66 0x2d41d8c2330761 0x3f40938b4a8c7f 0x1d4417e889d0eee) (w 0xebc13e82a9061e 0x2bb41d8430f909a 0x1914469830f016a 0x46c2d9884d0c96)) (q (w 0x7f4464430f8b46 0xebc05a8afb1092 0xc34181811b05c6 0x2f143e041fd861e) (w 0x2d44a080770102 0x2654141875104f2 0x234c4268d890c96 0xc3c186831303fa)))) (q (q (q (w 0x327c39c41fd8236 0xcf431f430f8f42 0x2144325836b161e 0x340427e8b70875f) (w 0x9e42bd80b5141a 0xebc186831318fe 0x188c3748719061e 0x154c42885fb0c52)) (q (w 0x233c47288dd11ae 0x13020fec11b03fa 0x9f439e843b087a 0x146c08980b51082) (w 0x32343b281ab1086 0x1eb412d8367059e 0x21243c4811d06d6 0x1e4a089c11b109a))) (q (q (w 0x87413088af1526 0x26dc0bd85510a9e 0x18a454a86270e32 0x2f5c13e826f0c96) (w 0xb3c6468cad154a 0x37bc12d821906ce 0x139c0fe836b067a 0x7f42f281130236)) (q (w 0x1df407e8a768227 0x1f1c15c8c8d05fa 0x191436d811d06d6 0x23443d1864b0e4e) (w 0x237c31585e510a6 0x2ca40fe811b0226 0x3552089c1fd0bca 0x248462b417b83be)))))) (q (q (q (q (q (w 0xd64156827b1922 0x46c089836b06ba 0x9841818ab284c3 0xae61ac82ac84c3) (w 0x2ca408d836b16a2 0x7f42f2811304c2 0x192c313838a8227 0x2a544db86290e32)) (q (w 0xdaa130c1130236 0x228215ccb0f0572 0x1f1404081b10992 0x9e43aa80b508b2) (w 0xc4c63f877b0506 0x98415c830d062a 0x46c428864b0c8a 0x44e0fe85e50226))) (q (q (w 0x1efc3998d030f65 0x9ac0f58c688237 0x2e54274864b132a 0x210c1a38ace83fb) (w 0x2632130c8b30f26 0x1bdc33e42b98626 0x1edc4558145061f 0x36da1c5c7931086)) (q (w 0x1efc39987b30862 0x51419743af972a 0x11ec289443d868e 0x78410182251972) (w 0x139e1b5825b1232 0xa246638c910c85 0xd3412d833d09ce 0x44c2f484e906d6)))) (q (q (q (w 0x153e14484e68a27 0xdac1a686ed09cd 0x144c2a787fe89cf 0x17a41a684e909ce) (w 0x139e1b5825b0226 0x116e3d6845b0f7d 0x1d946d981ab1679 0x366413545138f12)) (q (w 0x1e7a1d8c9950762 0x192a0d5c7790356 0x3a422d85130762 0x3da1d8c0b509d2) (w 0x3de074821d0786 0x1f0c3bf8aa90f69 0x239c43f421d8f8e 0x9ac04988910f1e))) (q (q (w 0x26543138719136e 0x6ac3258629152a 0x3dc10e85131bfe 0x323465680fd0762) (w 0x7ac10582cf129e 0x2a8405a8def06ce 0xdac19e825b09ce 0x2f0a07bc113023a)) (q (w 0x69c31b814316aa 0x50e09389870346 0x46e3e0811b0f8d 0x3dc05a831303f9) (w 0x17a427480e90286 0xc3418184750226 0x98207bc0f70626 0x3dc0d5c0b501f2))))) (q (q (q (q (w 0x22cc1c588ac81ef 0x3e42f2811d03fb 0x15c566421d816a 0x143432e85a684c3) (w 0x117436382b108fe 0x69c02b82611356 0xe92130c1270346 0xbde1d3851505ee)) (q (w 0x212c41f8d030e79 0x87413081fc8717 0x17942f380b501f2 0x44c2fb811301ee) (w 0x22046d888ac81ef 0x6c426541fd9156 0x7f4448877d0eae 0x9645568473027e))) (q (q (w 0x2bbc148811b04ba 0x3e40a18313061a 0xd442f4836b016a 0xc0c186831308ea) (w 0xd4427480e906d6 0x3dc08985e90bce 0x149c30d8d408287 0x1744118822b0656)) (q (w 0x3fc4a082690336 0x1c3c4ff83030206 0x2cf439589950c8a 0x16ac3258629152a) (w 0x22e446a877503fb 0x8762e687ef10d6 0xe2c10e85cd1591 0x214a10ec0b5172a)))) (q (q (q (w 0x241c10e88d90b9a 0x13a40748b950236 0x2d407b83a309f6 0x50c55083150606) (w 0x166420c411b8226 0xc541d380e90a96 0x96653487c2843b 0x1db44578cdd03f9)) (q (w 0x210c452885d0fc2 0x96418a84fb016a 0x3e41d18aa10606 0x2e541818907016a) (w 0x2d4550811b043a 0x44c07b81430746 0x228c0d884c683fb 0x1f1c448877d0eae))) (q (q (w 0x46c10e81fd10a6 0x3dc1d18aa1062a 0x2ee208dc1430226 0x265a0fecc311916) (w 0x3a4442864b0126 0x37bc6498b1503d6 0xa0c15c836b06b2 0xc34648890c843b)) (q (w 0xa0c0fe821d0606 0x44c15c83a30236 0x46e0a180b501ee 0xeb460b81410601) (w 0x69c4d58af30416 0x47462f81a302c2 0xebc3e0411d824e 0x210c6d788aa8283))))))) (q (q (q (q (q (q (w 0x228c0d88cf4843b 0x214c35b877d0eae 0x80c1798ab084b3 0xe1c49442619232) (w 0x179417b853b078a 0x37ec33f8cc68523 0x872179c33d06ba 0x3e413083130522)) (q (w 0x96405a81130bca 0xa440a08b95062a 0x179408e82610626 0x2eaa12cc0b50226) (w 0x1ddc3a8889d0362 0x50412c884d11a6 0x98418a83130522 0x44c08e85e5016a))) (q (q (w 0x166c05d82fa8283 0xdac094812106b2 0x13ec5ba8291074a 0xbca094c2830512) (w 0xd645d88ccd0126 0x1b9a0d8c28306d6 0x2ecc2a98093079e 0x36243ff8cc7199a)) (q (w 0x4a40d8830d1762 0x504144828303fa 0x2d408d85e5023a 0x3de07b81130286) (w 0x3de07b85f70225 0x3dc40d80f91161 0x22ca07bc1130bee 0x2b1a089c81d01f2)))) (q (q (q (w 0xa14674811b861a 0x6ac07c8a8c823b 0xa2c07c811d01ee 0x224a094c0b501ee) (w 0xd1c11983f5029a 0x210c08987931156 0x179c2f280b501f2 0x3e4145811d0252)) (q (w 0x5ea089c0f7016a 0x9fc089411d8626 0x44e2f180f781ee 0x1edc4a082831445) (w 0x26544218ce91156 0xab418981298c96 0x3e407b8a8108b2 0x3dc2f08113016a))) (q (q (w 0x50e56a8aa48283 0x50607b85df0281 0x29e43bf81b70e65 0x25bc51b417b8e62) (w 0x6ae0a684a9174a 0x331c33881eb189d 0x33443da41b19852 0xc0c4f341fd99d6)) (q (w 0x1c9c36d851b0362 0x9ec62b8c7f0bbe 0x17840898a8104f2 0x36220d8c0f70282) (w 0x177c08e8a8104f2 0x44c07b81410362 0x44c13f81408227 0x2a0415c81288227))))) (q (q (q (q (w 0x2d41c885df01f2 0x3dc08985e10bc6 0x13a408e8c948253 0x178409485df0bc6) (w 0x4a2089c0f70226 0x12fa089c11304fe 0x28644894129836a 0x110446441418a36)) (q (w 0x106a0d8c14111a2 0x10b420642598846 0xa465268b6c84c3 0xab60b481630d81) (w 0xbce41f8d6910fd 0x4f217bc58916c9 0x177c32e4301940e 0x5ac366438b8b4e))) (q (q (w 0x3484366439182d2 0x7140e385968747 0xebe5aa8b5e874b 0x29121d8c7ed0725) (w 0x10641c3838f07e6 0x10fc1d843c393da 0xecc28243b1871a 0x38607380e087e7)) (q (w 0x321a073c42f0e79 0x145ac441b89b6 0x11660028a648883 0x1062148c0b30521) (w 0x2c2220cc37506ee 0x1c5222dc71309ea 0x161a23aca6f09ea 0x3302263c4f509ee)))) (q (q (q (w 0x3302273c0fd0606 0x2144a5450d8cde 0x14ee0928ae88a27 0x2cc504847b034d) (w 0x153e0888a148a97 0x166666a852f1609 0x1a6a2d1c6231471 0x25c22d9c16902d6)) (q (w 0x1dc497423f847e 0x49405781a88b9b 0x17ee0928a148bef 0x237a314c5730c51) (w 0x228a31fc60b0c0a 0x190e46c8891146e 0x226a32ac783146d 0x181c46e446988d2))) (q (q (w 0x9f405a465d8c0a 0x1cac04187448cdf 0x1dc233fc5731ad2 0xbca363c82d020a) (w 0x126a179c5730cfe 0x24ca24dc57302ae 0x8cc67a467f8ae6 0xa2c6198cc71766)) (q (w 0x1db466e87b68daf 0x135c67446e59bc6 0x1b946938c330dcf 0x173405a46f58516) (w 0x34843278b67177a 0x222444587db02c2 0x252a2e6c5731102 0x2d9c3a380b500ee)))))) (q (q (q (q (q (w 0x25f40b08d210c9e 0x1c4e2b988ad1156 0x19ba38ac3591a75 0x1fc432287471aa2) (w 0x1edc55b81570d7e 0x22b444988ab19b6 0x1bc42be47318ae6 0x19bc63647398aa6)) (q (w 0x1ad43748739144a 0x154c55b866f8d76 0x22ac66d87b70c0e 0x1fb62b988ad1126) (w 0x1fc62b98ac50f81 0x1ad420787fb146d 0x1ad62b983cf0d4e 0x34123c1c5730f05))) (q (q (w 0xf3c2b9814d068e 0x349c2ed848e8ff7 0xa2c67485db958e 0xa141c383f707fa) (w 0x177c25e84b9114e 0x2202407c46b0bca 0x15cc2a986070cde 0x47c09287128cdf)) (q (w 0x19bc51b813f0346 0x224c44088ab115a 0x128440784bd1166 0x1afa337c5e50bbe) (w 0x2adc0ab87471a62 0x22ac66d87b7051e 0x179425088931102 0x1cc444047138cde)))) (q (q (q (w 0x19bc2f284a10e26 0xa3c14286f48e27 0x1cc62ef84bd0deb 0x1cc445987ed1101) (w 0x177c250866f0e26 0x10b44af466f8bca 0x228c46f87c7079e 0x2144b4471391b2)) (q (w 0xf3c1198015085e 0x331c0038011001a 0x2d42ed8ccd1766 0xff4142822504fe) (w 0xe3c1c385e5051e 0x12f423584b907ee 0x29aa3f6c5730bbe 0x2ef2407c5731b52))) (q (q (w 0x57c3eb85cd188a 0x222424781150346 0x33322e6c5731116 0xa0c38a88138512) (w 0x12243b481bd0e86 0x1284448880f0b9a 0x349c37645cd88d6 0x1c541448d88902b)) (q (w 0x2ef41418815091e 0x17342b98721085a 0x179425087ed1b52 0x19bc25c8387097a) (w 0x1b5a247c46b0bbe 0x9fc4e38b950bb6 0x1cc414783fd050a 0xe3c1c384bd0bca))))) (q (q (q (q (w 0x11ac2ef84b907ee 0x1284407438f891e 0xa0c69388128b9b 0x6d40d987430ed2) (w 0x173625e87b30b9a 0x1b5e44e83cf0fe1 0x10b426785a30d91 0x234a2d1c5730dae)) (q (w 0x1c4c25085a315fe 0x123c1c78da90b9a 0x17942ef84a10cde 0x176c25e438f8ae6) (w 0xf1c11282851762 0x11ac2f285df07fa 0xff62f3884711da 0x10b430386b50e71))) (q (q (w 0x12841fe884d1086 0x212c2ef88531082 0x13421fec5e50bce 0x210c3048a471366) (w 0x1cc4147873d0106 0xf3c2ef88530942 0x1eb42f2884b1082 0xe3c2f3883f07fa)) (q (w 0x2f4405a448f8ae6 0x210c3778db30106 0xff43d6848f109a 0x210441f884b079e) (w 0x179c2f284a1071e 0x15cc089438f8ae6 0xe141c184b88227 0x1fea1c7c5df071e)))) (q (q (q (w 0x7d45cc43fd8466 0xd9424d448f8ae6 0x1954455436582ae 0xa3c39d45a39102) (w 0x168e2b985a28b9b 0xa2c142871519d1 0x195669086d08bb7 0x28da337c0df0e51)) (q (w 0x1f0235aca3512f2 0x18fc47246c997fe 0x1b5e2b98aba8c7f 0x522ecc5d91159) (w 0x10b444e46ef810a 0xa0c62b471390fe 0xdaa390c7150512 0x35443db4729859a))) (q (q (w 0x13d458e47319126 0x12ea3f6c4f303c2 0x10b43e044bb870e 0x25d419947f18f66) (w 0x2204306888e8ff7 0x33a43068c7e901f 0x1f1430587c09027 0x283430688aa902b)) (q (w 0x15cc19380b50466 0x22843068892816b 0x9e414483d2902f 0x9f4372481b9012) (w 0x23ce11988f2903b 0xdaa483c28f0dc9 0x197431f42f585ea 0x1d340fa873a8c7f))))))))) (q (q (q (q (q (q (q (q (w 0x198e2b986628cbb 0x2242489c16312b5 0x234a48fc8810c12 0x104c20883cf085a) (w 0x176445949298ae6 0x59c0b287da925f 0x7d467987bc9267 0x232c0fa8832926b)) (q (w 0x36a46ad88b29297 0x1c9e2b9872692a7 0x29b24afc57314d5 0x30443df49698ae6) (w 0x25e61108d4892df 0x174a4c6cbe5111d 0x15cc0cc45d38ae6 0x6762b9819c8333))) (q (q (w 0x134226ac57309a9 0x15cc0cd44d18ae6 0x67e2b9819e8337 0x127249dc5731275) (w 0x15cc269449d8ae6 0x133e2b984ce89a7 0x103a24fc573093d 0x15cc208440f8ae6)) (q (w 0x104e2b984128823 0x276a395c5730e55 0x15cc25f49978ae6 0x26862b98a68897f) (w 0x2432310c5730c41 0x15cc325490d8ae6 0x26ae2b98a948c97 0x2a7a301c5730c05)))) (q (q (q (w 0x15cc33949c78ae6 0x239e2b988e68ce7 0x282a488c5731221 0x15cc35c49db8ae6) (w 0x24762b9891c8d73 0x24824f6c5731659 0x15cc5e749218ae6 0x1c962b98724940f)) (q (w 0x1c72504c57319a5 0x15cc485471d8ae6 0x282e2b98cf89217 0x349250cc5731a05) (w 0x15cc2a04a238ae6 0x28962b98a288a83 0x2e2a3ebc5730fad 0x15cc5154a298ae6))) (q (q (w 0x29962b98b709457 0x35ca534c5731739 0x15cc1fa4a6b8ae6 0x29b62b98d8087eb) (w 0xdea096c5730259 0x15cc07c437b8ae6 0x10e2b9804281f3 0xf82537c57315f5)) (q (w 0x15cc52343e18ae6 0x16de2b985b6948f 0x2e8a034c57300d1 0x15cc6ae4a778ae6) (w 0x2a362b98b3694f3 0x299a4f3c57313cd 0x15cc3244a678ae6 0x3de2b980f68c93))))) (q (q (q (q (w 0x2b82549c5731b99 0x15cc6b44a958ae6 0x2a7e2b98d5e952f 0x812094c5730251) (w 0x2c5c47142058056 0x15ce307860911b6 0x77c29a83210bf9 0xaa46fa4aa1962e)) (q (w 0x23be0fa88ee9553 0x2ab60cc803f19e1 0x134a558c0830339 0x47c34c4905920a) (w 0x2ace5b381a7024a 0x9ac20881eb1ba1 0x11be1a9846e9577 0x1bc426983eb0af9))) (q (q (w 0x134a562c4330d86 0x66a564c425094a 0x24dc0ce4acd828a 0x34c34949378102) (w 0x85c29540d388c2 0x68c0af86988a57 0x1a620d0c1a1188a 0x133a04ec09d0132)) (q (w 0x1de2349c67f12ca 0x1d4c0de8acf822a 0x43434c4ad59a42 0xa243384ae18222) (w 0x2bbe1ae835915d3 0x6f43a9809d1565 0x47c56a8ae10ef2 0x1e7c0dc8ace9567)))) (q (q (q (w 0x8cc5324ab39566 0x1ac422b837d14fa 0x7d4178829b0002 0x2344468a3b119a) (w 0x19e40cf849d0126 0x19fc325899b0d7a 0x21cc021883512d2 0x4fc3e180fd0fee)) (q (w 0xa0c57440438c1e 0x12840c6437d81e6 0x236c338804306b2 0xdf4141828f0512) (w 0x227c5d488190ef2 0x15c0b3805f109e 0x10e3a9804100ce 0x632567c31b0ce1))) (q (q (w 0x22fc1be80c911da 0x12340ba487590ea 0x1b414486710636 0xc7c567406d8f3e) (w 0x2bbc0368874959f 0x10c34c802b004e 0x1e7c3a9877901ba 0x4640878698804f)) (q (w 0x60a015c79f00ce 0x1e7c015837d15de 0x10e47681848057 0x1de43a980270055) (w 0x1f0c0d981b5035e 0x3cc57440279566 0x60c01d8df68057 0xa0c567837d027a)))))) (q (q (q (q (q (w 0xac062813c80db 0x1e7c1418acf00da 0x1f0c0da81af0ea6 0x19c2036c0270346) (w 0x2b3c09e803b1a4e 0x1d4c3cf82830056 0xae01381b5035e 0x238c30484a70d25)) (q (w 0x17c4466403b9522 0x18a43788a69172e 0x2384142860d11b6 0xc541918acf106a) (w 0x20644468a630076 0x2b4057802f005a 0x68434c889f0ea6 0x69c02b807702be))) (q (q (w 0xa3c57f88da805b 0x28c446889f0952 0xb43cf81bb0ea6 0x1b401587c3034e) (w 0x2740d3402b804e 0x1d4c3cf81a302be 0x6cc0de81b90f86 0x9e013802b0ef2)) (q (w 0x67c015c6450c95 0x9e01388ae805b 0x271a017c5510bfd 0x26cc208403b8466) (w 0x2382036c42d09aa 0x108204ec60d0ae6 0x32240c641a19466 0xdf635e8a36862b)))) (q (q (q (w 0x15ce0fa829d0dfd 0xcc22f8c52f1ae1 0xbc212ac25504a2 0x19045614671853a) (w 0x4c00a4641881e 0x2040cd4693801e 0x2124534881e8dff 0x2ab4420487599fe)) (q (w 0x188c30145b78b6e 0x16562ca89aa91c3 0xada519ca4b0c05 0x349c15b4a4b86a2) (w 0x2ace25384d0955b 0x2a62561c3cf148d 0xb543344acf863e 0x2b5618e8d908cd3))) (q (q (w 0x2a72570c6e90c05 0x2a762a986070c52 0x2c72574c43b09a5 0x17a460184e90436) (w 0x2bbe21684d48437 0x19fa578c4a90939 0x219420f4afb8d56 0x28ce1e78a32960b)) (q (w 0x19021eac3e507a9 0x109c34e43e58106 0x8846c944278856 0x12cc36b442b86d6) (w 0x53457846418c12 0x2c3e36e81a295e3 0x268a58ac5ab0e49 0x2d0221ac4350872))))) (q (q (q (q (w 0xef620e841f077a 0xf9210dc5e70435 0x234c4458bbd079e 0x18fc07b4b298ea2) (w 0x15a463040f78bc6 0x2b842a44b2d91d2 0x22740ab884c8a93 0x2a8e551864a95c3)) (q (w 0x1d524e3c29d138d 0x67a598c72f0612 0x10f621e814512ea 0x22fe45f80fd1645) (w 0x28fa1bdc08106f5 0x104a1e4c13d0792 0x1cdc44849758126 0x2d143934a3f9166))) (q (q (w 0x1f0430787b6966f 0x232c50c874c967b 0x1dca50cc8c911a2 0x2d163de88a90366) (w 0x226a4eac9d51151 0x11bc17a4b4b971e 0x2d4660d87b685eb 0x2d5e5de8c6d1159)) (q (w 0x27e25acc3191975 0xc645ac82ff1972 0xbd415282af0176 0xabe3c2880c854b) (w 0x11c218cc02b0991 0x1c9c31187010362 0x25e461441b18c06 0xff43c947858432)))) (q (q (q (w 0x224c45588b31102 0x210a1fec6f71086 0x2d650680b50c1a 0x203e4078b17123d) (w 0x10424bcc6090f8d 0xedc2954a0d8862 0x14ae2f88870876f 0x295e0598a5712c1)) (q (w 0x2b6a237c46f15b5 0x2d965d78b599a9e 0x7fc16982791be9 0x172c17f82fd18ca) (w 0x33325b8c113062e 0xc5c0ff8c610ad2 0x2d925c5c2790226 0x37c42b831713ba))) (q (q (w 0x2dc45c581131842 0xc5c1038b2c96cb 0x37bc56d4b2d8226 0x2cb60898317165a) (w 0x14de1e38a2f0a6d 0x44c18b8c291656 0x31e25b8c5e109d2 0x2dc463082730b7e)) (q (w 0x44c18b89dd165a 0x16f463c4b2d84f6 0x2aa46108c6104e6 0x2d9413d8279165a) (w 0x44c18b89dd0b96 0xdd41bb8420965b 0x10841f7841e96cb 0x326c12d8ada87df))))))) (q (q (q (q (q (q (w 0x44c18b89dd0432 0xf040894b718062 0x142c5b443c183be 0x2d9418b89dd0bba) (w 0x170449589b896d3 0x44c18b89dd16d2 0x77c10783c116ca 0x2a3a1e0c03116e2)) (q (w 0x80c48c49b98062 0x76a4dcc9b9062e 0xc406184190242 0x44c1e089b90136) (w 0xa2412d8c9a8137 0x26e456d809b0187 0x44c18b89dd0062 0x2b6c5548dee8137))) (q (q (w 0xc5c2e582890506 0x351440541219842 0xf06421833d1bde 0x28d2405c1210225) (w 0x24bc39649b98dee 0xa4c07c83c11166 0x37bc2f2833d1842 0x16ec2d48113062e)) (q (w 0x24646f782250bba 0xc5c04d880b15b6 0x37d204dc93d0226 0x86448c43c184b6) (w 0xc5c04d82ff0e5b 0x202e04d86ad0226 0x2b6c14482cf0781 0xbf41e0c3170b96)))) (q (q (q (w 0x2da608983170136 0x1d1c040866304d5 0x7ac40587b716d2 0x44c18b809b05fe) (w 0x3e4440893d01f2 0x2b6a04dcb2d127a 0xc5c4ee8a810186 0x308417e803112a6)) (q (w 0x31fa061c09b062e 0xa0c331cd890c16 0x18fe31f82891502 0x26c31f83c10185) (w 0x30c0ff872c8187 0x8942dd43c18626 0xc4c0ef83c11852 0x26c4e1809b12a6))) (q (q (w 0xf064e1809a8627 0x16fc5958c610a6d 0x177c27483170ece 0x30c48c45378bc2) (w 0x18fe1e083170626 0xf1c23d84e91721 0x2cac6328c610bbe 0xc5c13c8ccd0b7e)) (q (w 0x81c29b8c288b7f 0x30a229bc5df062e 0x14dc6a680071936 0x178413c85bf0bbe) (w 0x277418980c30c7e 0x2ad2061c3c1062e 0xaa456a8c21078e 0x26c06189528627))))) (q (q (q (q (w 0x2d6452d8df48137 0x30e2e583171842 0x1ffa186c30d1245 0xf1e63f83c18c0a) (w 0x26c0618285061a 0xc341428df48187 0x44c2e583171842 0x23f2061c09b0186)) (q (w 0xb4c1888b130b0a 0xc5c17c82a70552 0x49c23d89c8854f 0x170418b89dd141e) (w 0x50c018852b1626 0x15d414782a705fa 0xa141f642a7862e 0xa9e153831713ba))) (q (q (w 0xa9c154c9bf0225 0x26c145809b0186 0x1d1c30687548187 0xa145408812854f) (w 0xdea186cb170516 0xc34089437b828a 0x30e04d80c3162e 0xa2c1428a811999)) (q (w 0x223a295c0c30136 0x333229bc1130c0a 0xa2c56d8063050a 0x26c29588910a6e) (w 0x26e04d827f0186 0x142c55a40c381ee 0x308417a82fe81ef 0x11bc06142f5862e)))) (q (q (q (w 0x179c04d40c38136 0x50c27483a08a17 0xbf428585e904fe 0x277458b8285054a) (w 0x50e061809b062e 0x322c1a683c115ad 0xa2c142830d078e 0x50c061809b0226)) (q (w 0x30e0b582ac8137 0x2ba20a1c60914ed 0x182455942a58c1e 0xe863078aee855b) (w 0x2b921e0c60f1589 0x11bc090450b86a2 0x131e2638a448243 0x174a295c18f14cd))) (q (q (w 0x181c1f045378c1a 0x16fe3058a9487c3 0x1ce2069c37101a5 0x18340a045c18c0e) (w 0x6c630681b08283 0x1b22e9c60b14dd 0x181458a406d8c1e 0x181e3078a928c0b)) (q (w 0x6c21d8c3830761 0xc6c00341b18b96 0x24c49e463f863e 0x202e693842a8e73) (w 0x23f65ad8b7f1675 0x270a491c14d0f25 0xaa61548113061a 0xc363aa860b0ea1)))))) (q (q (q (q (q (w 0x11ca312c625033d 0x182c3ce49c980a6 0x182c4284a458f42 0xc5c3c24a67909a) (w 0xae23c2c1df0552 0xaa418b85330b76 0x37d41f682fa8573 0xaa418b85cb16de)) (q (w 0xae615c878485f7 0x3da2ddca8105f6 0x16ec4a940f7877e 0xaa418b846f14b6) (w 0x145c2a689b48b77 0x11bc1544205840a 0x1e165be87468a9b 0x2a0417d835f15b5))) (q (q (w 0xae62f182a90572 0x1c6c2ce82f908fd 0x78c0ee89d3154a 0xaa418b8c070572) (w 0x2a9455489f88b3b 0xae415483170b96 0x1b922cec59d0432 0x1edc08b89930242)) (q (w 0xbfc5c280fd16ba 0xc5c04d859d1842 0x24f407c885f0552 0x4843a341178b76) (w 0x30a42f288ab0a26 0x24c21e87930236 0xa4c42180fd0f6e 0x308417a82ff170a)))) (q (q (q (w 0x22b415483170136 0x24f407c88b310be 0x11fa08dc2b90b76 0xbe415889df01ee) (w 0xaa418b80e10572 0x46c105897d195a 0xc5c49e80f9022e 0x812070c5bb0552)) (q (w 0x272c5ae8c5d0066 0x81c65b8b6b05ea 0x381207bc2a9062e 0xc5c474811d05a6) (w 0x308407080f70572 0x2eb208bc2a905ea 0xc4c18b85cb16de 0xaa407080f7022e))) (q (q (w 0x358c13c8bf88237 0x37c08b83130236 0xaa418b8c2105fe 0xbea06fc0e101ee) (w 0x7fc154831304f2 0x45e07080f701be 0xae408b856913a5 0xaa407b8317180e)) (q (w 0x301a06fc0e101be 0xbf417f8b5f184a 0xc5c04d8405024e 0x38606f80030552) (w 0x1cac07e8d4b0621 0xaa418b88e903be 0xf9207bc2b90b76 0x10144498cdb02ae))))) (q (q (q (q (w 0x20c07b85e51156 0x1d1c4218c6d0f6e 0x38404d8405115a 0x46e36183a0822f) (w 0x319208ec09b0d4e 0x101417e8b5f184a 0xc15483170136 0x18f408d412781be)) (q (w 0x24f409380fd033a 0x20c2dd811701f2 0x1794594411b8136 0x101407b889d15c2) (w 0x46c04d8083022e 0x25b407e81268237 0x2ef408d87570e8a 0x3e449e809b080a))) (q (q (w 0x46e15c85bb022e 0x16ec093cc1b0dad 0x2ef4070811b0572 0x46e04d8405022e) (w 0x1cdc42583cf1081 0x45c07b811d0bca 0x26c39e8083109a 0x11bc070811b0f5a)) (q (w 0x45e13e80f78552 0x83a08dc1210551 0x3dc08b811b0512 0x31e207bc0df0006) (w 0x301c547827305ba 0x45e00185cb16de 0x48407084890dc9 0x3dc2378adb022e)))) (q (q (q (w 0x38606f82a9062e 0x1d9c10e85e51851 0xbd418b809b080a 0x22cc08d88ad0552) (w 0x16ec15c893d01f2 0x3dc4cf8ada81ef 0xaa418b85cb16de 0x138c29840f781c2)) (q (w 0x10442ee83950ece 0x199433386ab0a32 0x31b410e8785010a 0xaa418b84050e8e) (w 0x22cc456809b03d6 0x3dc103893d01f2 0x45e2dd82b901c2 0x46e04981450c49))) (q (q (w 0x3f408d86370f6d 0x166c3c98adb129e 0x37c00580030406 0x45c18b85cb16de) (w 0x24f42dd80f91086 0x3dc0f580e1040e 0x166c4c082a90136 0x2c0018203022e)) (q (w 0xc5c2e58b6f01be 0xae407080f70552 0x18c56d40df8a9a 0xaa4142828b05f6) (w 0x275459b406381be 0x1db206fc8a9115e 0x145a070cdcb0de6 0x41441340f7840e)))))))) (q (q (q (q (q (q (q (w 0x41431040f98ed6 0x1edc3b688b10612 0x1540c641179052 0x243208dc17502de) (w 0x8944e7411d8612 0x21fc0ab883e8243 0x1c7c0cd416f8f66 0xac0cd41ff9412)) (q (w 0x80e61388a28057 0x28ca102c9790f6d 0x224c44088ab125e 0x80c51f420792a6) (w 0x257a105c89111be 0x33ac1fa420f8952 0xaa623685c8843b 0xac6207873718d9))) (q (q (w 0x1eda15cc10f0a11 0x33dc3db4127824e 0xbd6253889085a7 0x61a17cc4870079) (w 0xbd443f411b8236 0x15ec2168d8485eb 0x349c59042fb8afe 0x32c2188c6e505fb)) (q (w 0x10b44264313889e 0x44401281a6862f 0x13542148d0c8223 0x12dc47f43a189a2) (w 0xcec168818287cb 0x1c644db8540887b 0x33ac31489ab043a 0x11b600181a0843b)))) (q (q (q (w 0x1e22237c3cf081d 0xc320a3c14719d6 0x2102186c283050a 0xfd20a3ccd1028e) (w 0xd8419244e38466 0xf8c1bf450980c6 0x14c66bc882686ff 0x2fd2011c0230a01)) (q (w 0x84c281454d863a 0xa2c6d04569842e 0x167630487248b37 0x16ee42584db1091) (w 0x11b2312cbef1061 0x2cc13b8971006a 0x18de119892c88db 0xcc2333c3db12a1))) (q (q (w 0x2a0c4c746a7957e 0xf361cb83cc8de7 0x18c38dcb270ec5 0x242c4ac83f48e3f) (w 0x10bc0de89108e4b 0x23a628c8a8a8ecf 0x1f02470c8e10afd 0x2992485c7510102)) (q (w 0x283c1e1494f8452 0x1274230845692a3 0x19fc53e86bd093e 0x367222bc60f14d6) (w 0x8fa230c60d0c12 0x31a211fc0030156 0x3502113c511044e 0x15dc30246918d22))))) (q (q (q (q (w 0x25b631486c3099e 0x187c24683450f11 0xf7c2bb85f3058a 0xc0c2ba87810f2a) (w 0xafc6a043df842e 0x15f42a9855f0aba 0x14946868d0907be 0x1e5449085cf042e)) (q (w 0x12bc2d5878b0f02 0x18a438c870f0de2 0xf7e30587270e02 0x1e841ef89a10f41) (w 0x25b407843df8f26 0x182c3c983df0c52 0x343a078c7a10b56 0x8cc4a0892d1a86))) (q (q (w 0x6f400a43df9a02 0x15de08f81250c72 0x182e1f68c931711 0x2b8c51785851609) (w 0xc43d44979874e 0x263e5178b5b157a 0x29ea4cfc3ef0725 0x38c2d349cb823e)) (q (w 0x69c02b817308ba 0x1c452949cf8346 0x73c22e89ca93a7 0x13cc59d80af0152) (w 0x277e5ba88fc9397 0x267e1d38b75133d 0x27e61ac835d0021 0x1b5a504c0e516bd)))) (q (q (q (w 0x1a6251fc609094e 0x294e29d8d21166a 0xcea537c5e311c5 0x60a53bc3511016) (w 0x2744574a8185ae 0x2a3e4af88ae9517 0x22bc54784a714dd 0x29be5458027113e)) (q (w 0x1c94547cb190c41 0x2654134826b12b2 0x9c6a847258c96 0x18dc22b88da9527) (w 0x1ac40318835051e 0x233443987f70002 0x640438109117e 0xc64339899500ee))) (q (q (w 0x18c41a80270c96 0x2a2c40c8157111a 0x29bc42787c3115e 0x20418c4457913e) (w 0x1f0c22b8753036a 0x227c537884f1032 0x1e7a22bc8af1516 0x1a6468b87f7841e)) (q (w 0x9c4ae854f0152 0x178447140a9911a 0x2354013870d0d33 0x24b44bc88cc90e7) (w 0x294c3a9893b11b6 0x13a44af84a90f3e 0x2654439853d0466 0x20d433f864b12ca)))))) (q (q (q (q (q (w 0x1de4446802700c6 0x206422b889f0152 0x22bc5458a6f109e 0x129c34c88d48153) (w 0x298c2d286d708de 0x19fc355840514a6 0x115e01387f7004e 0x227c5378a93109d)) (q (w 0x2064054867f1336 0x115c3e145a59516 0x2a2c45780a90b4a 0x2a7a054c819113e) (w 0x10a434e4457820a 0x2b244af89110946 0x127a2d2c67f12ca 0x1af40a88673019e))) (q (q (w 0xf2c52446998cfe 0x1de621686408ea7 0x2a45d4827f1705 0x9c04e89108153) (w 0x67a013c8af0152 0x27240d2409d82ae 0x67e2f280268153 0x2a723cfc3470e39)) (q (w 0x178c3be47c38b56 0x206657d840c8fef 0x165241ac5e7004d 0xa7438e8a6d0926) (w 0x12944d1484f8b56 0x2cd43af48738946 0x28a2446cd210a76 0xa6c1ef489f8466)))) (q (q (q (w 0x227c4ca86e9053a 0x1dda1efc64b0c06 0x1834307877b162e 0xb641448dc4915f) (w 0xa2466248bf86d6 0x1824457877c919b 0x9f42718760915f 0x177c3ba877d068e)) (q (w 0x2a3c53648d58bca 0x1d8c46a8027053a 0x5ac07e876500c6 0x2640d281a7027e) (w 0x14ec3b688af0ebe 0x28c147864891ab 0x12a446a811f034e 0x1db445787591b96))) (q (q (w 0x29a43b947598ed6 0x235601680fd14f6 0x22bc20e8423099d 0x12741e588d500ee) (w 0x19fc22786c30d7a 0x18c3b189690c52 0x1dac0ab876d115e 0x1d6c3b68aff0ed2)) (q (w 0x2354147877691ab 0x1d8246dc759111a 0x2b9c2ff476184fa 0xd8414788bf0eee) (w 0x128425384cd0efa 0x18a4378876111b6 0x1d6c3b5876d115e 0x20923b0c759111a))))) (q (q (q (q (w 0x20a245fc73b0106 0x1db246dc8330c1e 0x6d445848af915e 0x224a471c7c50eaa) (w 0x1dca49dc89d0c1e 0x25e667e81f50612 0x272625f8a4f09a1 0x2c5c6d5860f0c01)) (q (w 0x1d4205ac93d016a 0x18343078755162e 0x24f405a89370e8e 0x22ac30784608c03) (w 0x210c30486b688c3 0x11841198263016a 0x17ae2c485ea816b 0x24de67486090ffd))) (q (q (w 0xa1458b828b0a9a 0x28a42f189be9453 0x28a42f189529453 0x182446840b5816a) (w 0x18244524a299152 0x18243a34a4f918a 0xd3449b4a538eae 0x29be244877c94c7)) (q (w 0x12243b64a8b937e 0x2a2e4df8a8b0c12 0x365a531c34f14c5 0x20e2478c92d11e2) (w 0x2a3e03188290c12 0xad252aca5511e1 0xb342f18a938bbe 0x24b254ac06306d6)))) (q (q (q (w 0xf1c2cc8c5713de 0xc0c1668c3b1926 0xa4c05a826300c6 0x2a541b582850516) (w 0x19bc6358956878f 0xf1c4a9466f80c6 0x177c69d82b492af 0x6b41bd42b580c6)) (q (w 0x198c696830d148a 0xb3411080e301b2 0x299c40a836b13e6 0xf1c05a8063056a) (w 0x6b64ab85e312ae 0x6b41b585e30cdd 0x1fec0ff41ad92ae 0xd4c54942b5828e))) (q (q (w 0xc361678063059b 0xdee421860d10a1 0xf1e421860910a5 0x254a331c1051515) (w 0xb361678063059a 0x19be145825b126d 0x6b416782cd061a 0x1a0c4c4892c835b)) (q (w 0x273a166c29d065a 0xb741ac85a708f2 0xb34013825b126e 0xcf454781ad016a) (w 0x298c1e384fb09ca 0x19a433741ad8516 0x26fc0d68a290a5e 0x166456a84e8835b))))))) (q (q (q (q (w 0x26fa166c0630a5e 0x24da0d6c1ad1a76 0x6b60d6828b050a 0x2a3c1888663132d) (w 0x6b41028a530102 0x1e8c3048792835b 0xa140d68936859f 0x2a3c0fa828b051e)) (q (w 0x1664166859a835b 0x6b451442cd80c6 0x6b613189bf059a 0xad2166c4f50291) (w 0x41430042b59642 0xb761888d27115e 0xa1416e828b1025 0xdec013829d056a))) (q (q (w 0x18c4e285e30bbe 0x21e215acb171382 0x9a16ec85f0c1a 0xefc4a8430d8bbe) (w 0x13a44c785390712 0xb3414585df0292 0xb74407826300c6 0x263a16ec1ad162e)) (q (w 0xa9a188c2630fda 0x1f22153c085051e 0xad428b820d10ca 0x205c1e78413072a) (w 0x13a4147846100c6 0x52215acb170bbe 0xad44ec88f10a32 0x18c4e2846104c6)))) (q (q (w 0x2d413486650d56 0xb7415385df004e 0x210a0d6c1ad162e 0x236a153c84d0c1e) (w 0x9a403181ad127e 0x183c67442b5816a 0x183c48542dd9b12 0xdee59e80810e8e)) (w 0xe26141828905b9 0x15cc18185a914a9 0x1dfc4db0fd2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,10847144907794660253719),(17,7261360160768999016160686343028808),(19,1982578),(20,7674741834561635860620),(21,576478346570055694),(22,576477796478664718),(23,1139544860908814445),(29,4722848400468722704410),(31,10551947470165694996502),(33,68916483330841323259461772),(40,129660024460957366941220875),(49,183),(52,86445058939785592957034518),(54,4169401053257620783118),(77,1499214),(78,10551947470165627813902),(84,465519862299957406928664150155),(90,128651517878315),(92,927837191354318991),(93,1026919683100868776),(97,842260551895662620),(105,2028471242300489109506482273075206),(111,73148646198809851159380006),(112,711654513232322591),(115,6862837367098044964922),(116,1117024664487215311),(119,815238954265763984),(120,9150287690829002579996),(123,1040455772025577647),(124,819738701105192983),(136,87421443186823),(137,16644497536),(139,74960116142602151707541554),(141,66497856892332722047058066),(142,576527280541982745),(144,127008761045161),(145,1116994968343756832),(147,9297870652264851701790),(148,1585329197751197713),(150,21270163250965454835942612282781483040),(152,1134993974025781278),(160,7464550728467797449360258563367009),(161,1585335794820972573),(163,837756402578743323),(164,16980517096),(174,27202970889757340920266758),(182,68915413320611903885770907),(183,927843788423544859),(184,125903880405126),(189,711654513233231905),(191,121508115734677),(204,1288047087694594070),(205,1288047087694594062),(206,1288047087694561294),(207,1925234),(208,1053956125546889354),(213,279806791223248854758038175773),(214,132506855677999),(216,5111766455643418359899092306108466),(223,80273610948643),(228,873790146729820294),(229,873792345753075846),(230,873796743799586950),(231,124804368777350),(234,14905419600110310195234),(235,873791246241448070),(236,873793445264703622),(237,873797843311214726),(244,107214464712872),(247,2089335797133173826439968242941962),(253,10847144907794660253702),(254,86871888060443),(255,10552375365456609140750),(257,1135035757279961163),(258,138549069357086),(259,9298240005716868595754),(261,100954604177827252956790798),(262,8523413684433464967302),(263,576514084724539421),(264,1035927981128999046),(269,70126220807211690409509038),(270,3205006993359459361251738979369019),(275,9150666051479267647654),(284,10994520702001000833034),(285,10994736874783114616842),(287,8486434621845811880075),(290,837765199746654346),(291,128654538793098),(292,1053944578930204810),(293,1053944579064422538),(298,1414190210337841178),(299,1135043453593067613),(300,932356183070220359),(304,100949475383920686996774982),(328,7637740263871517638790),(336,1338782651207984607975840436797446),(337,11289920813158069854226),(338,12987016787981905428497),(339,131953878638650),(340,138555110105268),(342,1585335794821455904),(343,783712107270357025),(344,100952906644960378473758734),(345,837769598330101906),(346,70729097004219364387504142),(347,56826413423925238221193362),(348,828748653367812232),(349,1089973376620322962),(353,503638508511097500995821946896978467684418),(357,127243722429311588778786836),(358,16980517093),(359,138548935139356),(361,927828391099752463),(366,1080962878159519873),(367,96217939026059),(377,510087516549427539933458063382),(378,1135020362305347662),(379,569508639874179046496250413171),(380,756688859702567046),(381,7464550728467797728587283751043169),(382,815238404241489953),(384,55616786497414924738887814),(389,247605237042488134778759692312),(390,2072690),(391,5111553495195579294515894795083802),(392,8523413689381267243055),(393,1026942224766779475),(394,5111763977949877227739496502763668),(395,8855274878243026100282),(396,4722776342873476685838),(402,1116996073896181912),(410,828749203392045086),(420,247606446115881701997610811420),(434,27808651527886044909617183),(436,23879015370781403396653070),(445,8855148803295203942415),(446,15827788350986566361114),(447,14795212040019890470978),(452,131953476116609),(453,9150679559528296947890),(455,16309264590),(456,9150427321111833264248),(461,1468216364308684806),(462,1468229558448218118),(463,100067236438150),(464,8276094666767776804783862839787552),(465,74959267587867864047075448),(466,203417369329699),(471,8929260072849483382918),(472,626472622171585122908306514120),(475,297137347494756763937762803746),(477,1026924630164873355),(478,1026942225035681934),(479,616528900129500432463284265002),(480,1855545175393804320),(481,74962293200719307437891782),(482,1117024664621293736),(483,138550948405306),(484,564567458592812495182448738452),(486,17115838912021634537753400523654053894),(489,810742502202245148),(490,12175256457150223441930),(491,12175328513094859710474),(492,12175328519691929477130),(494,936862535705477259),(495,174245343343131867210388476601326780039199),(496,563013732679901276),(498,9335079443521128865945),(502,1026919682631073959),(503,113813212414094),(505,13208337187767570735142),(506,576493741612023834),(508,71032804635587153615143082),(510,76170960639791922366119983),(518,12322906976431257542726),(519,1504246261309063182),(520,1504246261309030414),(521,1504245711217672206),(524,13960339651),(525,109412029908202684592807978),(531,123314603015258981840576578),(533,125356943507627),(538,117269494288329120636485649),(542,56826413419416140163268748),(544,133054799724679),(545,9298244509316563935374),(546,1085454382152228894),(548,131955422773392),(549,932325396946477086),(550,72543260848257847549747343),(554,1522266157712302098),(555,86441110935733452277014553),(556,16241516679),(557,623996742093032377856596467912),(559,133055135768722),(560,15704531050),(562,102265051127866),(564,114856808354456190638047292),(566,70730646882074903283318943),(567,12322906976431257542670),(568,7505115550093248009750285254524978),(569,56826155056903920744022156),(570,623996742093032377856596476104),(571,13577348635934461796369),(574,1080994214375129232),(581,1139511871398879262),(582,102816686415900),(583,4722830383870988599310),(588,1121531013564825808),(589,12765561280206010277919),(590,1558296054712582170),(591,1558295504352788506),(605,14832705692),(606,16913244316),(607,1585329197751205905),(608,106390084321065885076029457),(609,12987052816778924777545),(610,10551974491763392094230),(611,9150670557827942711496),(612,10551947470165694996494),(613,4722722284834474115089),(615,1585337444088905808),(616,1585337444088905760),(617,12987084341976316379168),(618,1585337444088807456),(619,51990009038567735256424479),(622,194620672491619),(623,194621209362531),(624,194621209395299),(625,4722848401019082498074),(626,15705358563),(627,11437814574651831443511),(628,16242262243),(631,16644964585),(644,1139547057247461528),(645,842267698855616636),(646,13909362977973501091862),(649,37783101309046414865981457),(657,13208413748962376736809),(660,931039717589282765553613455432),(661,86445796998699725688659990),(662,7302553858654636807934968194465862),(664,837769589873172507),(667,4464634536726974890016),(669,10671497351),(672,63145347830456800377835441619514777626),(676,576519582752784426),(677,114363102257311),(678,16711639221),(679,113810125037703),(682,10671538203),(686,2535600816102142132265419658395682),(688,10551974489564368805902),(692,1612345298024603689),(693,132501351890960),(694,1135039063399415980),(695,1080994218401956012),(696,113810125070475),(699,5866744738157469376545),(700,120957890175124),(704,127007485812883),(705,1117024664419115104),(709,114852565094406983399596124),(714,576524531696025650),(716,9187564043226314096814),(718,563013732344275036),(719,1026937277166174350),(720,111611101716619),(721,70729761082527710091894810),(722,1010197761372883686390122430496),(729,8855279415932480438384),(731,10552375365456609140758),(732,921139219441970303187357696050),(733,8634112156672665083962),(735,66528037625936),(736,1855551773537558608),(737,138555110105330),(738,1117027414004367540),(739,1135041812513849524),(740,1135043461982617780),(742,132503365402640),(745,66528037625912),(748,1080992561818869856),(749,136905372180576),(757,138554170097779),(760,136905372786883),(763,113810125045895),(765,13892837511),(766,9298280542513306992820),(769,3473536),(770,563016481593196636),(771,62128917176352),(773,75264524642111064458494120),(776,14351864145614343323654),(777,13651153631026661179442),(778,14499438098204019736582),(779,14647012050793696149510),(780,14315123789751604543522),(781,14942159955973048975366),(782,15089733908562725388294),(783,15089887040847405711394),(784,576491542320398358),(785,3481969),(786,8634112154473641828406),(787,3547451),(788,3383424),(789,9298276032309361516649),(790,1000289707918863523600560095266),(791,3350797),(795,11142315362309506523183),(796,87421308977176),(797,932341341543014539),(798,3383583),(799,1026922431410020487),(800,563003285104230429),(801,104581381609634144050708506),(802,3547423),(803,9150404784419448447030),(804,72543149938081232161874012),(805,3539072),(806,13097638680886774136866),(807,96217939001483),(808,50180425894264476946815888659252052002),(810,70728027219216661935603818),(811,247605539200129040543652315146),(814,8486322008206566809616),(819,596758131740125826511162360002),(820,136904768463029),(822,14647165200672710262850),(824,11437499272096353927190),(825,576478346570055702),(828,3547447),(829,114852565058373786857340957),(830,309519165923766777377276010522),(831,3506304),(834,16174022672),(835,13872496542762679066649),(837,13872496542763753201720),(839,80273610948709),(840,276877924064535709366595673838073737355698426647740450),(841,107212048482320),(842,711649014735487006),(843,1035908187906162790),(844,4722776351119813894163),(845,1080944184179867760),(846,15052993570294320398402),(851,316950433268979296791528030234),(852,3481935),(853,3514703),(854,113810125013137),(855,3187027),(858,309519165923766794971609792538),(859,9298212957725321977899),(860,12765561280206010277917),(862,3514715),(864,702641815480746012),(866,932341341542989959),(867,1031424380426772503),(868,8855491084563197567006),(869,3023201),(870,1116972981198831736),(872,1053922586415644778),(875,576514084792041504),(876,9297807593624872656977),(877,3449191),(878,6715331001493094449206),(880,819754099772031030),(882,86871620321313),(883,54408008319308528649248799),(884,3481963),(885,1819518574713471015),(886,12080783472),(887,44131105699797614385815567),(889,936862532618076299),(890,132501755633697),(891,16912711773),(892,11585073225236054728730),(893,13577312604388663763017),(894,100615985537169),(895,10551749296938616569873),(896,3449203),(900,70729872118832601561677962),(902,68725987041312),(904,1135009369000501275),(905,1080977166776877137),(906,16711590045),(907,11585118278274758623261),(909,1121499673522520088),(910,563016481593065532),(911,136901814566936),(912,1121522761589727334),(913,1040445877024596103),(914,2596396037224723877486126872838158),(915,3440768),(916,12617949363),(917,576478346570022926),(918,1080965077316984976),(920,86444025705962277106475040),(923,12322934001327489499150),(924,95662813470735),(937,12766061198457352970266),(940,702645114484563992),(943,684627416971264024),(944,684626861913022488),(947,576514083919175697),(956,4612194978516896579613),(961,2842752),(962,11142481991648770646054),(975,4612231017210392829981),(979,4722848418613416312911),(980,1026934524561440903),(983,126455918223462),(993,4612231017211802509372),(996,10671472775),(997,114363101986891),(999,819735405792378934),(1001,837749804301860922),(1003,68727060914256),(1005,927821796849270862),(1007,80273610948698),(1009,12080381998),(1011,1080965076914143279),(1016,8855364983771751915550),(1018,1026942225169874967),(1019,102814538760216),(1020,10671472667),(1023,1135006073687965820),(1025,123615100291544634567647238),(1027,1002758937318736161087940681743),(1028,16980025497),(1029,1026924080610386073),(1031,132504976629838),(1032,13651153631026661310546),(1036,4722848418062922276934),(1037,9334840717003998765084),(1038,96217871876129),(1050,1532018),(1063,316950433453550337362550546487),(1081,117269494288334069109948482),(1082,747786514375157185347024445454),(1094,716158662616424472),(1103,174245343221420068151800719575267477307423),(1111,10201604120),(1119,7600878292668978028559),(1126,810742501128413208),(1130,47758178193933599492136984),(1133,131953610203190),(1136,70376328331344),(1137,1116979578671136801),(1139,7708172398800220013494626989596701),(1140,1612416773058781282),(1141,196819561537571),(1142,125359158337730),(1143,31131869222130632009891854),(1145,13356465085309967097903),(1146,1058459725644046478),(1147,932357836364963985),(1148,3449209),(1149,837722313356206107),(1150,69823878815972524306120878),(1151,125358017364121),(1152,1693419988130340967),(1153,1035930175721955355),(1154,10589007612394074669088),(1155,132501755592737),(1156,14020088512500852293692),(1157,8855148803294063091727),(1158,70376865300536),(1159,1135044011537260713),(1160,70375254392864),(1161,102815008792729),(1162,8855473062466563088465),(1163,8855148803293056737310),(1164,1080965077316993168),(1165,3481959),(1166,4722884455657577693222),(1167,138552290582606),(1168,66528239034471),(1169,702614324535320603),(1170,125358554357963),(1171,12987052816778052313120),(1172,827016490425324027076103684110),(1173,8412670175645416308881),(1174,1360143716006092842),(1175,1135039063197065312),(1176,1080949679992873053),(1177,7600900817820719300686),(1178,69519064483545852848431127),(1179,1135006073687965825),(1180,1657391190910009447),(1181,16107184218),(1182,1425454),(1184,1360145915297783822),(1185,91280762353413126405472270),(1186,113812808974426),(1187,14020088509750865256508),(1188,1135043461982617785),(1189,8855473083357954695207),(1190,1657391190910009385),(1191,94016834494502),(1193,16913399937),(1194,1058442130840871051),(1196,247607957310063223079140941863),(1197,10671571097),(1198,10671562894),(1199,70375254491168),(1200,113811198828698),(1201,851267201528725534),(1202,3514721),(1203,4722848418062922276878),(1204,576511335945879578),(1205,3449143),(1206,316950433453550349460198662236),(1207,1053929179525505054),(1208,8486322025257252274310),(1209,3416379),(1210,12322780866295170981919),(1211,707150362641645626),(1212,614087779435475878840921088039),(1213,1134987379708313724),(1214,80273610948704),(1215,6862904954082770862138),(1216,1135009373028253852),(1217,896312544523829383),(1218,127007553347786),(1219,12550660243),(1220,3481903),(1221,5866722219609308266574),(1222,9298276038911934242894),(1224,2028404386284037923462673126735878),(1225,4722722293080878473238),(1226,3547439),(1228,3416445),(1229,3514655),(1230,113810125045899),(1231,69823288434587174737920102),(1232,68727597850680),(1233,14315123807345938333762),(1234,1139513520330776700),(1235,87421510426771),(1236,102815008759955),(1237,3408000),(1238,842260551895662682),(1239,1597590),(1240,7651278944),(1241,2892111),(1242,8633913992245169733770),(1243,3416411),(1244,114857250725033190141812796),(1245,114363102470286),(1246,108203104070562660382826534),(1247,16913465473),(1249,16644964481),(1251,4722884429266077171738),(1252,106391228158827087423873056),(1253,8966158076145563197599),(1254,13208413754460270542886),(1256,8633787858466026315806),(1257,990904629574475924),(1258,1053968764360220768),(1259,85768349671451),(1261,11437765008663691845682),(1262,16711983288),(1263,69823804965943084227870822),(1264,4722776353871411855374),(1265,1116994424628682904),(1266,1035927975893524519),(1267,70376865202232),(1268,94904624852840169098043423),(1269,113812742193233),(1270,576524531696156754),(1272,1116994970222583835),(1273,102266796662930),(1274,29922832695026112912244742),(1275,2170465435547780508135207559380998),(1276,1026924630164873363),(1277,6862832853051513225232),(1278,9298275992726473170974),(1279,3416435),(1280,11142315338119445266446),(1281,6789090952341408063631),(1282,6789163014883785252999),(1283,827014676003959742973000204302),(1284,8486430100651850752134),(1285,1585333595798208592),(1286,12322933991431280402446),(1287,8892357580805304344770),(1288,87421510336535),(1289,13208332681418425950255),(1290,113810125013127),(1291,716155363678830688),(1292,76171182126845784897667151),(1293,837732759052410931),(1294,13651108582383788974135),(1295,136355885498548),(1296,125358017028243),(1297,563012083009732650),(1298,4722848401019082522671),(1299,3416427),(1300,138553901195366),(1301,68725987049504),(1302,113810125045905),(1303,127008761307302),(1304,9298086821201158496334),(1305,4722852930459380867114),(1306,14020088508102268911676),(1307,12765628834750780792858),(1308,1657393389933256784),(1309,127007486197902),(1310,57491443542417847953778846112267059206),(1311,563003285842821152),(1312,936862535503962271),(1313,1612398074918617126),(1315,12322861933837510909966),(1316,12765709902292852490266),(1317,56523997492568146146705554),(1318,113812541137055),(1319,16912490597),(1320,87421510361227),(1321,138548129832976),(1323,113811198828691),(1324,10671513742),(1325,1507501),(1326,14094508182),(1327,6715263390866586460175),(1328,6715398548333900587023),(1330,70371898638374),(1332,576517380843626510),(1333,4722803382066446860314),(1334,4722884429816101527578),(1335,138555176222744),(1336,563003285842837578),(1337,6862873421734660751393),(1338,13356005721448725102666),(1339,8412557568608946045081),(1340,106394770212921213654409248),(1341,127007687565462),(1342,262466865186225991416331452422),(1343,96218677321870),(1344,6936809037162194616460),(1345,114363102093451),(1346,111230326070596808081154138),(1347,990879339733221515),(1348,5866771760855215292512),(1350,1974318),(1351,16912490550),(1352,16980050077),(1355,4722776342873476685846),(1356,12550865053),(1357,6789090952341408063623),(1360,136905439977641),(1361,576490992228941846),(1363,131957033582792),(1365,2515308503280075497729613917339700),(1366,465521978768750508364916793490),(1367,30226244894692669781499910),(1368,10551893412126692392977),(1371,12765561280205473407007),(1372,5570617367),(1373,827035228702344553836226928654),(1376,10671538315),(1377,100949253977952506867752974),(1379,12349513885),(1381,113812742332555),(1382,10551803340134145040398),(1383,102815679881369),(1384,10551947454772330766350),(1385,86447493973113648301703215),(1386,136905507012789),(1387,1116996623987441784),(1388,851274898848587872),(1390,1540153),(1391,851280396406726710),(1392,1080966172666748955),(1393,127558852821199),(1397,10671472663),(1398,1507389),(1400,12765583798203610259485),(1401,14094033031),(1402,1765467133854670854),(1403,990895282651816076),(1404,6715330994895218917430),(1406,127008760471591),(1407,62128917282895),(1408,9335079443521531822237),(1409,1666456664415027250),(1411,55011991501157942717718582),(1412,9298244509318241714379),(1413,8412566572510404124811),(1414,127008761258150),(1415,6715331001492758904886),(1416,14094483479),(1417,1121530463808970936),(1419,16980582641),(1420,499769),(1421,10671570959),(1422,8560329705972183711912),(1423,1035913683047768091),(1424,86871888756769),(1425,1040456872140914830),(1426,136904500150466),(1427,16711647385),(1428,39881586467469552325583787078661169178),(1431,1612416766616059942),(1432,9150269686871960772624),(1433,101716369547318),(1434,10671595667),(1436,711654512695975969),(1437,1040456872476926094),(1438,131951999590430),(1439,13651153627726985224245),(1440,125359158288584),(1441,1121528813870244045),(1442,1035914785915191329),(1443,113808983597131),(1444,851282596369686674),(1445,111834271913060480337002546),(1446,13208332681419164295238),(1447,900812294048522374),(1448,138549069062174),(1449,238047421874190),(1450,16242073746),(1451,131955220938833),(1453,8523413689381267292294),(1455,1035943376841785478),(1456,8633913992245169840270),(1457,87421308977242),(1458,13893132430),(1459,87421711663243),(1462,7158124910807975280774),(1463,15369437304),(1465,11437499272096421175334),(1466,15369625702),(1467,125358487232654),(1468,127558852665510),(1469,13060772240176380764199),(1471,127008760782983),(1472,48060188423039454460649489),(1475,1035927976296177703),(1478,1040445877024710791),(1479,13651113095330943262770),(1481,711647911263723535),(1482,927828394320977935),(1487,102815008792726),(1490,12987016787981905813536),(1491,163425616307353245215308726278),(1496,837768498281513018),(1497,98967590600794),(1498,96217938993287),(1499,133055739748507),(1500,810742502202261534),(1501,127008760971335),(1502,1080977169931051089),(1503,1134992874514653275),(1504,716157561896435770),(1508,837755298839748666),(1509,91819892392071),(1512,102266325909520),(1513,788217355763310608),(1514,824246152782233734),(1518,109412078534791),(1520,16644677784),(1521,138548934877277),(1523,9298248963432396005392),(1525,6936818046562083356826),(1526,56826413423925238221193367),(1528,6715263404610951700495),(1529,11745353863),(1530,12550865077),(1531,828755250437603476),(1533,8412557566959477219471),(1534,16712007861),(1536,102816552026166),(1538,1062978720112394410),(1541,1582191371073917348503010435743750),(1543,1085466476847177758),(1546,136355549880488),(1548,13355929156955920621615),(1550,1121523315976298665),(1560,851272699154243614),(1562,1121498023584841758),(1563,129203220398110),(1564,136901748301977),(1565,132503366434870),(1566,8855364996965891448886),(1567,100067638911030),(1568,7600878300365559554063),(1569,716156463526002742),(1570,87421443252359),(1571,125358017028231),(1572,128656552321179),(1573,1134993977985957921),(1574,6715331001493094588470),(1575,13208386729564038815782),(1577,7600761199081552486428),(1579,1035926881885814886),(1587,16242204843),(1591,96217938968721),(1594,16980050101),(1596,125356406595726),(1599,1116991675178483832),(1601,13087727775),(1603,13355924648408021327914),(1607,1135043461781430389),(1608,76171477310752275358351477),(1609,124806650757288),(1614,9298249016208954138736),(1624,1026942225169875094),(1626,16108036326),(1630,86869069873182),(1632,11437499272096421175318),(1635,1053941280395296874),(1637,1026919682631098536),(1638,927840490828922958),(1642,75264524642109965081100456),(1643,1950117466483318798),(1644,8633913996085943459883),(1645,113256879095883),(1648,66498447197157976588845200),(1651,702641815480746077),(1652,98967590600800),(1654,564555065922452715531917860897),(1655,702645114417979425),(1670,123315045737123898500644930),(1672,1117024664487215270),(1673,123617129618052973334986786),(1674,932347937874485393),(1675,87421711753363),(1677,96217939001489),(1678,1914089222441812010),(1680,87421711687819),(1681,117570471193471488694116358),(1683,12147990681),(1685,117570471175457090184601610),(1690,11437526291494759424041),(1691,6288294709540321106910483858055195),(1696,549957784193497929607120731413282958934050),(1697,122406174417886809864421391),(1698,11585037196439035723823),(1704,86441553765684210439553055),(1707,8117414164280441471121),(1714,1134986277444886544),(1715,1080949679992332315),(1718,206716776947813),(1720,15571148995),(1723,102265185853575),(1725,6789217056979600720008),(1726,127006680727726),(1727,842259452384034912),(1730,9298240005716868702286),(1732,1080962878159519856),(1733,1135035756072149085),(1734,7342811680216845032806332179537950),(1735,57495520299320238845096499909224529946),(1737,125356406562984),(1738,6862891410292029530143),(1739,108203104088588605979025455),(1741,837768498281324602),(1747,6862837367096501084191),(1750,86447494099215536036773902),(1753,7600896314764337471503),(1754,111230473275189904399794206),(1765,711654513232846881),(1768,127558852329543),(1769,810742502202146832),(1770,54408008319310178454085665),(1771,6862837345655286128655),(1778,927820694115704847),(1779,7600761203479598972961),(1780,9297843639464321851425),(1782,8855139800492855271457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577453 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e6454860f1195 0x68c03b80fd0569 0x24ec0ab8b3d034a 0x178c153829d027e) (w 0xad60d685df004e 0xe2407e81a706f5 0x1dc181831d05da 0x178c153829d06d6)) (q (w 0x9a40d685df004e 0x1a0c340898912d6 0xa9c14e82b50666 0x6b42ef8027016a) (w 0x6b403188db0bc6 0x6b403188da856b 0xe262fc85dc86f7 0x14cc28881eb04cd))) (q (q (w 0xefc29c4573816a 0x11840d680b50ae6 0xa7419686831312 0x9c27482a705ba) (w 0xcf40d680b50bbe 0xad41a9835b06be 0x262413440b586f6 0x6b405a89c2854f)) (q (w 0x69205ac1ad12a6 0x2d20d6ca5902e6 0xa6419742b58bc2 0xc7416e432f867e) (w 0x228c304889286a7 0x217c304887c86f7 0x13e458b8b25077f 0xc8418e893688c3)))) (q (q (q (w 0x26543548aba8a73 0x13642c987050e06 0x108c05a83f9180a 0x335451443f9924a) (w 0xfe41148c6711de 0x2142f483c7053a 0x18c2c3843f123e 0x16a41df8a8f04c6)) (q (w 0x11842b1838d09f2 0x294c2de8027016a 0x175c58b8937051e 0xc00583ae8ae7) (w 0xfe4633824519aa 0x2142f483c7053a 0x175c2c3843f123e 0xa3c529857301fa))) (q (q (w 0x18c49b85bd004e 0x2c5c1df8a8f04c6 0x158c1c684f90b52 0x171a1fcc0b508c2) (w 0xe3458b81e30bca 0x15cc14583f88ae7 0x17721fcc0b508c2 0x118658b83f90a72)) (q (w 0x28f204ec0930139 0x1c5416786f7029a 0xdec5278399072e 0xa7417886770d7a) (w 0x203a1cbca8f03ea 0x23ac1ca83970cce 0xbc433a891b0a0a 0xefc2f483c7053a))))) (q (q (q (q (w 0x2a3c5898a2903ea 0x14d449b84f50a32 0xfe458b853908c2 0x2c94240819f016a) (w 0x13d458b83bf016a 0x1dc0d3439788c2 0x23ac22883cc8ae7 0x1b6c35c849d0a0a)) (q (w 0x9ac32f8661136e 0x2a3c0fa8a4f0ae6 0x1cc20143cd829a 0x203c1ed843f0de6) (w 0x17a41e3828f079a 0x1c5416784bd0dee 0x4140838101040a 0x9c1bd8489115e))) (q (q (w 0x2a3c05a85630bca 0xfe429c8b131452 0x2c5c29a89370a32 0x2c941cb80fd08c2) (w 0x118427a8b17077e 0xc841a94073850a 0x1cc2f08952840b 0xad44df4073816a)) (q (w 0x9fc4e1407380e6 0xdaa05ac073127a 0x9e449e4205840a 0x2c5c1028073056b) (w 0x9ec16e40b5816a 0xd7c039893d04fe 0x2a3205ac0b506b6 0x1ce05a895300e6)))) (q (q (q (w 0x18c4128c3f17e1 0x25c4202809a816b 0x19fc4cd819b00ee 0x5a43e28005027e) (w 0x22c204dc07309f6 0x1f1404d87a1035e 0x233a04dc16502d2 0x68204dc09b0b02)) (q (w 0xd605886c5006a 0x1b34461809b17f5 0x81653f863b0162 0xb3e155827918fd) (w 0x8141678ad70675 0xd4366409b8136 0x1cc089823e806b 0x107c2c283c48227))) (q (q (w 0x2ac08983a70a1e 0x179c2f484e9006a 0x27b201ac2050136 0x1ba42a187a70bde) (w 0x26e03983cf0c06 0xe643368b4d1031 0x152411c8ba70cb2 0x1cc39386db079e)) (q (w 0x12c52488b08157 0x26c22984510156 0x1ba42a185590ab6 0x19fc30185490d7a) (w 0x136c47288a1079e 0x9c2f488d70bc6 0x230443b88cf0bce 0xd44478263064e)))))) (q (q (q (q (q (w 0x24c01540ab80e6 0x6f43af402b80e6 0x81626b8bb88227 0x338211cc07311c1) (w 0xb5c16a818d07f6 0x10bc4828ab0859f 0xa0c6f242d580e6 0xa0c6cd42dd9766)) (q (w 0x178c41f80850e7a 0xdee37787da86a7 0x7d428b8a19110d 0xdec17780310066) (w 0x5a40b580fd12d6 0x13a40d281a70e4e 0xdac18180770bce 0x2146e9403180e6))) (q (q (w 0xc60188285199a 0x4fc25687830939 0x331c1e782b70186 0x333400880070ffe) (w 0x364c16e80310506 0xc603980b500c6 0x188c51c842d114d 0xf4c256849d0d76)) (q (w 0x231c0f2813f02c6 0x374c37681a5079e 0x221445d808505ba 0xc603b803103ca) (w 0xf4c25687f90d69 0x1dc018833d06a2 0x1ffc6638ccd0dda 0xe5e14482dd0506)))) (q (q (q (w 0xe5c5d882331465 0x331c2a98ccd05ba 0xa0c14487ff0dda 0x99455142dd80e6) (w 0xe5e03989c7053a 0x374c5dc85e905b9 0xd4c66680850126 0xd4c01842dd864e)) (q (w 0xa0c5ca834f064e 0x78c0ee803185ba 0x26443fc803a85bb 0xd4e1198a6503da) (w 0x1cfc3a782dd0e7a 0x21404580910e92 0xa0c5ca824d00ee 0xb7603981e3016a))) (q (q (w 0x2e5403b8353107d 0x1fc444888310aa 0xc4039874300f6 0xa0c12681dd05ba) (w 0x1794018c1e3016a 0x4fc07e839680f7 0x1fe03b81a5034e 0x1ec01385e90e7a)) (q (w 0x2e540f180b5010a 0x20fa03dc0310506 0x2e5401385e900fe 0xc40f180b50bca) (w 0x9a018c28300f6 0x169c013407b8b7a 0x2d62c485c480ff 0x117a16ec58909d1))))) (q (q (q (q (w 0x1cc26a43538b12 0xf1603984d0877f 0x173a1e3c0730ba9 0x1cc2e843cd80e6) (w 0xfee22e802687f3 0x15ea228c0730af9 0x1cc2f9445d80e6 0x118603984d288bf)) (q (w 0x17d2267c073099d 0x162415d44d180e6 0x134e039857e8577 0x257a26ac0730e55) (w 0x1cc31044e980e6 0x14e603986288a6b 0x14a22acc0731219 0x1cc325452980e6))) (q (q (w 0x15ce03987268ac7 0x19fa2bdc0731355 0x1cc301457d80e6 0x166e03987a68aff) (w 0x239a2d3c0730ce5 0x1cc48845bd80e6 0x171e2c48bb68b8b 0x24722e7c07312cd)) (q (w 0x1cc4f645d180e6 0x177e2c48be68bab 0x323a2f2c0730dad 0x162464e45e78b12) (w 0x17d62c48c908be7 0x27822fcc589121d 0x1cc2a0460180e6 0x180e0398a248a83)))) (q (q (q (w 0x2992265c0730995 0x1cc6b6460980e6 0x183e0398a688c1b 0x29aa310c0731325) (w 0x1cc1fa462980e6 0x18ee0398a6c87eb 0x287a096c0730259 0x1cc53c464b8b12)) (q (w 0x11c62c484708cbf 0x1922330c07313cd 0xe2c013464980e6 0x198e0398a968717) (w 0x110222cc58908b1 0x16241d744418b12 0xe3e1c78026875f 0x25a2247c073091d))) (q (q (w 0x1cc179466580e6 0x199e2c4898c85e7 0x21d2336c5891541 0x1cc4e3466f80e6) (w 0x19d656a80268ce7 0x83a2a4c0730a91 0x1cc016420f80e6 0x170e2c485c2805b)) (q (w 0x2d522fec5890bf9 0x162406f46778b12 0x1cc2ca40df80e6 0x6c62c481b08b2b) (w 0xea10ec0730439 0x1cc08e403b80e6 0x45e0398116823b 0xe8218cc0730631))))))) (q (q (q (q (q (q (w 0x1cc09343a180e6 0xbee03982fa824f 0x9a271c07309c5 0x1cc2d140279396) (w 0x168e039896c8b13 0x169233fc0730d4d 0x1cc4a745a580e6 0x1a0e03987248d03)) (q (w 0x1a62353c0730ecd 0x1cc40c469980e6 0x1ae6039884e8d6b 0xf7a35dc073113d) (w 0x1cc4e443df80e6 0xbc44b5857280e7 0x1b5e22786648d8b 0x10c4355846f0fbd))) (q (q (w 0x1b443ed869b0afa 0x29c0598987002a 0x2fcc0d28d1b00ee 0x1c62218c27f0bd2) (w 0xdf42be446f8a72 0x178c4bd437d895a 0x26b4061813f06fa 0xa443ed85e90da2)) (q (w 0x10c40b48bf302d6 0x10c65ea87ce86fb 0x12b41a385410661 0x90c4b84331829a) (w 0x8e2053c003014e 0xa7429a4243885a 0x15fc26d8d1c8a83 0x212c2e888488ddf)))) (q (q (q (w 0x1edc48b84508de7 0x34444f247038f82 0x7ac18685e105ba 0x9ec4048bb28e0b) (w 0x1dac382893d04f2 0xa7429a82f10612 0x22842b18679104e 0x1c162f18841061a)) (q (w 0x2262392c0fd00c6 0x227416e82270ba6 0xc0c2f0830d1142 0x1cae28d8c4e8e4f) (w 0x2dcc3afc063104d 0x19e4181872703d6 0x178c420830d0ac6 0x4fc0d187b48e4f))) (q (q (w 0x1d9e119803b1a6e 0x9e41008c7507d9 0x209c14e8767127a 0x7ac395889900c6) (w 0x265444e889b112e 0x15fc48d85630cf2 0x21042f0830d1142 0x80639387250bc6)) (q (w 0x1cac3b3cd111131 0x246c44e889b05ba 0x8042f088a10afe 0x174c3b34783861a) (w 0x209c382878305ce 0x1c94393820105fe 0x227418682dd1142 0x6a43da42018bc2))))) (q (q (q (q (w 0x4fc07e8077032e 0x251438988928353 0x22742bf862309a6 0x7ac28885170a32) (w 0x158c33c82dd16e6 0x178c42085e1061a 0xedc22e42ff89f6 0x1abc22a43b788a2)) (q (w 0x118c06786af8e0e 0x14fc2c985970b72 0x18ec11782c5076e 0x15fc311829d0ce6) (w 0x1aba382c57b13fe 0x164c2cb85b908c6 0x2eca1dbc3b70a7e 0xeda357c2bd04f2))) (q (q (w 0x15fc311829d045e 0x1c14065857b13fe 0xede576832c845f 0x226c3ee85ed045e) (w 0x158c313829d0b96 0xc0c27d85e31082 0xc3416e8c1d0d5e 0x6a401d422f8bc2)) (q (w 0xb9c117893d1402 0x265414e85e11136 0x178c420830d0ac6 0x348c0d287b48353) (w 0x1dc22e85570c32 0x188c44a87dd10b2 0xb144a0813f0afe 0x26540f9803b1a8a)))) (q (q (q (w 0x19e417882130c4e 0x14fc1db422f8ac6 0x155c30f870b0b72 0x8bc49e86af08ba) (w 0x84c28885190a66 0xc0c0d482f103d6 0x1f7416e85ed05fe 0x172c44e889b112a)) (q (w 0x189c33c829d0402 0x27fc2bf86230ac6 0x21042f0830d0af6 0x32d42ee41a98bc6) (w 0x22645a585a90402 0x15ec4ff829d0352 0xc342f188410bc2 0x2c941bf86b0845f))) (q (q (w 0x2ae4280851d08aa 0x8bc18182ed019e 0x136c5a5859708c6 0x246c4ff81a91132) (w 0x158c2bf857b0cf2 0x216444b830d053a 0x227444d885b112a 0x8042f188410bc2)) (q (w 0x1dc4f541a98ebe 0x21246cb881e8403 0x9e46e9422f9096 0xc3414e89db04fa) (w 0xbfe2b9896b0606 0xdfe1b58aa70711 0x13a21c4c53b1511 0x20fa1dbc84308ca)))))) (q (q (q (q (q (w 0x119642688430c0e 0x14063cd81af0f7d 0xec299c27d1279 0xea29fc1a5027e) (w 0x1b0449e811f0aaa 0xa7429f80990142 0x6e43c487870f36 0x372c677853b0eb2)) (q (w 0x18c2f0830d0bc6 0x1e3c62986b48a7f 0xec49e80b318de 0x178c3c88789053a) (w 0x15560d1813f061a 0x33b401e831b0279 0xec49e827904f6 0x178c3a5873d053a))) (q (q (w 0xa7401d403d861a 0x20fc1e786008aaf 0x28c49e85571082 0x15540dd803d18de) (w 0x5cc06b813f00ee 0xc340d185e300ae 0x1cec51b8af8807b 0x12a42be81bb0d7a)) (q (w 0xe5401e88270f0e 0x5cc072847f090e 0x68c22c813f00ae 0xc342f1895d022a) (w 0x6bc3d5853f00c6 0x149c328403d8f0e 0x348429d87ce8a4f 0x1eac39d853f966a)))) (q (q (q (w 0x149a2aac1b3037a 0x188c26985bf0532 0x10ec66c803b132a 0x1cec49e85630afe) (w 0x30fc12682791066 0x349c59988371876 0x178418687630e3e 0x178c40f87cd1056)) (q (w 0xd841b5855506c2 0x310c587403d807a 0x2cca293cd21188a 0x1cea2aac3611aae) (w 0x12ec35386dd0a76 0x12ee24387631052 0x6ec2dcc5cd1065 0x209441484e915fe))) (q (q (w 0x1c722e6c7870942 0x28f22eec9a11632 0x15f435e89650986 0x1806353873a8987) (w 0x1d8c23f84590052 0x5c26188370912 0x209c41485cd0dba 0x1f34415839307fe)) (q (w 0x23b42508825027e 0x171c235882d1046 0x209a00bc8250976 0x11ae27480298952) (w 0x12ee0928459034d 0x1e1c41481b908d5 0x130e259879e88d7 0x2574583828f1065))))) (q (q (q (q (w 0x6bc0dd87ab0e76 0x1b0c01483c5099e 0x20a423587630a72 0x4ec54840298f0e) (w 0x1284253818d1072 0x142a235c8290052 0x168c1e645cd8506 0x20cc23585cd0c8e)) (q (w 0x1cec1a8806f051e 0x20dc4148029036a 0x168e3868c0088d7 0x122429c870f08d6) (w 0x20a4411882d11fe 0x168a235c8270f56 0x209c23587630366 0x1c6a235c7ab1052))) (q (q (w 0x13a441445a38366 0xd6461f45cd8942 0x17340da85a30e76 0x168e3d588290052) (w 0xcf41b089091071 0xd141a0830a8b9b 0x268438e83cd042e 0x20dc3e6882b0c8e)) (q (w 0xc2c1f288388617 0x13a438781b30ec6 0x20b425085a30a72 0x1eac41480291046) (w 0x15521f2c46b103e 0x1cec41c836b0276 0x6cc0da87630616 0x20a401484e90b9a)))) (q (q (q (w 0x14e438c870f106e 0x2ccc5f0856e8617 0x17fc2f0814904be 0x156433085a90a32) (w 0x15561b0836b0606 0x14942af82990d21 0x20cc2ae89210f86 0xcf41ac845f1876)) (q (w 0x20843e6882b06d6 0x12bc1e68303042e 0x20e432389a10962 0x20a4014830b0aaa) (w 0x14e438c870f106e 0x207c3d585730e02 0x17fa10bc3e508d6 0x14fc3c3430b8932))) (q (q (w 0x6f40dc87ab0e76 0xf963b188290366 0x2ccc1b5835b187d 0x6ec41444998506) (w 0xf9424c873b0963 0x2c0424383e48a4b 0x14943c3882d1046 0x1e1c0dc88288a4b)) (q (w 0x15ba24cc4990ec6 0x17fc0c685e10802 0xa3c61f82d905ae 0x14941b082831522) (w 0x2d418644998932 0x62409f803c816b 0x2ccc2f0825d1062 0x2a4441481bd0ec6)))))))) (q (q (q (q (q (q (q (w 0x126439d852506c2 0xf42588786807b 0x1cea01ec4990e76 0x12663c381bb0506) (w 0x35c24c8b331405 0x310c3e781a3034e 0x1cec0dc8763188a 0x20a40d787ab0376)) (q (w 0x2644ae44998f0e 0x1cec0d787ab0932 0x20a40dc87630376 0x349c61f44998f0e) (w 0x310c09e44b18932 0x20a2292ca870446 0x149429fc7ab036a 0x1cec24c836b15be))) (q (q (w 0x15e459945258962 0x1f3a292c4990a4a 0x345c2a786dd133a 0x1cec41481b50f56) (w 0x256a2bcc4990962 0x6d43d585a382c2 0x12c439d84991052 0x68c00b838e8b9b)) (q (w 0x1eac2bc85cd1886 0x1cec2928829036a 0x4ec1b540178962 0x310c0d1801702fa) (w 0x14fc24c85a30932 0x5e1f284b10e76 0x1dc0d38c4d0349 0x12660a2863a87cb)))) (q (q (q (w 0x183a258c6371151 0x248c44945258102 0xbb400f82ea8a7f 0x209c18c87aa803f) (w 0xc7c0084579903e 0xb3400983c90636 0x1d4076818301ba 0xd84142828f0dca)) (q (w 0x2c821e4c00b096e 0xf261e485a3851e 0x173618d831f0019 0x187e4be81b50029) (w 0x3cc30f828b000d 0x5d414780750306 0x142c1b084b70792 0x5d614285ed0b46))) (q (q (w 0xd840ba85cd06d5 0x5d648382850b46 0x168c0ba8445120d 0x155c45d4175859a) (w 0x55c18685e1127a 0x6d43a5889704fa 0x229c3dd85e31762 0xf40f381e103ca)) (q (w 0x55c2ab42cd80c6 0x142e5d88cc70793 0x349c3ba83c90ec9 0x135c40e450b8a16) (w 0xf4285893d04fa 0xd841b5822100c6 0xf2449e450b8366 0xa0c13c874f0e7a))))) (q (q (q (q (w 0x18c01e81b50a16 0x136c18985968793 0x7ac07e8b0d0f7a 0x19e438082eb0a6a) (w 0x158c2b98393053a 0xf243d887ad0f7e 0x6a41b582dd0606 0x5d42f1830d0bc2)) (q (w 0x12d41668063007a 0x2ee2166c361096e 0xb5c006431384f6 0xe7a1e4c36b0442) (w 0xe5c016439f80c6 0x55c40e893d0a17 0x168e0c788931086 0x168a070c18f01c1))) (q (q (w 0xf408281b30bc6 0x23543b245a380c6 0x12842d187770bc6 0x63c40e893d02ea) (w 0x168e539884282eb 0x1f4c14e87f50a69 0x348429d81710bc6 0x12d459a8353096e)) (q (w 0x25f20b8ca910606 0x1f240d386238aee 0x32c457986228ca3 0x2cd41a984b70ca2) (w 0x18c01e8171096a 0x1dc40de874a86a7 0x2a0405444b5914e 0xd4c0b08b6700a6)))) (q (q (q (w 0x2cd45488171096a 0x5c6031803d06c2 0x5d40b882cd0f6d 0xd4e08f8a1682e3) (w 0x14d2311cdcb0f6d 0xf41ad836b0606 0xa3c324469180c6 0x3752357c11f0d5a)) (q (w 0x1e2414e86910512 0x6940d3816b01fa 0x14ec35786c10132 0x6e41418063007a) (w 0x5d40b886230942 0x4fc2f085888d23 0x224c1a986ad0346 0xabc1cb86828d5f))) (q (q (w 0x21744528063007a 0x2f0407e827d055f 0x2640d281a7027e 0x1284348853b0d5e) (w 0x1d640ba81710c46 0x6dc3c9417582e2 0x5d467787470eda 0x2bcc5e0417182e2)) (q (w 0x5d608a81a312ba 0x1f8c2f085571155 0x5fc5fb46918636 0xdac1af835b19d2) (w 0x4fc2e381750d22 0xf40b881150346 0x88c17c417580c6 0x5fc09e811105f3)))))) (q (q (q (q (q (w 0x5fe59081150346 0x1a466e981bb07a5 0x5c41b5835b02fd 0x1e240dd873c82ff) (w 0x1e6c0dd874e8d5f 0x4fc357829d0076 0x17842f1893d12b6 0xc7c18d869104f2)) (q (w 0x18c01e817502fe 0x26920bac1711642 0xd6c674417f8bda 0x7b413546af84f6) (w 0x1b760ca8d2b0c32 0xd0c19f82310a16 0x158c31d8673132a 0x210c0a2827d101a))) (q (q (w 0x6bc3f088a510ba 0xcfe0bf8063007a 0x164a382c32904d1 0x180c11584dd0dd6) (w 0x186c3698705065a 0x64c0a781f503e6 0x142c29a82f102a6 0x189c33c8995053a)) (q (w 0x142e2b987010ac6 0xb245b98b7b0b25 0x186c36e86d3058a 0x18ec339822b0462) (w 0x42c08481910076 0x265433c87010a16 0x64614e85630ae6 0x1e240c8881b1279)))) (q (q (q (w 0xcfc3c087950f16 0xf60bf8063007a 0xcfe41688231649 0x28bc4cf827311f9) (w 0x13ec4168823104a 0x16e2139c38d070e 0xb74139842d085e 0x9ce00b88290b8a)) (q (w 0x13a425085550051 0x1c3441c833f106e 0xcfe00b88271052 0x2f840148527042d) (w 0x1784139450b867e 0x10bc41988250762 0x1714285873b0876 0xe1c414882d002e))) (q (q (w 0x1244161450b867e 0x152421c84a30e02 0x18942e284e90ae6 0x20c400b88211056) (w 0xefc4d98a068587 0x277c412842f010a 0xb7466c82c309f6 0xe342f08801002e)) (q (w 0xb0e2e5883907c6 0xc2c1b1828d0dc1 0x10b441982870ace 0xcfc01484b71052) (w 0x18942a4430b8846 0xf6c4188cd904e6 0x9ce400833f0796 0x15944188cd90ddd))))) (q (q (q (q (w 0x2614201882f0aa2 0x108c185882504e6 0x142c161873b00de 0x20e401484b7104e) (w 0x1714414833f1002 0x20e42f18829002e 0xb0e386882684e7 0x9ce1398829002e)) (q (w 0x23d42c785491061 0x1cec4128333093e 0x1e404480470092 0x15ec4db897302ae) (w 0x1e600b831900ee 0x18442d284351815 0x40c07f80790c3a 0x171418c86630946))) (q (q (w 0x20843e6882b09d2 0x98c19f8829002e 0x11ac40f87ab04e6 0x85c41384890ec6) (w 0x85e1398bf300f3 0x85c16f8b350861 0xa613980790052 0x19a46f685190485)) (q (w 0x1e618e836b051e 0x4f210bc7010ae5 0x95c45840398072 0x9ce2378a348487) (w 0x982185c5530ddd 0x2dd42878885072a 0x98627a84f3116e 0x133c21d82ff06d5)))) (q (q (q (w 0x13dc27c85ff0942 0x14e43618847105a 0x22ec2bf86a904c2 0x18c2f181a90bc2) (w 0x52445e81e103ce 0x5343cb426189ea 0x98419e83610c76 0x13d40a481a9061a)) (q (w 0x178c4238063105a 0x9f431b893c8293 0x20b4267843b1ba6 0x265429c86c3108e) (w 0x18c44b84a70ac6 0x5243ff819f1176 0x9860f381e503c2 0x9f43a5843b0b81))) (q (q (w 0x13cc13088b7163a 0x67c45d853909ea 0x7840a487ff00c6 0x315a130c1e703ca) (w 0x9fc49e8b1d0c6e 0x158c4ca8261117a 0x211c41684f509e6 0x7840f3806303ca)) (q (w 0x134a130c19f1176 0x117c21d84af0aba 0x9f419e874b0e3a 0x2dbc2d5830506d6) (w 0x1ffc43087e50606 0x1c64378882d0292 0x18c0f282610a72 0x225a17fc1e103ce))))))) (q (q (q (q (q (q (w 0x7940a487ff094e 0x2212199c1e703c2 0x2bfc3dd84b50d5a 0x277419186c70e1a) (w 0x3304199889701fa 0x158c33c882d05fe 0x1ffc423806304c2 0x79c0f281e10292)) (q (w 0x230c2f3868a8667 0x7ac2888c570666 0x13d427982ff16e6 0x14e43878149105a) (w 0x158c33c8261108e 0x7840f3806303ca 0x273455c861285ff 0x2dcc178830316de))) (q (q (w 0x24f458e8c5703ea 0x1ffc27a84f305fe 0x20b4130829d0292 0x1b6c2b18679108e) (w 0x18c0f285730e02 0x1eea17fc1e103ce 0x1dc04080fd034e 0x315c0fa860f05e2)) (q (w 0xa3c49e8b1d0e96 0x19e417f88bd04fe 0x211c130829d0ac6 0x18c41684f509e6) (w 0x9860f381e503c2 0x58c4d48681056d 0x1bd425a81f506a2 0x2c7451f8c570d22)))) (q (q (q (w 0x9fc211828f127a 0x13dc27a84f30b0e 0x98444b8063105a 0x7940f081490ffe) (w 0x34543dd42ff83ce 0x6cc25a8dd5110a 0xc8c3b8870d15fe 0x22f41f085f513ba)) (q (w 0x225c45d84a705fe 0x1ffc13088350bd2 0x79c0f281e10292 0x2c646604149914e) (w 0xdf449e41e18c76 0x158c33c81e083cb 0x79e04084d483c3 0x9863a38d6508c1))) (q (q (w 0x1d9217fc61f0d29 0x79a199c7ad0366 0x79e3a688a9036a 0x1d5a19fc5190471) (w 0x1d2439a874f07be 0x13021b1c73d0e7e 0xa921edca390d96 0x1cec41387870952)) (q (w 0x1b421f0c8291066 0x10ec1ed4431833e 0xd444058aac87b7 0x120c2cf44358292) (w 0x210a230c14908f6 0x7d4178829d1b4e 0x266c0f38069002e 0x79e2b9896b0afa))))) (q (q (q (q (w 0x1eac3d681f50ce1 0x15cc4b581e70f7a 0x67c272807e83cf 0x3c02183dc88d7) (w 0x1182021c14900d6 0x4d447f804300ae 0xc095800f08f6 0x46a021c14900c6)) (q (w 0x3241fb82891616 0x59c02b806b0506 0xd742b640c98292 0x46e08d840306c2) (w 0x46c28a81e7033d 0x31e40c0893d0e5a 0x1124693836b09de 0x15c02f81670192))) (q (q (w 0x23fc035848900c6 0x2d4a02fc149001e 0x2e5403085630452 0x2d0413d893d0172) (w 0xd740068185090e 0x23fc035818306b2 0x341448149001e 0x17c0c1835906ba)) (q (w 0x4e409b88ff00d6 0x3c07e847b026a 0x10c03180030256 0x5241dd40438292) (w 0x2fb2030c36b00bf 0xa142e640b980c6 0x4ac021828b00c2 0x10e0a480630006)))) (q (q (q (w 0x18616b82cf0629 0x23fa064c1490725 0x524510411b8292 0x4de0a48c46826b) (w 0x4209cc1490b3d 0x52400640118292 0x1e0a48006801b 0x23b20c0c1491649)) (q (w 0x52458041858292 0xc560a487a8859f 0x2ea1c9c1491645 0x5245bb40bb8292) (w 0xf760a48a0e8777 0x31e2224c1491681 0x52465844618292 0x5b60a4816c88df))) (q (q (w 0x2cea248c1491995 0x5241d8449f8292 0xef60a483bc8763 0x24aa215c1490855) (w 0x5241f644af8292 0x12d60a488fc87db 0x29da272c1490c7d 0x52430544ef8292)) (q (w 0x13d60a489f889e7 0x224a0a4c1490791 0x161428a43c98662 0x69c0ed8b8d0066) (w 0xce1478b6701de 0x22cc18682dd145d 0x220401987930792 0x2e1c1348077010a)))))) (q (q (q (q (q (w 0x1c644ca862703d6 0x14e42b186090d7a 0x1d1c67482330afa 0xa2c1478285127a) (w 0x18c455885f04fe 0x336c15840339086 0x15f435580770142 0xbba077c8811156)) (q (w 0x25ac5b081eb15d6 0xac603188290ae6 0xac445680b301dd 0x22b2158c37d0066) (w 0xac44b0803301de 0x3be15881a506fa 0xca158c3cb1481 0x1abc1b543c986fa))) (q (q (w 0x3bc18184f784f2 0x2d5c211854a81df 0xf24456827d0fae 0x3be45580ef1166) (w 0x9e41b5827b15b1 0x13e629c86f08793 0xc84285c27919d1 0x1264421431d863a)) (q (w 0x33a428c834d0cea 0x9e419e879308ba 0xc741b583c904f6 0x18c414892f09f2) (w 0x126645680ef0f6e 0xc7624c831d09ed 0x20a418685e31435 0x1b9426a449980c6)))) (q (q (q (w 0x13e613b827d00ee 0x22b449c8d111151 0x8a42a284d91162 0x7ac24c892f09f2) (w 0x25ac3788a2705de 0x15cc29c857b022e 0x20a418d876d020a 0x18c45580ef0f6e)) (q (w 0x8842858303063a 0xcf437b821c822f 0x22cc1b583c91126 0x3bc08b884309ee) (w 0x7ac5bc40ef9156 0x3be41a80ee843b 0x28e445480e916ad 0x3bc16e827d1272))) (q (q (w 0x22cc49785390de2 0xc74458811709ee 0x3be13f88ab115a 0x45e13c8d270625) (w 0x20d41b883731021 0x152438082331076 0xc4e1b9836f0ae6 0x21ec189827f1009)) (q (w 0x9fc66a43138bc6 0xa2c171883505ba 0xb8e18988770a7a 0xdbc49e82330a91) (w 0xb8c13f883b06e6 0xc4e5a1818085c7 0xc761b883731439 0xdc6171819f10d5))))) (q (q (q (q (w 0xdc410bc2170639 0xc742f4883a863b 0x20ea171c2e310d6 0x67c2f48217842e) (w 0x141c48d857e863b 0x219c13f880503ea 0xb8e1b9836d05c6 0x1ba453a85e310f5)) (q (w 0xdbc2f4886b0afe 0x85c171886f06e6 0x29d4186887a842f 0xc74435857f0dd2) (w 0x21bc1b9836f042e 0x18c410421785c6 0x6144c24217842e 0x2240aa819a85c7))) (q (q (w 0x20d42f482dc863b 0x49408f897a86db 0x1a545b6873886df 0x1eaa1b8c0770fb6) (w 0x5c403189fd0d0e 0x1d6c29c84e90e1e 0xe8a1b9c4a10f8a 0x237a1d1cb350a76)) (q (w 0xefc38684e90db2 0x2aaa1e4c5390d86 0x126610b84a50946 0x13de3e381b31165) (w 0x85c0ce88070331 0x42c2b482ec89f3 0x150c1288ba70cae 0x136c2c684970a92)))) (q (q (q (w 0x1b6c4b5857b144e 0x85c0a881550ae6 0x142e29083cc85db 0x21ca287c30d1b15) (w 0x266c214831d1a56 0x85c2be85c509d2 0x18542148af48a4f 0x1aac085840f0826)) (q (w 0x10a610b857d09aa 0x183c28c821b1195 0x24f447c83f91216 0x20d413c85730be6) (w 0x349c1818d890bc6 0x20cc46e8a99159e 0x244c43880631872 0x151624480e88437))) (q (q (w 0x36222a5c4db11a5 0x22b22aac31f0636 0x15764d3815f1262 0x1e740dd86ad0ea1) (w 0x157427441bb915a 0x4340af81bb115a 0x1aac49441bb934e 0x11fc0cf857d072a)) (q (w 0x159644580e5113a 0x28dc46f85e111a5 0x15f431d86bd068e 0x22740d380770aca) (w 0x16cc426813f021a 0x269c0af879d000a 0x22b42ae80631066 0xf12086c1bb1116))))))))) (q (q (q (q (q (q (q (q (w 0x2c0a0afc9311bda 0x22b20ddcb5b089e 0x2cd429c86c302be 0x85c4fb410d821a) (w 0x159610b86168abb 0x186a000c2170001 0x85c30e4567842e 0x161610b89a28adb)) (q (w 0x18422c3c2170d39 0x85c30a458d842e 0x16ce10b88028b3f 0x7ba2dcc217174d) (w 0x85c68641ef842e 0x173610b8d428b83 0x348a2f3c2171a55 0x85c4ac45f5842e))) (q (q (w 0x4b610b812c8c07 0x302a213c217084d 0x85c1d0460b842e 0x169610b85a48743) (w 0xa82308c2170d05 0x85c1ef42a1842e 0x184e10b887287bf 0x64230ac2170d75)) (q (w 0x63c0a34191842e 0x10e0058042828f 0x27ca070c0e10c45 0x6d416a421780c6) (w 0xc96031832485ab 0x50230bc1af041d 0xc9c17941418aea 0x2e00580a885e7)))) (q (q (q (w 0x842054c67714f5 0xa9439d421183ba 0x1cca30dc8331052 0x1f121b1c75106c6) (w 0x1f0439987bd08ee 0x1efc48b8db488ef 0x179230ec1b50f82 0x155c39e46238846)) (q (w 0x66c37f8a610e9e 0x18fe49e857d1336 0x161232bc29f05e1 0x14841f945858b1a) (w 0x1ffc2728d7a87e7 0x1d5c01b82890506 0x1f1c4598c4b036a 0xde27b877d12f6))) (q (q (w 0x3b40c6828909e9 0xe3c1fb83bc8cd3 0x6d43ab806f0cd2 0x297406488b31896) (w 0x1f1c43e803707f6 0xde27b877d0906 0x20d40cf86b7091d 0x29ec47b88d1127a)) (q (w 0x19a441c838f07e2 0x6d43ab806f00c6 0x297406488b31896 0x120c3e3887d07f6) (w 0x1be03b84f70efa 0x82e10586ab0af9 0x1d5c04f828f033e 0x1bc4bd88b3036a))))) (q (q (q (q (w 0xde3e3803700ee 0x64418d848d10a5 0x9f414187ff127a 0x20e43fe88c50512) (w 0x1df40d7803700c6 0x22cc0da87570366 0x2c418a40378f8e 0x150c12885b880df)) (q (w 0x117204fc3cf190e 0x14e430486f109fa 0x44e08980148163 0x15aa128c58d0c31) (w 0x15f44b284cf085e 0x1dac2538aff0eee 0x2f2c14843158efa 0x349c145820487e3))) (q (q (w 0x1f02102c6e5050a 0x374a1fbc751036a 0x83227ec35d06b2 0x175c2e4456b8482) (w 0x9240f182b300fe 0x73c186819f1ae2 0x78e0e5838506f2 0x175e17880fd135d)) (q (w 0x1f4c14e857312d6 0x72c1ba851703d6 0x18c4114669839e 0x19a60e586690ce3) (w 0x78c07b819f0495 0x72c1ba81cf0cd2 0x175a0f1c5e301ef 0x15cc2a4896b0b1e)))) (q (q (q (w 0x1f6c1e788350b36 0x1b440f5827516ca 0x8a42b5820d0a2e 0x3dc0e58375039e) (w 0x25f425380630f9e 0x3de0f1897b0fbe 0x17a4368841b0fbd 0x24f4141837a83c7)) (q (w 0x123c3384275880a 0x1a522b5cb6500ee 0xbdc64180fd013a 0x1f7c13a848f1046) (w 0x1f6c0f187d3048a 0x15fc4cd86e90ad6 0x24f40e582290afa 0x92a04ec0f70d2e))) (q (q (w 0x27604e819f106a 0xddc1ba842104e2 0x19c20f1c1cb10ae 0x26d2122c1570ce6) (w 0x67a108c2490422 0x58c4bf82110ce6 0x8a43e78b1b027e 0x2f5404e807701ee)) (q (w 0x2741be81ac8493 0x2720d6c0770492 0x1a54041874104fa 0x6b60f181cb035a) (w 0x8a42a484db1069 0x78c07b8697079e 0x9263ef85e90da2 0x2adc5238bd30f61)))))) (q (q (q (q (q (w 0x1b4410884a7079e 0x18c186819f12f6 0x15f435e86ab035a 0x2743ef82490fa6) (w 0x6b607b81e30396 0x1d2108c2450d29 0x178425c81891a36 0x53419686c1067a)) (q (w 0x1f3c339829d027e 0x189c1c1838500c6 0x106c436823d0ac6 0x6b4108857f0dd2) (w 0x1f7c04e82490fa6 0x72c07b869703c6 0x2760e5885f0452 0x3de11082d91771))) (q (q (w 0xc7449385e70c25 0x1ff4462899b12ca 0x25941e2414d894e 0x15b42d241898952) (w 0x40c07f87cd1056 0x266c18e862108ae 0xf9c2f240ff8afa 0x15f43558425081e)) (q (w 0x6b625386048207 0x18ea0e5cd8b0b39 0x135c08b4211867a 0x9ec13e82791672) (w 0x8f66ca87ac8443 0x9163bd81b30f89 0x17842a88d8d0f69 0x16a42f185ff0666)))) (q (q (q (w 0x6cc2bf811d0dd2 0x258c0b8881d127a 0x372c0d989a109ee 0xc3403180170612) (w 0xa3c3f84249848a 0x14e43618b511416 0x1ecc12286e50492 0xa3c27e42498366)) (q (w 0xa3c677424b8516 0xc94030836a84eb 0xa140cf824b051e 0x1d54598866080c3) (w 0xe8c18486608497 0x9d403085190496 0x9240318017037a 0x1bdc3244061871e))) (q (q (w 0x1f6c57f869a8497 0x133c5de8d210a76 0x129c3ef4275966a 0x3594690853b12f6) (w 0x92c13a82f7966a 0x1b0c12481bd00c2 0x15ba030c30d0a72 0x17842008075051e)) (q (w 0xb64543818d0bfe 0xd8428489e305ae 0x1d603181711522 0x5c63aa85df0239) (w 0xe8c4bd85ab0239 0x1d40b8853b1a42 0x6f40318017166a 0x94208ec0610492))))) (q (q (q (q (w 0x18ec339824f0462 0x68c050813f127a 0x41c0808215034e 0x1e246608b7301fa) (w 0x1e8c33c85af0bc6 0x26842b185590cc2 0x1e043ca87a10612 0x924030811d19de)) (q (w 0x18603180170372 0x1e6433c81f505dd 0x168449e8a3b0ac6 0x3f408f86c104fa) (w 0x28c29d86ad0612 0x6e40708cef0f42 0x4760308063002e 0x2d6c2d4829308d5))) (q (q (w 0xc242a085590a6a 0xa440e780fd08f2 0x14ec35683a30fa6 0x15c459a80631a2a) (w 0x542bb8a1482e3 0x2cd42b88171042b 0x9260318017037a 0x26841b98963030d)) (q (w 0x29ec2c083fb01b6 0xa3c3e085d3168a 0x91418481b30dca 0x5c030811d0492) (w 0xa3c3e0424b80c6 0xe4c3de82918ba6 0x6cc372824b0896 0x47412482450612)))) (q (q (q (w 0x92e031801700c2 0x14645a2821d05dd 0x158c33082910cf2 0x6cc372824b01fa) (w 0x47412482450612 0x186031801700c2 0x47637282831869 0xa745b9812f05e1)) (q (w 0x372c08e8334825f 0x1840d9811d8dca 0x1a5c0588a22843b 0x1ffc5ad82330aa6) (w 0x324c376800d198e 0x9f449e828300c6 0x11ac240849e8163 0x67c18680b100f6))) (q (q (w 0x4fc10b828903c2 0x69407e8479023e 0xc9c051853b0d5a 0x2cd42b8821480f7) (w 0x25fc3c440b199de 0x14ec03d81a50186 0x5c10e80b10146 0x1840dc81bd00c6)) (q (w 0xa0c2a68dd48163 0x292a061c2890f12 0xa0c2488bb102c6 0x18c0618715166a) (w 0x30e03082890372 0x2c7205fc0bf08e5 0x183c2168721067e 0xa0c64980630dda))))))) (q (q (q (q (q (q (w 0x346c03b893d0e2a 0x9d210ac289034a 0x85e29c86c3051e 0xec10ec5e10da1) (w 0x9f414e893d048b 0x4fc10b82f7061a 0xa0c6908ccd042a 0x18c00b8715166a)) (q (w 0xa2429d80b1037a 0xf4a061c0610186 0x18414480790506 0x30c0dc80b11bce) (w 0x69c5b3857680f3 0xa141458dd28187 0xc346b28afe8373 0x1c540dc87510e86))) (q (q (w 0x17e432e812e8373 0xd441b084fd0b46 0x44c33c80570016 0x1c540dc84590ac6) (w 0x30c59a8bd3127a 0x18403c8cef0162 0x1e60318017037a 0x2c61418c350669)) (q (w 0x6cc03080790239 0x18c0c8801680c3 0x233438a8dca80f3 0x1b9414180610dca) (w 0x24042318664823b 0x10cc00e8aaf0326 0x183c1f984cd085a 0x7d428d85bf0a0a)))) (q (q (q (w 0x15cc36d85390e1e 0x1b943b087648323 0x23320d9c83500c2 0x6e637280610506) (w 0x6b4183855f0691 0x1df425389a10e3a 0x5dc3ae876f1522 0x5c6e589070eee)) (q (w 0x9f449e807900c6 0x1d6c372875d0ede 0x1dbc03c8532837b 0x1d6c0d986e50eba) (w 0x26843fb421780c2 0x6f418182170666 0x1dec0d981b9057a 0x476030876b023a))) (q (q (w 0x26820d9c75919dd 0x37a42ee41b98606 0x1d63bd80750efa 0x10bc1b08de9099d) (w 0x15c402b87690016 0x1d438a84590226 0x1cbc59a85390d86 0x1840d9888d0186)) (q (w 0x2bc0894075823a 0xc3418a40af8ae2 0x30c03a80af0ed2 0x4740d98b35111a) (w 0x2cd41c4406180c2 0xd4c50a897c80eb 0x2a057cb350ae2 0x6941a980531502))))) (q (q (q (q (w 0x2e1b08a910346 0x22b2061c4590619 0x210c45580330a26 0x47622c819e8227) (w 0x158c33c812f033d 0x474089412f970e 0x2b449e80c31166 0x58c0b0897d0ca2)) (q (w 0x220403a8747166a 0x5a061c061015e 0x47649e8063025e 0x22c42ed85f91231) (w 0x67c2a083030612 0x5c4218113023a 0x1d43a3876d00c6 0x24f400588b301fa))) (q (q (w 0x30c0d1835305be 0x2e03080af1102 0x2c1a8843d056d 0x6941a9805900a6) (w 0x18c59a80c30346 0x29444be400b80c2 0x14ec19389871782 0x18ec33e89b080a7)) (q (w 0x224c3c98347095a 0xc32061c8430a7e 0x5c06188b3055e 0x22b4421853f00c6) (w 0x1e4c0db8747051e 0x9f449e80610eda 0x1db43c981b70e8e 0x69c07e805300c2)))) (q (q (q (w 0x1e4c0db87470132 0x30e030876d0016 0x4760cf830d07f9 0x22ac1a385e11165) (w 0x24f408e85570c76 0xd4c0d386ad0142 0x14c421853f0186 0x2c3c981b70e8e)) (q (w 0x1843b68063002e 0x163427886188017 0xa7411582310b26 0x4764fa80c38386) (w 0x172c38e84ad01e1 0x6ce005881c825f 0x60a0dbcb870d89 0x5261ac80670292))) (q (q (w 0xaac2f482470675 0xd646bf814912fa 0x6f6141828919d2 0x2e1c1d68c150a29) (w 0x158c33c82ef03d6 0xc243db810500c6 0x15340de876d1162 0xa2449e828f19d2)) (q (w 0xf7c45941bd8506 0x22943f088ab061a 0x15040cf8843115a 0xd640de884315ba) (w 0xa0c3db8ce9020a 0x18c00b828f0512 0x24f400580610eda 0x18600580e10366)))))) (q (q (q (q (q (w 0x1b92070c59f0d3d 0x1e72005c00b00c2 0x7a2030c7a301e2 0x6ce14482831a4e) (w 0x1ffa0dec5e70059 0x24f20f4c35906ba 0x67c13e8cc70466 0xd9435f86270df2)) (q (w 0x85e5d881570936 0x64462b82270919 0x2ecc6748c7f0d1e 0x324c006800707da) (w 0x18c00b86ed1772 0x9f449e8283051e 0x89e08c8a9a8323 0x89c0ed81670291))) (q (q (w 0x5dc0c8831b01e6 0x30e414182890366 0xaac27741498016 0x2c0a481650022) (w 0xe3a0a4c2830512 0x38c17085c3077a 0x46c57b8183096e 0x30406280c70912)) (q (w 0xe3a060c0f30572 0xb82062c1851506 0xb3c06282bb0b86 0x60c0c68489090e) (w 0x89c06081db00ce 0x19e031831b01e6 0x1ffc0cf83df198d 0x4400681bf0d1e)))) (q (q (q (w 0x6fc03c830d000e 0x3400380110d1e 0x19c5d886ed1772 0x5c00581b30292) (w 0x24f4141828900c6 0x8cc33f406784fa 0x1fc0cf85a9198e 0x129c03c8217089e)) (q (w 0x1a3c0df8bb302ae 0x2ec4649800719d2 0x17c27a8b4903d2 0xd441b083591862) (w 0xa0c49e8067067a 0x18c00b828904fa 0x2ee40d78ce880cf 0x19c144828307a6))) (q (q (w 0xc3c28088aa8183 0x31662588ad0f26 0x22b43e081af0f39 0xf7c0cf8500818f) (w 0xd6c625848901e2 0x2c0608063002e 0x9f449e828f018e 0x6bc3ca8781047a)) (q (w 0x30418d836b00ce 0xf418640f18016 0x67c062403d8016 0xf462583470c76) (w 0x3c43c98843028a 0x19c1478063002e 0x32f201ec27d127a 0xd1c3e282730986))))) (q (q (q (q (w 0x1edc00584890966 0x3142458c4a818b 0xc6c01e877f0f5a 0xa3c063800b0182) (w 0x30418d8bf500ce 0x17d40de403d8016 0x8ac0f681f30c32 0x2654134826b0462)) (q (w 0xf417e40678ac6 0x187c3d840c18016 0x316004800f0026 0x1a063c1b50e9d) (w 0xe608c84e50072 0x2c087804305fd 0x30c2021c03d1642 0x2c841ae831f0dce))) (q (q (w 0xe4038811a81e3 0x43e18f8bf681e7 0x43c00880710269 0x154079804305fe) (w 0x2c840058187031a 0x156060803d018a 0x2c8402a822309e9 0x88c02f40f3807a)) (q (w 0xd7401c80f305fe 0x30401e8b2100aa 0x3c409e405f8016 0xd7401c804300be) (w 0xf4590800b00aa 0xbe400540558182 0x814674405f807a 0xe3a079cb21050a)))) (q (q (q (w 0x24f403c88a9130a 0x22b413c88430ba6 0x22943db8ce91afe 0x11240c283030fc2) (w 0x60c19188e3090e 0x154062811b07fe 0xc7c07980f11642 0x2c021805f027a)) (q (w 0x133a03cc03d0182 0x14e42e986c3122a 0x2242078c4a105c6 0x3c41c789a115fe) (w 0xb3c079807907ee 0xc8c243844911c6 0x17c09e8303063e 0x314590800b0086))) (q (q (w 0x15425080c1007a 0x1f5c06386c88087 0xe3c5ab86050bd2 0x199444c405f8942) (w 0x9409e83030ba6 0xea409f84a1083e 0x11fc22781850232 0x4641d4844905c6)) (q (w 0x17a44974025890e 0x941c7805f0c0a 0x35dc61c821b11c6 0x128412e82850306) (w 0xdc060803906ba 0x31402a8487059e 0x464001803d1642 0x3ca012c00b0086)))))))) (q (q (q (q (q (q (w 0x3417f40378516 0x30401b4043800e 0x6d43e34037807a 0x2a02ac8b30eae) (w 0xd04165405f8912 0xc1414a80798b6a 0x1edc42180670ae6 0x10a062c7e1114a)) (q (w 0x30401280ed14b6 0x10e005803d1642 0xd8a062c0810189 0x3143a340c78c3a) (w 0xe5c39e40c58f6e 0x6d40ca819308d6 0x2e545bc84770776 0xc1403c40f180ee))) (q (q (w 0x1ccc39e80670c06 0x9a40e1826b0ae6 0x1442033c563132a 0x30dc2f7859309b2) (w 0x1ef438184cf0c06 0x19c0da843b0f5a 0x3c4307826904d6 0x183406283f7018e)) (q (w 0x1bc438789950e02 0x14e42b185730d86 0x17b447182250432 0x3d42e480ed0566) (w 0x18c00b80c10bda 0x2a6401280eb00be 0x9ec49e803d1642 0x4ec01b800b0086)))) (q (q (q (w 0x3ba021c00b004a 0x178402a40678bc2 0x158a03cc03d0086 0x204455884319ae) (w 0x1e43a380ef127a 0x10c02a85e30f6e 0x2d42ff4079807a 0xdac18f847d059a)) (q (w 0xdc01280f50182 0xd8403c822100be 0xf402180551642 0x183c34b40258016) (w 0x24f403181cf16b6 0x35c0878010806f 0x1dc2a78036807b 0xde4ad895d00ae))) (q (q (w 0x13940038a911409 0x45401e8037016e 0x1e4ad895d00ae 0x1224325847d0bfd) (w 0x1c0ee835f050a 0x5d425b846e800f 0x18c00b80070b8e 0x94404811512b6)) (q (w 0x872003c30d0016 0x2ecc2aa8b810b9e 0x374c03b8a9104fe 0x1f6c404827904f6) (w 0x2ed401e81730166 0x454003837d04f2 0x20244ad895d00ae 0x912003c00b004a))))) (q (q (q (q (w 0xf43e9830d053a 0x14ec0bf8283127a 0x5c404800718de 0x257402b811500c6) (w 0x2c012895b027e 0x1af451b8430800f 0x2ecc25380378afa 0x1f6c4bd81d712fa)) (q (w 0x256c09f8057007a 0x257405189af0a76 0x1e12021c283022a 0x133c4494055970e) (w 0x4ec4e986f70cca 0x1b0c0ee8b571232 0x4dc09f82850a72 0x28544ad8043071e))) (q (q (w 0x2bcc22780ad022a 0x5f41b5405f92ba 0x17c01c84e501f6 0xe6241895b000a) (w 0x17e1b5817d0601 0xc8c4a486d700fd 0x2ecc34884a700be 0x25ec0e681d712fa)) (q (w 0x257402b803d039e 0x10c241895b027e 0x1c01c8115135e 0x2da03cc00b004a) (w 0xe2c235802704f2 0x38c4c084890552 0x7644c38d1707f6 0x15c021803900f2)))) (q (q (q (w 0x120c003895b12ba 0x2c0128115135e 0x121c0888b4e8073 0x25741b582db027a) (w 0xc6c0ef8025022a 0xe601c80438016 0x4540eb80d7021d 0x1e64ad895d00ae)) (q (w 0x12b438e84890721 0x256c3608367135a 0x280a03fc97b067a 0x1e403f805f02fa) (w 0xf44ae8057135e 0x256c08a836b04b6 0x105c20a8402807b 0x97c12e8279016e))) (q (q (w 0x11fc06484bd0506 0x44072848314ba 0x256c4ae80571a2e 0xe4021803d063e) (w 0x9408a89af000e 0x6e44bd40798016 0x10c01e83230d9a 0x15c03c80070072)) (q (w 0x2c012895b12ba 0x1c22c8038800f 0x1e005802512ba 0x24f2005c67708fd) (w 0x4fc1084025814a 0x2fc5f5836a8073 0x34840d2809d06a2 0x261c4898163024a)))))) (q (w 0xc3417b403d973e 0x1b34184854109d2 0x1c51687db042a 0x1f4c37e87cf017a) (w 0x18e407e853b166a 0x439a42 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,33),(5,108861718675571),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,12214255649),(15,767611684168065468537604784168),(17,7261360160768999016160686343028808),(18,113809185431598),(19,8523418195731351330930),(20,12214755382),(21,355810211233259546),(22,17044175241230),(23,1139544860908814445),(24,113261307879439),(25,1085496165540290656),(26,9150517408498885935224),(27,361520204356348617672394137626),(28,851265549442179127),(29,481917599077490714),(30,102815008792721),(31,10551947470165694996502),(33,56220917383845510288384097),(40,129660024460957366941220875),(41,102815008694368),(42,91282385702912712545787951),(47,455612715134419536797964042374),(48,9298276037809067155484),(49,183),(51,16979976288),(52,86445058939785592957034518),(54,4169401053257620783118),(55,113811198754951),(57,12987210468605815431200),(58,87421711687776),(61,9187410881251128074295),(77,37783175096033157212422223),(79,60149737269758787654810196241998233606),(83,8671005642625087955083),(84,1040445323443585139),(85,9150620991290315456632),(87,113810125070432),(88,1121483179171127326),(92,6936818043812565958807),(93,98968060395688),(97,503637012683250568798615480422418822086662),(100,116561924391106),(105,2028471242300489109506482273075206),(111,8634112117639264075814),(112,1472695771055865862),(115,6862837367098044964922),(116,1117024664487215311),(119,15704907872),(123,1103483625075359774),(124,819738701105192983),(127,450639494108667306447139495961),(129,436892599731879950),(134,131952066846832),(137,579412159302797667084332818449),(139,788216806745776158),(141,13691797657),(142,4125794401421121043079227024865435404541706246),(144,127008761045161),(145,1116994968343756832),(147,1134993972884930590),(148,1585329197751197713),(150,307045703955184262902748815392),(151,47152719195987749615919164),(152,1134993974025781278),(156,116562125701262),(160,911200039874400415334211051617),(161,1585335794820972573),(163,102265050619931),(166,583966414772609378673503750622413647503383),(174,27202970889757340920266758),(175,12987588777574201688161),(182,6641602578040927518875),(183,927843788423544859),(184,74961038484312186732077081),(189,711654513233231905),(192,16711778498),(196,1932097572563058717),(204,1288047087694594070),(205,1288047087694594062),(206,1288047087694561294),(207,1925234),(208,1053956125546889354),(212,16980508762),(213,279806791223248854758038175773),(214,4612231017211466883163),(216,5111761502069724527681246530904114),(219,69519949675059811975553046),(221,7505063545427742659016489777913906),(223,80273610948643),(228,873790146729820294),(229,76170960274961866420994145),(230,873796743799586950),(231,124804368777350),(234,14905419600110310195234),(237,873797843311214726),(240,517946396431826966),(241,770195809891303502),(242,12550660142),(243,569508639837213497454177411094),(247,255045873156951779398740230154),(253,10847144907794660253702),(254,86871888060443),(255,10552375365456609140750),(256,113812741693455),(257,1135035757279961163),(259,9298240005716868595754),(261,9298240005716868825102),(262,8523413684433464967302),(263,53332421115933),(279,7261682063565781206096727329161263),(284,7584153680),(285,10994736874783114616842),(287,8486434621845811880075),(289,138555109081181),(296,247603725516224686323537100806),(298,1414190210337841178),(299,1135043453593067613),(300,932356183070220359),(304,12987642814167827873808),(336,143617366974359995321851920390),(337,11289920813158069854226),(338,12987016787981905428497),(339,233649375363086),(342,1585335794821455904),(344,936862533691891787),(346,1417262),(347,56826413423925238221193362),(353,819723858168168480),(361,927828391099752463),(362,3579082724898160951313),(366,15705333875),(374,10688513161489111981268767336894274006150851846171),(377,7600707109152417374230),(378,1135020362305347662),(379,9297875171808539025424),(381,911200040096166714914433204321),(389,4612203994514123972650),(390,2072690),(392,8523413689381267243055),(393,1121528813870244034),(395,8855274878243026100282),(396,409860003831472142),(398,10551947481160811274251),(407,11585073224685896048666),(408,940939013525403961419945697309),(436,23879015370781403396653070),(438,1859771),(439,1134994527406342268),(440,62266837758503016538882063),(441,74961554988639900180160542),(445,62265066808017147323080719),(447,9335174029561080381624),(457,127007485771918),(461,1468216364308684806),(462,1468229558448218118),(463,11678310534),(464,123323420671525002857275424),(466,203417369329699),(471,8486430097902803140723),(472,76473708761179823164465352),(475,102265050841120),(477,14161666190),(479,193520556703776),(480,1855545175393804320),(481,74962293200719307437891782),(482,193520556802080),(483,206716307046456),(484,9298239956231530438688),(486,206716307144808),(489,810742502202245148),(490,12175256457150223441930),(491,12175328513094859710474),(492,12175328519691929477130),(493,37783101309056312617992209),(494,1085484072456282306),(495,2535581007247792588184223685558303),(496,106394327382983651711434784),(498,819742553892372495),(503,113813212414094),(504,62568368277671416878448778),(506,32989308600346),(508,1693419988130267192),(509,14161174642),(510,76170960639791922366119983),(518,12322906976431257542726),(519,1504246261309063182),(520,1504246261309030414),(521,1504245711217672206),(524,13960339651),(525,109412029908202684592807978),(531,15053052125886106181711),(532,138851324195685375636296540695680367312906),(533,12617941163),(538,6899902025021552533650),(544,113809520910451),(545,9298244509316563935374),(546,1085454382152228894),(550,72543260848257847549747343),(552,202317723697232),(554,1522266157712302098),(557,623996742093032377856596467912),(558,202317723697256),(559,1711436585663037500),(560,12081029262),(562,1080977172749303840),(564,114856808354456190638047292),(566,70730646882074903283318943),(568,7505115550093174195750185911320626),(570,623996742093032377856596476104),(583,463901001343385614),(588,2515308503280075556285756197109812),(590,1558296054712582170),(599,954878033860771985),(600,91282385365116349730709551),(602,8523413692131724148910),(605,10671415411),(607,1585329197751205905),(608,106390084321065885076029457),(609,4612231017210728374301),(610,10551974491763392094230),(611,9150670557827942711496),(612,10551947470165694996494),(613,355801964828901393),(616,1711436585662906428),(617,202317723664464),(618,17594266599438),(622,194620672491619),(623,194621209362531),(624,194621209395299),(625,481918149437284378),(627,11437814574651831443511),(628,6510313504),(633,9187564043223227007144),(636,1002817873374779577945752330262),(644,1139547057247461528),(645,1693419988130259017),(646,13909362977973501091862),(647,1053904992081813597),(657,13208413748962376736809),(658,463901001343295505),(659,2028481148238765635681188743208983),(660,113652309244507547402813512),(661,86445796998699725688659990),(662,7302553858654636807934968194465862),(664,837769589873172507),(665,1187886),(666,30790016974870),(667,4464634536726974890016),(668,413),(669,10671497351),(672,517946396499173398),(674,1080990919330226329),(676,58830449360938),(677,8855491060922825105507),(678,16711639221),(679,113810125037703),(683,4243233054552609906714),(686,264949393471234821048244518918),(688,10551974489564368805902),(689,432),(690,1787947744971800582),(691,1823976541990764550),(692,1612345298024603689),(694,1841990940500246534),(696,113810125070475),(697,420),(700,6863008537417177366542),(701,416),(702,428),(703,424),(704,127007485812883),(705,1117024664419115104),(706,247613398103517339262421909510),(707,1837523629186318408),(708,8634004020802041372698),(709,114852565094406983399596124),(710,1751918947952836614),(714,63779392602162),(716,9187564043226314096814),(719,1769933346462318598),(722,15052993577442152669216),(723,17594266632214),(729,15089702383366206349318),(731,10552375365456609140758),(732,17531121683048928624328710),(733,8634112156672665083962),(734,940939013525403965817992208413),(736,15053106169082507141192),(738,6510215200),(742,14942074387581001416719),(744,517972787932479526),(745,66528037625912),(746,63779392733266),(748,1080992561818869856),(754,53332488618016),(755,14351814606019314769930),(757,138554170097779),(760,136905372786883),(761,9298239943588489093232),(763,113810125045895),(764,1135044010798555251),(765,13892837511),(766,9298280537012527595635),(768,6715263414508234129433),(770,563016481593196636),(771,62128917176352),(772,3154460710),(773,193132550029904561722414415878),(774,25233924197),(775,56628540203022),(776,30225322453890246868385806),(777,14315123814493904920648),(778,2535566149850188328264132368547871),(779,53332421107741),(780,14315123789751604543522),(781,106394327382977051152007200),(784,355810211233259542),(785,114905475416096),(786,8634112154473641828406),(787,3547451),(788,436899196801646618),(789,9298276032309361516649),(790,1000289707918863523600560095266),(791,3350797),(795,11142315362309506523183),(796,87421308977176),(797,517946946456313882),(798,3383583),(799,4746544415961649948650768055918618),(800,563003285104230429),(801,104581381609634144050708506),(802,3547423),(803,9150404784419448447030),(806,13097638680886774136866),(807,96217939001483),(810,70728027219216661935603818),(811,11437499269896189689875),(814,8486322008206566809616),(815,12987642848256983834656),(817,409860003831472150),(819,9298276019114752237646),(822,136905372278899),(823,91282533493061179851268110),(825,517946396431958042),(828,3547447),(829,114852565058373786857340957),(834,16174022672),(835,13872496542762679066649),(839,80273610948709),(841,107212048482320),(842,711649014735487006),(843,1035908187906162790),(844,409868250168680467),(845,1080944184179867760),(851,53331615752209),(853,3514703),(854,113810125013137),(858,481935193277063238),(860,37783396492986988374745143),(862,3514715),(868,8855491084563197567006),(872,1053922586415644778),(877,3449191),(880,819754099772031030),(884,3481963),(886,12080783472),(887,517973337956999210),(889,70730646787462470421659686),(891,16912711773),(893,13577312604388663763017),(894,100615985537169),(895,10551749296938616569873),(896,3449203),(897,13577884589031882063902),(900,70729872118832601561677962),(902,68725987041312),(904,1135009369000501275),(905,1080977166776877137),(906,16711590045),(907,11585118278274758623261),(910,563016481593065532),(912,1121522761589727334),(913,1040445877024596103),(916,12617949363),(917,108203325485551235583762470),(920,86444025705962277106475040),(923,12322934001327489499150),(937,12766061198457352970266),(956,4612194978516896579613),(983,126455918223462),(993,4612231017211802509372),(997,114363101986891),(999,819735405792378934),(1001,837749804301860922),(1005,927821796849270862),(1007,80273610948698),(1011,1080965076914143279),(1016,8855364983771751915550),(1023,1135006073687965820),(1028,16980025497),(1050,1532018),(1094,716158662616424472),(1119,7600878292668978028559),(1140,1612416773058781282),(1145,13356465085309967097903),(1146,1058459725644046478),(1149,837722313356206107),(1153,1035930175721955355),(1157,8855148803294063091727),(1163,8855148803293056737310),(1164,1080965077316993168),(1165,3481959),(1168,66528239034471),(1171,12987052816778052313120),(1174,1360143716006092842),(1175,1135039063197065312),(1177,7600900817820719300686),(1178,69519064483545852848431127),(1182,1425454),(1184,1360145915297783822),(1185,91280762353413126405472270),(1187,14020088509750865256508),(1189,8855473083357954695207),(1190,1657391190910009385),(1194,1058442130840871051),(1197,10671571097),(1200,113811198828698),(1202,3514721),(1205,3449143),(1207,1053929179525505054),(1208,8486322025257252274310),(1209,3416379),(1210,12322780866295170981919),(1211,707150362641645626),(1212,614087779435475878840921088039),(1213,1134987379708313724),(1214,80273610948704),(1215,6862904954082770862138),(1217,896312544523829383),(1218,127007553347786),(1219,12550660243),(1220,3481903),(1221,5866722219609308266574),(1226,3547439),(1228,3416445),(1229,3514655),(1231,69823288434587174737920102),(1232,68727597850680),(1239,1597590),(1242,8633913992245169733770),(1243,3416411),(1244,114857250725033190141812796),(1245,114363102470286),(1246,108203104070562660382826534),(1254,13208413754460270542886),(1256,8633787858466026315806),(1258,1053968764360220768),(1259,85768349671451),(1266,1035927975893524519),(1268,94904624852840169098043423),(1272,1116994970222583835),(1277,6862832853051513225232),(1278,9298275992726473170974),(1280,11142315338119445266446),(1283,827014676003959742973000204302),(1284,8486430100651850752134),(1286,12322933991431280402446),(1288,87421510336535),(1289,13208332681418425950255),(1290,113810125013127),(1297,563012083009732650),(1299,3416427),(1301,68725987049504),(1302,113810125045905),(1303,127008761307302),(1304,9298086821201158496334),(1306,14020088508102268911676),(1308,1657393389933256784),(1311,563003285842821152),(1313,1612398074918617126),(1315,12322861933837510909966),(1316,12765709902292852490266),(1318,113812541137055),(1320,87421510361227),(1323,113811198828691),(1327,6715263390866586460175),(1335,138555176222744),(1336,563003285842837578),(1338,13356005721448725102666),(1341,127007687565462),(1342,262466865186225991416331452422),(1345,114363102093451),(1346,111230326070596808081154138),(1350,1974318),(1352,16980050077),(1367,30226244894692669781499910),(1368,10551893412126692392977),(1376,10671538315),(1377,100949253977952506867752974),(1379,12349513885),(1381,113812742332555),(1382,10551803340134145040398),(1384,10551947454772330766350),(1385,86447493973113648301703215),(1387,1116996623987441784),(1392,1080966172666748955),(1393,127558852821199),(1400,12765583798203610259485),(1406,127008760471591),(1412,9298244509318241714379),(1416,14094483479),(1419,16980582641),(1422,8560329705972183711912),(1423,1035913683047768091),(1427,16711647385),(1428,39881586467469552325583787078661169178),(1431,1612416766616059942),(1433,101716369547318),(1434,10671595667),(1439,13651153627726985224245),(1443,113808983597131),(1448,138549069062174),(1451,131955220938833),(1453,8523413689381267292294),(1455,1035943376841785478),(1456,8633913992245169840270),(1457,87421308977242),(1458,13893132430),(1465,11437499272096421175334),(1471,127008760782983),(1475,1035927976296177703),(1478,1040445877024710791),(1479,13651113095330943262770),(1481,711647911263723535),(1482,927828394320977935),(1490,12987016787981905813536),(1496,837768498281513018),(1497,98967590600794),(1501,127008760971335),(1503,1134992874514653275),(1504,716157561896435770),(1508,837755298839748666),(1512,102266325909520),(1518,109412078534791),(1521,138548934877277),(1529,11745353863),(1534,16712007861),(1543,1085466476847177758),(1548,13355929156955920621615),(1562,1121498023584841758),(1564,136901748301977),(1566,8855364996965891448886),(1568,7600878300365559554063),(1570,87421443252359),(1572,128656552321179),(1575,13208386729564038815782),(1579,1035926881885814886),(1630,86869069873182),(1632,11437499272096421175318),(1635,1053941280395296874),(1638,927840490828922958),(1644,8633913996085943459883),(1645,113256879095883),(1651,702641815480746077),(1652,98967590600800),(1673,123617129618052973334986786),(1675,87421711753363),(1680,87421711687819),(1683,12147990681),(1690,11437526291494759424041),(1691,6288294709540321106910483858055195),(1696,549957784193497929607120731413282958934050),(1698,11585037196439035723823),(1704,86441553765684210439553055),(1714,1134986277444886544),(1715,1080949679992332315),(1726,127006680727726),(1730,9298240005716868702286),(1733,1135035756072149085),(1735,57495520299320238845096499909224529946),(1739,108203104088588605979025455),(1741,837768498281324602),(1750,86447494099215536036773902),(1753,7600896314764337471503),(1768,127558852329543),(1771,6862837345655286128655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577453 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cd43ef813f006d 0x5c201bc53b1a42 0xbdc01b87db00f6 0x1f3c05e81e1061a) (w 0x14ec59a87d30dfa 0x4fc690863901fa 0x94c03240378086 0x8c41e8805107ea)) (q (w 0x41c080862f0ada 0x10e2be81030b4a 0x223469386070dd9 0x5dc00386110086) (w 0x1a3c37e87cf017a 0x14ec59a8d21037e 0x2843ed87df127a 0x69c356813f00ee))) (q (q (w 0x34843e980370346 0x1d401bc53b166a 0xeec23f403d807a 0x1c8c1d587088087) (w 0x345c32a40038006 0x83c3cd4051988a 0x146003889b00a2 0xa2c4048285198d)) (q (w 0x13a421d88d31b16 0x1443a780070b8a 0x196c69a823a80a3 0xd0c2f385670c32) (w 0x19cc31d832f008e 0x2b340a2810b0212 0xf6202bc29d098a 0x10a408585650d46)))) (q (q (q (w 0x1884293814f02a6 0x12d4444802b0126 0x22e43f7827f127a 0x1efc0318831000e) (w 0xf8c24182dd00a2 0x19627d886d0236 0x234c2a286071111 0x13a203cc2dd000e)) (q (w 0x212c2f1807b9b16 0x196003807900ca 0x10bc03cc28f0e9d 0x1fe00388890b8a) (w 0x23642a885ab0395 0x1fc1d8843f098e 0x21b408d848911ae 0x1e6a03fc065090e))) (q (q (w 0x178c4258a9100ae 0x191433c862711b2 0x174c2b185ab0606 0x232403f88d31242) (w 0x1c45c87ef00ca 0x1443df80631062 0x1ea028c48911ae 0x146028830d000e)) (q (w 0x16ca02bc42d0bc9 0x9fc4694065811e 0x171413e874f0876 0x143c1e2407b800e) (w 0x4140ce863d0d86 0x1dc16e80270f7e 0x60424083ef096a 0x20c4003886d074e))))) (q (q (q (q (w 0x1ec028877500c6 0x2dcc181837e80ff 0x178c425830d090a 0x20c446481f5162e) (w 0x1ec49e85630cf2 0x236203fc06300fe 0x226c03f809d8e1a 0x1c274407f800e)) (q (w 0x1d3a050c89b0952 0x2843cd803d0d4e 0x222444d80ff0f7e 0x1dd4031800700fe) (w 0x1ee03d893d00a2 0x1ec00385090139 0x1fe44d879b00a2 0xf1c1dc85410931))) (q (q (w 0x4cc15683c50d0e 0x14e431a86c30e1e 0xc2400388b91136 0x1ec46b80631062) (w 0x1fc15e80510eea 0x20d42d5853680ff 0x1c2f188d91b16 0x235c03188310612)) (q (w 0x212c028877500f6 0x1a9c444407b80fe 0x1d3c0b086d10bf6 0x1efc59a803d0346) (w 0x1e6c03d80fd020a 0x1443ba80631062 0x5442d340518142 0x6c00e85d080f7)))) (q (q (q (w 0x12c026854880ff 0x2762058a748097 0x224a050c70d0ef9 0x54c01640ad91f6) (w 0x7ec329859f0112 0xa7466082f1060e 0x1712016c5630cf2 0x70413640b5886e)) (q (w 0x15b436a40b78386 0x15b421340bf89c2 0x31630688c08183 0x31e3c38617104d) (w 0x35e2f284070939 0x207a063c0c71051 0x20e2071c8450a4e 0x35c12184a7029a))) (q (q (w 0x15f44cd819b0b4e 0x38e071884281cb 0x3ae05682ad0e21 0x3c615185cd0cd5) (w 0x3c2079c1c9145d 0x186207ac2c1019a 0x159c32d40fb8bce 0x10bc2e240ff8476)) (q (w 0x41e085819c8203 0x19626a80650b4d 0x19408581090ad9 0x4462c48892821f) (w 0x210208cc0890335 0x392099c8530e1a 0x3962be86bd02ae 0x35a09ac3dd083d)))))) (q (q (q (q (q (w 0x35e2be86bd0952 0x120c25789bb0191 0x1d3408288f50ee6 0x32607e89af105e) (w 0x214a09bcb291139 0x20fa09dc841147e 0x23c083413d862e 0xc343868890811f)) (q (w 0x5161868852820f 0x71c3f78a230ff9 0xcc43c741498386 0xab4389414d9112) (w 0x9f43a24161877e 0x14ac299403f807e 0x1cf415686cf0c8a 0x2104253883f05aa))) (q (q (w 0x5c6421830d10a6 0x5ce08284890ec9 0xfc49e417182e2 0x266c179852b017a) (w 0x2843b641758afa 0x414050c48901f2 0x18c186817102ea 0xe8418688a282e3)) (q (w 0x1f7429c80650d86 0x224c43f8663112a 0xc3407540658cc6 0x210429c85a70d86) (w 0x3bc49e406580ca 0x4620bec73101d7 0x228c1d0810f0b66 0x1b0c07287dd112a)))) (q (q (q (w 0x3962be899b0a72 0x63c031817d061a 0x15f44cd810b033e 0x21fc0838880821f) (w 0x43e0328171021e 0x1f4442080e3107d 0x1960318065021e 0xc640158533117d)) (q (w 0x209c4128531103e 0x1960318065021f 0xd2a08cc0630141 0x35c3448461057a) (w 0x70c12780670bce 0x19cc31d8077127a 0x55c18c831d1aa2 0x19e2f6857d1336))) (q (q (w 0x41408c8b170352 0x5f6244876882e3 0x1940ba810502e2 0x2ac45e8893c82e3) (w 0x149c2be899b0c42 0x1f444218841107e 0xb20b8c171108a 0x5bc0a787dd0036)) (q (w 0x198c29582f113e2 0x266c0c784d50b4e 0xa742b9896b0afa 0x39429e80ee805b) (w 0x3544033893d0476 0x93c2be899b00c6 0x11c2b286590c76 0x70c084810b0632))))) (q (q (q (q (w 0x7a033c1570ce6 0x7441828d410aae 0x220430b870d0696 0x194c033888f1106) (w 0x179c2cf85670d12 0x18ec0e1824f008e 0x13ec0ab83190ce6 0xa742b9870112d6)) (q (w 0x14a200fc10b0212 0x161c1ce85ad00da 0x40c2d986a10dc6 0x9f449e80930056) (w 0x21fc49381010e8a 0x22843ee88951126 0x13ec016810b003e 0x19429c870f0d86))) (q (q (w 0x184c274401f82e2 0xc74071807b0b1a 0x210441f8927011e 0x21143e888511086) (w 0x1b0c4cd8171003e 0x7e03185390afa 0x7e00f8063021d 0x210c45985d91831)) (q (w 0x136413f8544805b 0xa7418c859701f2 0x1dc53d844f00c6 0x15cc38080fd0726) (w 0x128c21c858480cb 0x194420873d02aa 0xe940858109014a 0x29ec22785730e02)))) (q (q (q (w 0x2b42e284e907d2 0x1dc2be899b0336 0x19600f80fd0726 0x16441b085ab1b59) (w 0x19425a84d9030e 0x27c405684e90942 0x1c04062819b03fe 0x160406d870f1336)) (q (w 0x2a429c857d0ae6 0x119c227818f00c6 0x3f41c9807714f6 0x73c0794065803e) (w 0x1b621185c480cf 0x1dc1d3841f015a 0x7c052c4d50b4e 0x8042e2406580ca))) (q (q (w 0x1d92062c3a709aa 0x122403b80f90992 0x29407e81050726 0x15f44cd801f00c6) (w 0x12044cf406580ca 0xa206dcb6509f6 0x24f2032c06300ca 0x1f7c0378b7f11e6)) (q (w 0xfec1e5805b0632 0x29ec028898500ee 0x3f40cf84230726 0x15ec06285c5144e) (w 0x224a02dc01f00ca 0x3f41c980770632 0x7e00f805b014a 0x19402dc70d0289))))))) (q (q (q (q (q (q (w 0x7c421801f1082 0xc242868686803f 0x22843b588a30b56 0x532037c0f900cb) (w 0x2964cc89b712e6 0x30a062c5f10625 0x1c04134894109ba 0x30e2b189950ae6)) (q (w 0x366a071c5191ba1 0x214a072c2831a4e 0x1c00f40f3946a 0x33645118838803f) (w 0x3e631288311066 0x2342028c0511155 0x7040fa88b50c2a 0x3e414e85571a6e))) (q (q (w 0x26542b9896b0466 0x159c34640f98ac6 0x21c06682990696 0x27a42718255011a) (w 0x15e437781770cc6 0x1f3406388270a62 0x189c119818f105e 0x7c03180070ac6)) (q (w 0x27a44f28d36818f 0x17b4063829d0aae 0x25ac4ca862701f2 0x7c03185730ac6) (w 0x20e2063c0510466 0x3d427140f98e1a 0x63c2bc86630076 0x18c29888270f9a)))) (q (q (q (w 0x3d649e80c700a2 0x1c443ee889507bd 0x1822080c15715c2 0x1c3444e41038466) (w 0xba4081410f91be 0xc3408085a70076 0x24f4063805101ea 0x260c4b840c7800e)) (q (w 0x4a439d40f58842 0x3bc29c86c304fa 0x4060318833018e 0x165c2c9846308a9) (w 0xca41ea8546829b 0x170423485e5174a 0x14e438c86c30d4a 0x154c44a857b144e))) (q (q (w 0x135403e803e82df 0x1bec0b785b30216 0x2b8438887dd0aa6 0x1440ab81531206) (w 0x14e437880c701de 0x7c080857d1336 0x5be38688d080fb 0x90c27441719132)) (q (w 0xb2430c80a10a46 0x8dc2c985e709e2 0xa7433984db049e 0x15cc38086db0c76) (w 0x25a050c5a7020a 0x18cc2e08ba5054a 0x151a04bc5650ada 0x225404b8049008e))))) (q (q (q (q (w 0x1b0c2a9870d0df6 0x15ec51385390de2 0x5d62be899b0336 0x231408c812d11c9) (w 0x18c0a480a102ea 0x424077826300a2 0x43c2d381050216 0x31c077807d02e2)) (q (w 0x6a203ec01f0202 0x349c3d740a182ae 0x22643b986170f32 0xd2c0c4814c825b) (w 0x416486890d62 0x70c11b85930bce 0xa7433984db049e 0x15f42b987010c76))) (q (q (w 0xc342d3810b0212 0x2842d38105025a 0x7c080807d0bda 0x1c06380ef00a2) (w 0x28600f890280fb 0x134a063c1050231 0x6c21d80970a3a 0x31c26a82f1007e)) (q (w 0x14e437886c304c6 0x15cc4b5857d1336 0x9ec5d9403f853a 0x18c01f806f1a4e) (w 0x54c13c88950fba 0x51c57080a1029e 0x18c29881570e22 0x1f42f0807d033e)))) (q (q (q (w 0x93c07f403f815a 0x19cc08481c3008e 0x3e2037c0190c76 0x28641488270bc2) (w 0x15f44cd819b00de 0x18c29e82630b4e 0x1f40cf803f00fa 0x1be0cb860e807f)) (q (w 0x55c48189e505e2 0x15cc4b5893d00c6 0x31a07cc29d003e 0x186207fc07d0bc2) (w 0xf5c6c741019a6a 0x237445083c10c2e 0x46469a811c8233 0x1a2435182c501fe))) (q (q (w 0x9942c6856516e6 0x42c04381c30456 0x66c31d86730212 0xa7407c802b0b4e) (w 0x14e449e807d0a7a 0x25ac2be86bd1336 0x46601f85730e02 0x240a08ec32b1259)) (q (w 0xbc2096c01f00de 0x2794096811d823a 0x25ac03181571206 0x7c2b189950ae6) (w 0x41e083887e825b 0x41a05fc1c7017d 0x7d452141078056 0x2fc08380c90086)))))) (q (q (q (q (q (w 0x4240858077010e 0x1bfc2d3819b01fa 0x14f40318119025a 0x15f44cd893d00fa) (w 0x7c01f85730db6 0x186469a88b0817f 0xb1411585e701fe 0x66c31d8673010e)) (q (w 0xa745b981b701f2 0x15cc4b5857d1336 0x2fc5c387e1114a 0x18c00f803f127a) (w 0xa201fc07d033e 0xc3441c407d80c6 0x18c41388290e1a 0x1c01f807d80fa))) (q (q (w 0x2fe0318530807f 0x2262064c27f007d 0x55c0348197091e 0x7c2be899b0466) (w 0xba43044069927a 0x8cc034803b0b4e 0xe540214069927a 0x1a614780688087)) (q (w 0x1a405f828f0c7d 0x1a405f40f980c6 0xb04078819a817f 0x138c2d3899b019a) (w 0x3e405f857d0076 0x32449e80690f9a 0x1a601f806300a2 0x1acc0a6860f09b9)))) (q (q (q (w 0x65c05b85b30daa 0x53c0ab829d0216 0x158c4ca85730e02 0x24f44f282f0817f) (w 0x55c2b9896b017e 0x2fe14e893d0a7a 0xa3c3aa87490201 0x179c1328b73058a)) (q (w 0x8c411586ff0336 0x18ec4cd896b0386 0xa742be85730ce6 0xfc2f0893d018e) (w 0x7c03480c9017e 0x18c05f85a700c6 0x67c00f80c900d2 0x1d4c20e40bf80d2))) (q (q (w 0x1cec03b8447104e 0xac37f819b104a 0x20e44cd86bd0a62 0x2fc49e85e10afa) (w 0x1a4031803f0192 0x1a12056c0ad00d3 0x24f42be899b0dfe 0x1a401f80ad0192)) (q (w 0xed41cd403f800e 0x21243798c4f00d3 0x16e42a440ad9096 0x534176849703a6) (w 0x2b417485930b2e 0x1ac434f8465080a 0x42c08480010b3e 0x207c42487d1108a))))) (q (q (q (q (w 0x12c2b987010db6 0x1192000c84b0b76 0x4a430540ad807e 0x1014420807b017f) (w 0x426a807f015a 0x21243e885bb0096 0x14e4361884b1086 0xfc426801f00c6)) (q (w 0x1c34429400184c6 0xfc056c8411086 0x2102000c001061a 0x132c5e8405b80b6) (w 0xfc00080c7907e 0x3c602186f28193 0xaf437785670c59 0x26d423082290082))) (q (q (w 0x3c40f581f104ee 0x21243e888450192 0x42c07e884d1096 0x1dc40f85a70212) (w 0x15f44cd80010336 0x10600f8063007e 0x42402081750289 0x98c00085a70216)) (q (w 0x210c40f88490fa2 0x213400f80631096 0x3841cd4001807e 0x1572020c10b0212) (w 0xbc4046829f052e 0x5cc2b9896b09aa 0x1cac28f88510c12 0x1b6c4258845045e)))) (q (q (q (w 0x18c40f81f50ae6 0x210a064c01f1092 0x449e80c900b6 0x6003803f109a) (w 0x26541478dd70cdd 0x400f80630ac6 0x60008a8d007e 0x16e040828f0e79)) (q (w 0x46a064c19f0001 0x66c03b8db311ea 0x63c292873d00de 0x266c0008849107a) (w 0x4143b2801f0afa 0x3c601f8063103e 0x1b6c05a80411399 0x55442040f98ae6))) (q (q (w 0x1014244885101f2 0x7c42188490fa2 0x207c0828765109a 0xfc232803f00c6) (w 0x214402189cc81f3 0x1b6c42688490912 0x4143b280fd0ae6 0x3e40cd8077103e)) (q (w 0x18c01f857d1336 0xfc07c80c7003e 0x2142021c0f1127a 0x213442484890ba6) (w 0xb9c0828765003e 0x18c01f881f0086 0x66c02687368087 0x7e405f404d8112)))))))) (q (q (q (q (q (q (q (w 0x207c00f88490fa2 0x1b0c01f884300c6 0x13045e8408984c6 0x1b0c4218a9110a6) (w 0x1ec04482ef0606 0x15f44cd85b71082 0x13542d38045080a 0x15cc4b5884d0a72)) (q (w 0x10c031803f103e 0xc240c08850808b 0xbbc47a80e50eca 0x11449e81f503ce) (w 0x212441e818f0b6e 0x266c0648001103e 0x1dc2b9896b0afa 0x18c01f804309aa))) (q (q (w 0x1c01f8465003e 0x29f2022c27f0087 0x66c3148a49010e 0x1784037884110a6) (w 0x1f442028045127a 0x429e88431092 0x7c2be86bd1336 0xfc40f81090216)) (q (w 0x1bc015400180c6 0x441f8045127a 0xfc40f801f1092 0x16c49e400180c6) (w 0xfc00084d5008a 0xbba000c0070086 0x294448401f8612 0x167c318403f90fe)))) (q (q (q (w 0x183c00c8043812a 0x1ed40ad827d127a 0x68c3d287ad0f7a 0x101400080fd0196) (w 0x472022c13f017a 0x1ef413e893d03ea 0x26540008a2d0f5a 0x16e09f85630cf2)) (q (w 0x43d689fb0349 0x116022805a80f7 0x3f453d84410375 0xb1c061405b853a) (w 0x18cc26e80950b26 0x7cc2b685650daa 0x16c66082f10426 0x5640ad827d127a))) (q (q (w 0x13ec65e829d0f6a 0x19e4031853d008a 0x1ec2b987010ac6 0x28b43d28405017a) (w 0x250a022c001027e 0x16e0008563132a 0x16c02181f304cd 0x56c13e893d0466)) (q (w 0x1143df87b502b2 0x2f403d8563132a 0x4fc51687a5080a 0xab43e340458002) (w 0x15f44b285e100b7 0x1ee00087b50f6e 0x292202dc30d00b5 0x1784429813b168e))))) (q (q (q (q (w 0x15f435e88431082 0x22603d80a3008a 0x11404481e1033d 0x22603d86ad01fa) (w 0x210442984a70245 0x155c02d40959086 0x43d687b70f6a 0x14cc028857d12ca)) (q (w 0xd6c5e480f280b7 0xcf44268bb1158e 0xdac14782890506 0x2a0c5e48622814b) (w 0x212400187d312fe 0x29418182ef03ea 0x158c33c88431082 0x14cc02885390e32))) (q (q (w 0x28b406e80fd0146 0x95432640038d5a 0x15242a384eb09be 0x6c02181ed0092) (w 0xa6c31b89410c12 0x8cc01d81c5052a 0x14cc02d80030aae 0x189c4ca84050002)) (q (w 0x2f42bd8a270ac6 0xe0448051008a 0x24f413f89170b89 0xfc45b0401b8aae) (w 0xee4b080b314ae 0xdaa021c4b11085 0x4fc19e81a309ce 0x11614e85571a8a)))) (q (q (q (w 0x3dc3818373005d 0xd841b5827f186a 0x24f413c81170f6e 0x182202dc0010bd6) (w 0x8cc3de808983ea 0x151c2d4802e8147 0x128424984950b2a 0x8cc274857b144e)) (q (w 0x189c14e8d45067a 0x4c400087ad0ac6 0x1bc400d81fd00b6 0x1ed43db87ad0a72) (w 0x4c200dc0510002 0x1edc03d801b061a 0x292200dc0030002 0x4ec42984230562))) (q (q (w 0x15c41db402f9082 0x210c01785e10076 0x4fc0d380fd03c2 0x15f435e89610166) (w 0x21041568852805f 0x2854145805e80b7 0xc0c07e876b0346 0x2dcc17887910d0e)) (q (w 0x279454284c30b56 0xa7403188a11146 0x252c26088d080bf 0x68a03dc1f50cba) (w 0xc0c07e836b0072 0xe614e8b7305e2 0x1c3c378870d00bd 0xe40fa88d10a72)))))) (q (q (q (q (q (w 0x315a02fc5630cf2 0xa2c3cc82850e2a 0x17c4f2807b0b7a 0x4cc01c81f511a2) (w 0x15f44b286bd00c6 0x1c642b186270cf2 0x1f7a02fc93d0a72 0x15c43b5854f1a2e)) (q (w 0x13a42d58be30d0e 0x14e438788a11146 0x2cd41b7800a814b 0x2f8c2538571074e) (w 0x2272052c0a509d2 0x3141e48745097e 0x15f44b2805f014a 0xc00d85e1005e))) (q (q (w 0x16f4057879280bf 0x17c42188931166 0x189c2be86bd0bc2 0x6c29c87190ac6) (w 0x213403683c280bf 0x1b642488510e56 0xf0403f84a3155d 0x2c5c426826b054a)) (q (w 0x13fc1ca83b500da 0x16ec11788491426 0x259429c840500c6 0x15cc36d89950afa) (w 0x11439e8841108a 0x158c33c8627127a 0x2e341cf8a2e80db 0x1b442185c50846)))) (q (q (q (w 0x144022884305ba 0x19e4313802f127a 0x14402280ad0ac6 0x19e4017893d00be) (w 0x6c00185630c4e 0xc32017c19f0007 0x17401d405f8006 0x226202ec96108da)) (q (w 0x18dc036c8d1055a 0x26542be8965012a 0x17449e80510ac6 0x10c028409580c6) (w 0x120409c4043927a 0x16a052c1a708f6 0x7d405280771402 0x158c4ca857d12ca))) (q (q (w 0x24f4021809500da 0x15f44b2806300ba 0x10e0288563132a 0x15c45418be30c45) (w 0x19a01dc9610076 0x119c565847f023e 0xe9c2fd8b5b004e 0x1172013c03b00c6)) (q (w 0xb408184d915fa 0xcc2ec893d115a 0x9c42188b301de 0xbc028805f0086) (w 0x14e4378801b0006 0x1f1a001c57b144e 0x1ed439987c10982 0xe001807c8037))))) (q (q (q (q (w 0x1a5c3e981f50071 0x1dfc222875a804f 0x1f144fe84c30d0e 0xb63e385390e1e) (w 0x1edc3f885e1024d 0x28240d1402f8002 0x19e425d8027023e 0x25e466040278ac6)) (q (w 0x19e403184650072 0x28fc3ef403b8ac6 0xbdc59a842f12f6 0x2d5a021c2f517c6) (w 0x2fcc02185e504fa 0x9e013893c80b7 0xc2f0802f00b6 0x3f408a803a80b7))) (q (q (w 0x17609e813a8077 0x7d403d8721163d 0xec01c81e113ca 0x158c33c857d12ca) (w 0x2b04031805d01fa 0x178402d80a7127a 0xee001802f00c6 0x18c0538bf312f9)) (q (w 0x16c02a893c80b7 0x16f43c9803d166a 0x1af403185e11166 0x158c31389950afa) (w 0x220444985390e32 0xc017803b1086 0x16f4058877e805f 0x1af431387190e66)))) (q (q (q (w 0x158c29c802d085e 0x1ecc3e381270afa 0xb600087ad0f6a 0x78401b81f5163d) (w 0x2594099865f0072 0x24f42b186790afa 0x9fc0138ac101fa 0x9e2f0802d0bc2)) (q (w 0x2e1c59a805b1279 0x189c2de80390f26 0x158c38c86bd0cf2 0x224c45985390afa) (w 0x18c01387b71086 0xbc013c5e10002 0x2d442f2402d8006 0xf45df402f8fe2))) (q (q (w 0x45432f8065078a 0x10c274403b81fa 0x259401d8ac10087 0xbc25d805d0afa) (w 0xee00080030bc2 0xc0c09f8a511231 0x255407e853503c2 0xe40f580431582)) (q (w 0x1742b1829d0cf2 0xbc25d8001005e 0x178401d85f90002 0x268201dc003005a) (w 0xd1426e86d51a26 0x13ec2d586b90b26 0x10e2b98701053a 0x8e401880e31419))))))) (q (q (q (q (q (q (w 0xa0c49e8b570e8e 0xe467481eb04f2 0x10c45885f90e2a 0x19e431387170f26) (w 0xa742be85630d56 0x224c45688811166 0x1edc45288430fc2 0xc00085e10076)) (q (w 0x197a018c02d0a7a 0x17842be8965051e 0x13ca01dc0030062 0xa2c297828517fa) (w 0x22cc02188b080ab 0x229442187e11126 0xc42f080550076 0x1f02016c02d0a7a))) (q (q (w 0x8a018c7b30c0e 0x146c25284a3016a 0x21fc445888f09b6 0x15cc36d88871106) (w 0x181c086869a8047 0xee000803117e6 0x193c07e813f03c1 0x8c01d80439582)) (q (w 0x1194022893d09d2 0xc42b186270cf2 0xb4001800100a2 0x223c5188b8e8047) (w 0x11449e403b910e 0x10dc02580d280ab 0x171427483e303c2 0x113c5af818101fa)))) (q (q (q (w 0x24f40fc859717e6 0xa74022803909b6 0x221c44187d91116 0x158c3138679107e) (w 0x401885730e02 0x434021869a80b7 0x11449e8bf30c0e 0x189c33c805b08ca)) (q (w 0x14401180310ac6 0x8e0008003005a 0x3bc49e8b870205 0x8c02880631086) (w 0x40184023805a 0x16e269888a8087 0x104403b8b610349 0x14641ca8b5700b6))) (q (q (w 0x7ac288851704fa 0x1440228039127a 0x19e42be86ab05ba 0x14e437885630c4e) (w 0xb400184650086 0x3bc02a40238046 0x189c01187b71086 0x14400085630cf2)) (q (w 0x28c5464023805a 0xe602880010f5a 0x19ba021c5c50065 0x24f450980430812) (w 0x158c4ca806304fe 0x20fc01c85730db6 0x2a32021c5bb1092 0xe40218045808a))))) (q (q (q (q (w 0x158c313867900a2 0xa3c5ca89408073 0x158c4ca827f127a 0x10e02880010f5a) (w 0xe5435a828f01cd 0x18c42084bb041a 0xb74028883f04fe 0x11401c80430066)) (q (w 0x1442b186790c4e 0xb400180398086 0xb60cf80238046 0x2d5a021c0230619) (w 0x21fc01f8a3f006e 0xfe2bd883f1122 0xc401f8607021d 0x10c01680030002))) (q (q (w 0x1d1c03a83fc8063 0x2204459893d0226 0x10c01887b701de 0xc601680030002) (w 0xce00080330f6d 0x197a01fc0010261 0x2f8c2744037806e 0xfc2be8965006e)) (q (w 0xc4019c033061a 0x8e0118003005a 0xb641c8a3f104d 0xc601180630141) (w 0x6ac50383e50f0d 0x207c2be86ab104e 0x14400087ab104a 0x18c4148c3d1066)))) (q (q (q (w 0xa3c3008762806f 0x2bc43c38a911666 0x15f435e8827079e 0x20a440f8037050a) (w 0x8c0188051104a 0xb0a001c0630006 0x20a4001883900c6 0x2d92001c0630046)) (q (w 0xe0c1c08419089a 0x8c30388568047 0x21c400087b110be 0x28fc42d40238006) (w 0x108c42f85e110fa 0x21a2018c0030832 0x144119848f1afa 0x108449e80770062))) (q (q (w 0xddc1ba8063149a 0xc00087b1107a 0x9c13f8d7c8003 0x4011800300c6) (w 0x9e00080230072 0x4013819f0065 0x1cc0af40018046 0x9e120893c8047)) (q (w 0x24f2018c2091279 0x9c449e403384ee 0xe6137893c806f 0x83201fc9711279) (w 0x98c5ad404384c6 0x156140893c808b 0x166202dc2631639 0x48449e405d84c6)))))) (q (q (q (q (q (w 0x19611f893c80bf 0x24f2033c0ab1279 0x3d449e4035806a 0x6003800080db) (w 0x441180170005 0x13ac2c9400180c6 0xbc3db400389e2 0x1d62a588ca80e7)) (q (w 0x10741ca8b2f1611 0x36a03ec3dd026a 0x107204ac181070e 0xc9c00040a19612) (w 0x29641a80008147 0x2392053c5e30001 0x221a055c8cf0616 0x2372056c8d10ef2))) (q (q (w 0x24bc37740ab8156 0x940a040af9152 0x2c639581eb0066 0x14e4378851b05f5) (w 0x50c46f40ad815a 0x2b629c86c3015a 0x2057c0af1155 0xd3400040b38556)) (q (w 0x2f61aa8000816b 0x205fc5e90001 0x5ac0004027804e 0x3160b380008187) (w 0x2063c1630001 0x5a400040c98672 0x3761a8800081b7 0x2071c1650001)))) (q (q (q (w 0xcdc00040e58676 0x3be1a7800081cf 0x25da078c3570001 0x28c5e040f38146) (w 0x3de15b800081eb 0x207cc9870001 0x28c0ae40fd9872 0x40656b800081ff)) (q (w 0x2081c9330001 0x28c150406580ca 0x4362a68000820f 0x2033c0670001) (w 0x10d40004035806a 0x2e605c80008227 0x208ac1e50001 0x28c04f411786da))) (q (q (w 0x60298000813f 0x33406786250b2d 0x191c2c840538212 0x1d5a051c6251072) (w 0x2342066cd650b16 0x504066889907b6 0x3341e4889c819b 0x1bc402880ab0a66)) (q (w 0x8a405785390e32 0x154c0d640cf817e 0x20e208cc89911a2 0x33a08dc82f0616) (w 0x462067c007014e 0xcf407240b18162 0x11c446f89470526 0x3ac058889d0be6))))) (q (q (q (q (w 0x1bc403380bf00a2 0x15fc48d85390e32 0x6c208cc5730e02 0x37407285330526) (w 0x19c05f80ad00c2 0x46405f80eb000e 0x1072033c0a7019e 0x30f401640ad804a)) (q (w 0x8a40138206805b 0x19e03380a4819f 0x1c3446f40c98192 0x29c058810e8233) (w 0x14e4378803500a2 0x32405f857f1236 0x4da01ac007014a 0x1c643788533019a))) (q (q (w 0x95c5d240b18a72 0xbc05888dd111e 0x1b0c09f8051014e 0x19c01a80bf0a72) (w 0x3aa01ac007014a 0xd601a8067817e 0x42c21d864101fd 0x66c26a87450196)) (q (w 0xf2c0368077004a 0xc2c53a8229009e 0x226444d88a309b6 0x158c3228827113a) (w 0x13e05f857f0dd2 0x19142b0870d14dd 0x1254152406d8ac6 0x136c03f85490c16)))) (q (q (q (w 0x14e436187fd11b2 0x29c44de82f08163 0x107404b83cb03f2 0x108c21b87ef1172) (w 0x8a40588a3f0616 0x6841ca83a9007e 0x10140368077032e 0x1b0c2b1867900ca)) (q (w 0x2fc2bf891b0a72 0xfe027815502a2 0xf2c21180ad0e75 0x20e453a8a3f0982) (w 0x5bc01f88310c4a 0x15fc37485390d86 0x14b201fc04f017e 0x1962f380410dbe))) (q (q (w 0xfe027803f0231 0x1c3441c810514dd 0x158c322803f0332 0x943e5403f809e) (w 0x6c4e884230a86 0x1f1c09387bf0d92 0x1ba429c86c30f7a 0xd401f80bf0afe)) (q (w 0x27a00dc0a5014e 0x136c026808f0d32 0x234446c88910406 0x191405f88df1146) (w 0x1ba42be86ab0ac6 0xb436181610afe 0x6c052802f0a72 0x2a340338007014e))))))))) (q (q (q (q (q (q (q (w 0x38c0ed401b80c6 0x23a420f4025818a 0xbe26d802d8142 0x226a00dc1150035) (w 0x227444c88a30616 0x20c408d8832806b 0x20e43e18832807f 0x169a026c8371062)) (q (w 0x15f44cd819b0032 0x13e256871c8033 0x2fc16e80e90035 0x1b615a801080cf) (w 0x2594299865f01d5 0x29c05f80670afa 0x19e0528007151a 0x6c03380370129))) (q (q (w 0x10342998b56806f 0xbec469888b113a 0x14e406786ab0de2 0xe5401b80270afa) (w 0xe428885170a32 0x6c01382dd014e 0x2a42a2812a804f 0xe600d8117006f)) (q (w 0x2fc16e805f00d9 0x392036c0390036 0xe403680b3016a 0x37407b4039804e) (w 0x128427480ea80db 0x604038808f8316 0x39406c80f100ce 0x17c036801101e2)))) (q (q (q (w 0x9c00d80bf05ba 0x1b64eb81108023 0x29c37b8073078a 0x2fc2be89650022) (w 0x1ac04740118072 0x3940e680bf0302 0x39405982d100ce 0x460138011017a)) (q (w 0x1bdc03984e900d9 0xe400880bf014e 0xb742c080368023 0xde008801b017e) (w 0xdc41e78bbb06d1 0x40c0e486950da2 0x6c07180c501e6 0xad40b64039827e))) (q (q (w 0x2fc16e805f0072 0xe600880370036 0x4442f2870d0e25 0x15f435e86f70c86) (w 0xe401280bf027e 0x460538011006e 0xc4019811716fd 0x940038010804b)) (q (w 0x2a34052801b004e 0x10aa008c11500c6 0x1ec5c3401b81ce 0x26e4028402593ca) (w 0x1f0c097889a804f 0x233c29287548063 0x18ac6cb40338f8a 0x40201bc8d111b2))))) (q (q (q (q (w 0xc401b40398512 0x237c027889c8063 0x13403080390062 0x15fc48d833d01ba) (w 0xde01b88388073 0x39414482830175 0xe60538039009f 0x1d42018c0310065)) (q (w 0x242c44e805f95a2 0x13403080310f82 0x15f44cd833d01ba 0x2a12018c57f1236) (w 0x164c00389d50792 0x15cc38085390de2 0x16ac0198646809b 0xa4c2388037009a))) (q (q (w 0x29c01c803101ca 0x1c042bf891b0036 0xc600880bf0ae6 0x1ffc5d9867b07a5) (w 0x37419e8289198e 0x14d2019c6ed01de 0x15cc4b582eb126a 0x29c019804e8073)) (q (w 0xce05f85390e32 0xcf429c8719004d 0x15f44cd80dd15a6 0x227402f879c809b) (w 0x37402687c11216 0x17f2026c57d1336 0x1d5a027c321044a 0x20e43e388d10a4a)))) (q (q (q (w 0x1cec418883307b6 0xe400b88271052 0x5e07e87e70606 0x186c1b583030071) (w 0x5ec2be89650dee 0xa4c0278017164e 0x2fc019804d01ca 0x4400d80a70062)) (q (w 0x1354037819a802f 0xbaa00dc57d1336 0x982018c297060a 0xe3423a8423088e) (w 0x15f44b2807d0886 0x1822019c57f1236 0x136c14f85230aba 0xcc444803b1106))) (q (q (w 0x1dc04680930102 0x15fc48d80310036 0x7d42b9870112d6 0xa3c3aa40338022) (w 0x44019860f0102 0xe617389a08067 0x262426a803b84d6 0x116c20e404d8afe)) (q (w 0x221c3a68443088e 0x13403b80930102 0x4401988cf11a2 0x156c02482508067) (w 0x123c377854900fe 0x157400e860e8093 0x164c018829f0092 0x27440fa85231426)))))) (q (q (q (q (q (w 0x27f43e287bf0f8e 0xcc3d287b90f7a 0x1c044b5857f1236 0x34a00ec0110ae6) (w 0xb0438e845f07d6 0x1742019c0d5020e 0x12c01981f70042 0x15f44cd84d50336)) (q (w 0x15cc38085930e32 0x8629c870f0a16 0x20a416085c10e39 0x23404381070ada) (w 0x164c28580d50042 0x189441b86471062 0x20bc3d580a31072 0x1c0400e87cd1056))) (q (q (w 0x2fc29c85730e1e 0x7605380170022 0x7d450980690a05 0x204146874c8043) (w 0x1f41c681808067 0x7d42bf891b009b 0x12202fc01100ee 0x34415f85690aba)) (q (w 0x1942d382ef05e2 0x136c6cb85d1076a 0x222444888830fb2 0x234049808700be) (w 0x172c2ba81f50036 0x15cc4b5857f1236 0x12243b9401b8022 0x12600d84d5020a)))) (q (q (q (w 0xcc3a6828718ad 0x4400d80490102 0xbc21181268067 0x1ef43df857f1236) (w 0x303c5ca404980ee 0xcc3de860f0092 0x740538011017e 0x124c4134033802e)) (q (w 0x164c2ea82c109a2 0x20ac12681ef0b62 0x15cc38085390e32 0x17c33686e080bf) (w 0x66c029804b04d6 0x15f44cd883909aa 0x15cc380857f1312 0x12e4188625105e))) (q (q (w 0x310452f8447005d 0x20c4025802f80ee 0x1eac2bf891b017e 0x29c00e8033105e) (w 0x5e00380170022 0x24b4114872901c9 0x7605a857f1312 0x154c01a81ad015d)) (q (w 0xce46588d11192 0x18642f384f91131 0xcc116823503aa 0x23444678553129a) (w 0x1fac45a88cb1192 0x15f44cd82bd003a 0x43405385390de2 0xce1da8040803b))))) (q (q (q (q (w 0x7d4395810d0f89 0x743de87c10f7e 0x2fc014857f1236 0x15fa00ec0170022) (w 0x42432b4035854e 0x8d40f680fa8097 0xd413584d5045a 0x1d3202fc57f1312)) (q (w 0x4402f8081051e 0x5c45a87eb057a 0x2fc46487bd003a 0x8426d807880bf) (w 0x24c040856d0d42 0x70c0fa804b011a 0xa3c5ca4021808e 0x183c0108049008f))) (q (q (w 0x25ac2bf891b0112 0x2fc008805f0ae6 0x7ba010c0a7003a 0x135411a822d00a6) (w 0x15fc4c4803504d6 0xba01ac5730e02 0x20c43d5857f1236 0x20bc41582bd006a)) (q (w 0x8405388310f56 0x5c008801d017e 0xa0c6664017800e 0x5c4454401d8512) (w 0x1d5429080408043 0x111c6cb85d10e6a 0x110c0fa847500a2 0x246c03e838d0036)))) (q (q (q (w 0x6e00881f50afe 0x1d450980330a05 0x7d42bf891b0fe6 0x104244875c805f) (w 0x1446cb85d10a3a 0x157201ac1f5020a 0x2ac59f84ed0a3e 0x14426d8d970e56)) (q (w 0x6c0178035006e 0x64015857f1236 0x15cc38080530dfe 0x66c04380770b4e) (w 0x7d409f857d1336 0x4400b80bf0042 0x365c01985d08033 0x7d400c88890fb2))) (q (q (w 0xac2bf891b0042 0x266c0cd80870b4e 0x5c09f80bf0afa 0xfbc62440198022) (w 0xe5430780770842 0x6e0fa87bf0ba2 0x4400c860f0f79 0x2fc00d80168043)) (q (w 0x6e00880190f7a 0x44307828f1725 0x1f0404e8020805f 0x1ba400d87b3005e) (w 0x17443e389d10afe 0x1ef40fa80bf0f7e 0x6605380110032 0x11441e582590a0d))))))) (q (q (q (q (q (q (w 0xfc2a98a7504ca 0x1b6c29c86f11066 0x18942bd8a270ae6 0x20e403b8831105e) (w 0x6c223802c8037 0x1cec4128077014e 0x20bc37f802b0336 0x1b6c00c86250f56)) (q (w 0x4fc2b185730c8a 0x5e0088017017e 0x9a00cc6070ed9 0x6407e8b27067a) (w 0x1dda00cc5390e32 0x66c00c8d6701fa 0x4142be899b14de 0x5f405380bf09aa))) (q (q (w 0x7200cc4d5020a 0x645ca8093021a 0x12ac06040198022 0x224c2c58235081e) (w 0x22c41038cdb114a 0x1c64355860700a2 0x158c4ca80b70a72 0x15f426a810b0212)) (q (w 0xec46e401b8022 0x158c4ca820b0036 0x44a00dc01109aa 0xcf43c7818701da) (w 0x181422f84a102f2 0x3614333888f0ed2 0x41409f801b1122 0x15f44cd84d50336)))) (q (q (q (w 0xb4a00dc5390e32 0x3614302801105ea 0x6c0498891111e 0x4405f80a70032) (w 0xecc070839c8033 0x228c4ba840f063a 0x2dc35584fb0406 0x4242b189950022)) (q (w 0x15f44cd84d50216 0x90c27488b08037 0xb94001855c803b 0xfe41368031060e) (w 0x14400e85ab0072 0x6c145805b0a32 0x1c0429c870f0cf2 0x2654008805d0ae6))) (q (q (w 0x135408581090ac6 0xec447400385ba 0x265426a80031122 0x4416e805d0ac6) (w 0x29c00b8019008e 0x1eda001c0bf0022 0x15f4355896f0e6e 0xc05f87b30f82)) (q (w 0x16c28c83cc8033 0x1744fe87c50516 0x1c3c16e80170032 0x29c05f80110a72) (w 0x29c03940198006 0x645ca828f0006 0x87c18840038022 0x2fc16e8a2f15c6))))) (q (q (q (q (w 0xa400b80030022 0x392001c00700c6 0x110200bc1e3039a 0x2f740054019824a) (w 0x22ca002c005024a 0x1f6a005c8ad1472 0x1bdc04c869b00ae 0x601e8001034a)) (q (w 0x43405c80ef0019 0x197c005400d8346 0x15f429c89650de2 0x144053800116ae) (w 0x104a000c003017e 0x22043a38cdb010a 0x1aac4b2828f0cbe 0x10c05383950afa))) (q (q (w 0x4416e80630002 0x32005c0bf00a2 0x6940868059009e 0x545618b62801b) (w 0x343ed897d06f6 0x15f43558051075e 0x2fc000828f014e 0x3600880030016)) (q (w 0x26c1cc84530ab9 0x1744018841b0a46 0x22a44ea88b11166 0x22044148893170e) (w 0xa3c006865f114a 0x1b6c5138001014e 0x15cc2bd89650cf2 0x18c005857d0ac6)))) (q (q (q (w 0x3e405f80510022 0x1400140018006 0x28ac08840018002 0x2fc05386f70c86) (w 0x31c09f857d0d7a 0x8a000c0030002 0x3da002c57d12ca 0x28d4114810d067a)) (q (w 0x1445980af115a 0x14437b85390e32 0x160c06f400580c6 0xf8401280050046) (w 0x16031857d12ca 0x10142b880dd002d 0x11405380048017 0x256c031801105ba))) (q (q (w 0x17dc0058a2d017e 0x22a2002c0030002 0x13a44c58b87009a 0x1bdc2b986db080a) (w 0xb7402280a70016 0x17dc05f80630022 0x1600280030002 0x22c43b68a11003d)) (q (w 0x13a4414898b170e 0x101400586f7000a 0x11405385630cf2 0x17dc031801105ba) (w 0xc00080bf12b6 0x13a2002c00301f2 0x30c07a800b99ce 0x1400c80db018e)))))) (q (q (q (q (w 0x29400380010006 0x2001c0090003 0xdd4000400586f2 0x3600780008013) (w 0x2007c0130001 0x218c00040118faa 0x217c00386068027 0xc00680010d36)) (q (w 0x560008857001e 0x188200bc0550d25 0x1442b80071622 0x43d880010012) (w 0x1ec458884d48033 0x40048005000e 0x215c0418016800b 0x140018001002a))) (q (q (w 0x1600087b10032 0x1a4c003803d0015 0xf3c2be86ab148e 0x2fc436800510b6) (w 0xc006885f10ae 0x15b2004c001001e 0x1e342d280d70296 0x216c42b8007007a)) (q (w 0x4c008885f000a 0xdec04580910002 0xc00688570012 0x1408a8001001e) (w 0x42e2885e8007 0x142118418800b 0x380010006 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h31 h55 h59 h61 h80 h88 h95 h96 h107 h108 h109 h111 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577453 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4017,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z950,(R u98 Z1950 98),(R u63 Z3235 63)⟩,⟨⟨Z308,(R Z4105 u112 112),Z308,Z308⟩,(R u88 Z1218 88),(R u108 (R u107 Z2252 107) 108),Z3593⟩,⟨Z515,(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨Z707,(R u98 Z1730 98),Z2897,Z3941⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u88 (R u82 Z1007 82) 88),(R (R Z2010 u111 111) u119 119),Z3333⟩,⟨⟨Z334,(R Z4131 u109 109),Z334,Z334⟩,Z1256,Z2329,Z3651⟩,⟨(R u107 Z554 107),(R u96 Z1438 96),Z2655,Z3880⟩,⟨(R (R Z771 u80 80) u95 95),Z1778,(R u125 Z2956 125),Z3959⟩⟩,⟨⟨⟨Z194,(R Z4055 u109 109),Z194,Z194⟩,Z1064,Z2041,Z3464⟩,⟨⟨(R u88 Z385 88),Z4149,(R u88 Z385 88),(R u88 Z385 88)⟩,(R u18 Z1293 18),(R u63 Z2385 63),Z3756⟩,⟨Z619,Z1507,Z2710,Z3905⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),Z3007,Z3977⟩⟩,⟨⟨⟨Z244,Z4088,Z244,Z244⟩,(R u82 Z1121 82),(R u34 Z2122 34),Z3539⟩,⟨⟨(R u65 Z447 65),Z4165,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1337,Z2513,Z3794⟩,⟨Z646,(R u96 Z1542 96),Z2779,Z3922⟩,⟨(R u82 Z909 82),(R Z1903 u109 109),(R u127 (R u125 Z3152 125) 127),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4022,(R u65 Z27 65),(R u65 Z27 65)⟩,Z962,Z1965,(R u63 Z3267 63)⟩,⟨⟨Z315,Z4109,Z315,Z315⟩,(R u96 (R u88 Z1225 88) 96),(R u108 (R u107 Z2259 107) 108),Z3598⟩,⟨Z524,Z1404,Z2624,Z3848⟩,⟨(R Z721 u80 80),(R u98 Z1736 98),Z2912,Z3945⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4041 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1023,Z2016,Z3341⟩,⟨⟨Z341,(R Z4135 u112 112),Z341,Z341⟩,Z1265,Z2333,Z3684⟩,⟨(R u107 Z558 107),Z1455,Z2670,Z3884⟩,⟨(R (R Z776 u95 95) u111 111),(R u107 Z1790 107),Z2965,Z3963⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4059,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1074,(R Z2061 u112 112),Z3489⟩,⟨⟨(R Z401 u80 80),Z4153,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u18 Z1306 18),(R u63 Z2398 63),Z3761⟩,⟨Z624,(R Z1521 u32 32),(R (R Z2726 u55 55) u61 61),Z3910⟩,⟨(R u82 (R u65 Z859 65) 82),(R u108 (R u98 Z1840 98) 108),Z3017,Z3981⟩⟩,⟨⟨⟨Z281,Z4092,Z281,Z281⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),(R u98 Z2148 98),Z3559⟩,⟨Z455,Z1355,Z2539,Z3806⟩,⟨Z656,(R u96 (R u88 Z1643 88) 96),Z2794,Z3928⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),(R u127 (R u125 Z3165 125) 127),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,Z967,(R Z1983 u55 55),Z3317⟩,⟨⟨Z319,Z4113,Z319,Z319⟩,(R u88 Z1231 88),Z2281,Z3620⟩,⟨Z543,Z1424,(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨Z725,(R u98 Z1742 98),(R (R Z2933 u59 59) u61 61),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4045,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1037,Z2021,Z3384⟩,⟨⟨Z345,(R Z4139 u112 112),Z345,Z345⟩,Z1277,Z2343,Z3703⟩,⟨(R Z588 u44 44),(R (R Z1471 u31 31) u61 61),Z2679,Z3896⟩,⟨Z782,Z1799,Z2972,Z3968⟩⟩,⟨⟨⟨Z218,Z4063,Z218,Z218⟩,(R u18 Z1083 18),Z2070,Z3498⟩,⟨⟨(R u1 Z423 1),Z4157,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1322 82),(R Z2458 u44 44),Z3765⟩,⟨Z631,(R u96 Z1529 96),Z2753,Z3914⟩,⟨(R u18 Z891 18),Z1867,(R Z3093 u59 59),Z3985⟩⟩,⟨⟨⟨Z293,Z4096,Z293,Z293⟩,(R u88 Z1158 88),(R u98 Z2160 98),Z3574⟩,⟨Z492,(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨(R Z668 u109 109),(R u34 (R u1 Z1668 1) 34),Z2804,Z3933⟩,⟨Z926,(R u98 Z1936 98),(R Z3198 u61 61),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4031,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u88 (R u82 Z997 82) 88),(R (R Z2005 u111 111) u119 119),Z3323⟩,⟨⟨Z328,(R Z4127 u109 109),Z328,Z328⟩,Z1242,(R Z2297 u61 61),Z3637⟩,⟨(R u107 Z547 107),Z1429,Z2647,Z3873⟩,⟨(R Z747 u31 31),Z1765,(R u125 Z2943 125),Z3955⟩⟩,⟨⟨⟨Z175,Z4049,Z175,Z175⟩,Z1044,Z2029,Z3445⟩,⟨⟨Z350,Z4143,Z350,Z350⟩,Z1286,(R (R Z2376 u109 109) u112 112),Z3737⟩,⟨(R u108 Z601 108),(R u125 Z1493 125),Z2697,Z3900⟩,⟨Z790,(R u34 Z1815 34),Z2991,Z3973⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4083 u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u88 (R u82 Z1103 82) 88),(R u107 Z2093 107),Z3521⟩,⟨⟨(R u65 Z440 65),Z4161,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1329 82),Z2488,Z3786⟩,⟨Z637,(R u96 Z1538 96),Z2761,Z3918⟩,⟨(R u82 Z902 82),Z1877,(R u108 Z3113 108),Z3993⟩⟩,⟨⟨⟨Z302,Z4100,Z302,Z302⟩,(R u96 (R u88 Z1210 88) 96),(R u108 (R u107 Z2200 107) 108),Z3579⟩,⟨(R Z509 u66 66),Z1381,(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨Z681,(R u98 (R u65 Z1694 65) 98),(R Z2880 u55 55),Z3937⟩,⟨Z937,(R u98 Z1943 98),(R u125 Z3210 125),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4018,(R u65 Z24 65),(R u65 Z24 65)⟩,Z952,Z1955,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z309,Z4106,Z309,Z309⟩,(R u96 (R u88 Z1222 88) 96),(R u108 (R u107 Z2253 107) 108),Z3594⟩,⟨Z517,Z1394,(R (R Z2616 u55 55) u59 59),Z3839⟩,⟨(R Z718 u80 80),(R u98 Z1731 98),(R u88 Z2901 88),Z3942⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u88 (R u82 Z1008 82) 88),Z2011,Z3335⟩,⟨⟨Z335,(R Z4132 u109 109),Z335,Z335⟩,Z1259,Z2330,Z3665⟩,⟨Z555,(R u96 Z1439 96),Z2656,Z3881⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u107 Z1780 107),(R u125 Z2957 125),Z3960⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4056 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1065,Z2043,Z3465⟩,⟨⟨(R u88 Z389 88),Z4150,(R u88 Z389 88),(R u88 Z389 88)⟩,(R u18 Z1297 18),(R u63 Z2390 63),Z3758⟩,⟨Z620,Z1508,(R (R Z2721 u55 55) u61 61),Z3906⟩,⟨(R u18 (R u1 Z836 1) 18),(R u108 (R u98 Z1836 98) 108),Z3012,Z3978⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4089,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1129,(R u34 Z2125 34),Z3540⟩,⟨⟨(R u65 Z449 65),Z4166,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,Z2525,Z3800⟩,⟨Z647,Z1545,Z2782,Z3923⟩,⟨(R u82 Z910 82),Z1905,(R u127 (R u125 Z3154 125) 127),(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4024 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,Z1971,(R u63 Z3269 63)⟩,⟨⟨Z316,Z4110,Z316,Z316⟩,(R u96 (R u88 Z1226 88) 96),(R u108 Z2265 108),Z3601⟩,⟨Z529,(R Z1415 u32 32),Z2630,Z3849⟩,⟨Z722,(R u98 Z1737 98),Z2920,Z3947⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4042,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1025,Z2017,Z3368⟩,⟨⟨Z342,(R Z4136 u112 112),Z342,Z342⟩,Z1267,Z2335,Z3686⟩,⟨Z559,Z1464,Z2671,Z3885⟩,⟨Z778,Z1791,Z2966,Z3964⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4060,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1075,(R Z2062 u112 112),Z3491⟩,⟨⟨(R u1 Z417 1),Z4154,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1311,(R u63 Z2402 63),Z3762⟩,⟨Z625,(R Z1526 u32 32),(R u125 Z2743 125),Z3911⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z3071,Z3982⟩⟩,⟨⟨⟨Z282,Z4093,Z282,Z282⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),(R u108 (R u98 Z2154 98) 108),Z3560⟩,⟨Z459,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨Z658,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2799,(R Z3930 u109 109)⟩,⟨Z917,(R u34 Z1922 34),(R u125 (R Z3175 u109 109) 125),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z972 18),(R Z1984 u55 55),Z3318⟩,⟨⟨Z320,(R (R Z4124 u109 109) u112 112),Z320,Z320⟩,Z1235,Z2283,Z3632⟩,⟨Z544,(R u96 Z1425 96),(R Z2644 u123 123),Z3861⟩,⟨Z726,(R u98 (R Z1745 u66 66) 98),(R (R Z2934 u59 59) u61 61),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1038,Z2025,Z3385⟩,⟨⟨Z346,(R Z4140 u112 112),Z346,Z346⟩,Z1282,Z2345,Z3706⟩,⟨(R Z590 u44 44),(R (R Z1473 u31 31) u61 61),Z2682,Z3897⟩,⟨Z784,(R u34 Z1800 34),Z2977,Z3969⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4064,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1093 18),Z2083,Z3500⟩,⟨⟨(R u1 Z424 1),Z4158,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1323 82),Z2459,Z3773⟩,⟨Z632,(R u96 Z1530 96),Z2755,Z3915⟩,⟨(R u18 Z894 18),Z1872,(R (R Z3094 u44 44) u59 59),Z3986⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4097,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u88 Z1161 88),(R u98 Z2161 98),Z3575⟩,⟨Z497,Z1369,(R u98 (R u82 Z2577 82) 98),Z3827⟩,⟨(R Z669 u109 109),(R u34 (R u1 Z1669 1) 34),Z2805,Z3934⟩,⟨Z934,(R u98 Z1937 98),(R Z3199 u61 61),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4032,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z998 82),(R Z2006 u111 111),Z3325⟩,⟨⟨Z330,(R Z4128 u109 109),Z330,Z330⟩,Z1247,(R Z2299 u61 61),Z3639⟩,⟨(R u107 Z548 107),(R u96 Z1432 96),Z2652,Z3874⟩,⟨(R Z748 u31 31),(R Z1768 u43 43),(R u125 Z2945 125),Z3956⟩⟩,⟨⟨⟨Z184,Z4051,Z184,Z184⟩,Z1046,Z2031,Z3458⟩,⟨⟨Z351,Z4144,Z351,Z351⟩,Z1287,(R (R Z2377 u109 109) u112 112),Z3738⟩,⟨(R u108 Z607 108),(R Z1494 u95 95),Z2699,Z3901⟩,⟨Z792,(R u98 Z1826 98),Z2992,Z3974⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4084 u109 109),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u88 (R u82 Z1113 82) 88),(R u107 Z2094 107),Z3524⟩,⟨⟨(R u65 Z441 65),Z4162,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1331 82),Z2499,Z3787⟩,⟨Z638,(R u96 Z1539 96),Z2762,Z3919⟩,⟨(R u82 Z903 82),Z1881,(R u108 Z3117 108),Z3994⟩⟩,⟨⟨⟨Z303,Z4101,Z303,Z303⟩,(R u96 (R u88 Z1213 88) 96),(R u108 (R u107 Z2205 107) 108),Z3582⟩,⟨(R Z510 u66 66),(R (R Z1389 u95 95) u123 123),Z2594,Z3831⟩,⟨Z695,(R u98 (R u65 Z1695 65) 98),(R (R Z2881 u24 24) u55 55),Z3938⟩,⟨Z940,(R u98 Z1944 98),(R u125 Z3211 125),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,Z1958,(R u63 Z3265 63)⟩,⟨⟨Z310,Z4107,Z310,Z310⟩,(R u96 (R u88 Z1223 88) 96),(R u108 (R u107 Z2257 107) 108),Z3595⟩,⟨Z518,Z1398,(R (R Z2619 u55 55) u59 59),Z3841⟩,⟨(R Z719 u80 80),(R u98 Z1732 98),(R u88 Z2904 88),Z3943⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4038,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u88 (R u82 Z1009 82) 88),Z2013,Z3337⟩,⟨⟨Z336,(R Z4133 u112 112),Z336,Z336⟩,Z1262,Z2331,Z3670⟩,⟨(R u107 Z556 107),Z1444,Z2664,Z3882⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u107 Z1781 107),Z2958,Z3961⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4057,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1070,Z2044,Z3467⟩,⟨⟨(R u88 Z391 88),Z4151,(R u88 Z391 88),(R u88 Z391 88)⟩,(R u18 Z1299 18),(R u63 Z2392 63),Z3759⟩,⟨Z621,Z1509,(R (R Z2722 u55 55) u61 61),(R Z3908 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),Z3015,Z3979⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4090,(R Z273 u2 2),(R Z273 u2 2)⟩,Z1141,(R u34 Z2134 34),Z3542⟩,⟨⟨(R u65 Z450 65),Z4167,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1344,Z2537,Z3801⟩,⟨Z650,Z1546,Z2787,Z3924⟩,⟨(R u82 Z912 82),(R u34 Z1906 34),(R u127 (R u125 Z3161 125) 127),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4025 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z964,(R Z1979 u55 55),(R u63 Z3270 63)⟩,⟨⟨Z317,Z4111,Z317,Z317⟩,(R u88 Z1227 88),(R u108 Z2269 108),Z3603⟩,⟨Z539,(R u96 Z1421 96),Z2636,Z3854⟩,⟨(R Z723 u80 80),(R u98 Z1739 98),Z2922,Z3948⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1027,Z2019,Z3375⟩,⟨⟨Z343,(R Z4137 u112 112),Z343,Z343⟩,Z1273,Z2339,Z3690⟩,⟨Z565,(R (R Z1469 u31 31) u61 61),Z2673,Z3886⟩,⟨Z779,(R u107 Z1792 107),Z2968,Z3965⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4061,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1076,(R Z2063 u112 112),Z3495⟩,⟨⟨(R u1 Z420 1),Z4155,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1316 82),Z2450,Z3763⟩,⟨Z628,(R u96 Z1527 96),(R u125 Z2744 125),Z3912⟩,⟨(R u82 (R u65 Z864 65) 82),Z1854,Z3086,Z3983⟩⟩,⟨⟨⟨Z287,Z4094,Z287,Z287⟩,(R (R Z1155 u31 31) u55 55),(R u108 (R u98 Z2157 98) 108),Z3566⟩,⟨Z486,(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3817⟩,⟨(R Z666 u109 109),(R u34 (R u1 Z1663 1) 34),Z2801,(R Z3931 u112 112)⟩,⟨Z922,(R u34 Z1924 34),Z3177,Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4029,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z974 18),Z1991,Z3319⟩,⟨⟨Z322,(R Z4125 u109 109),Z322,Z322⟩,Z1236,Z2285,Z3633⟩,⟨(R u107 Z545 107),(R u96 Z1426 96),(R (R Z2645 u119 119) u123 123),Z3866⟩,⟨Z729,Z1746,(R (R Z2935 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4047,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1039,Z2026,Z3432⟩,⟨⟨Z347,Z4141,Z347,Z347⟩,Z1283,Z2374,Z3733⟩,⟨(R u108 Z595 108),(R u125 Z1480 125),Z2691,Z3898⟩,⟨Z786,(R u34 Z1802 34),Z2978,(R Z3971 u109 109)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4079,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1094 18),(R Z2086 u43 43),Z3506⟩,⟨⟨(R u1 Z426 1),Z4159,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1325 82),(R Z2460 u44 44),Z3774⟩,⟨Z633,Z1532,Z2756,Z3916⟩,⟨(R u18 (R Z900 u2 2) 18),Z1874,(R (R Z3096 u44 44) u59 59),Z3990⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4098,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1167,(R u98 Z2163 98),Z3577⟩,⟨Z498,Z1370,(R u98 (R u82 Z2583 82) 98),Z3828⟩,⟨(R Z670 u109 109),(R u98 (R u65 Z1689 65) 98),Z2859,Z3935⟩,⟨Z935,(R u98 Z1938 98),(R Z3200 u61 61),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4033,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z999 82),(R (R Z2008 u111 111) u119 119),Z3327⟩,⟨⟨Z331,(R Z4129 u109 109),Z331,Z331⟩,Z1248,(R Z2300 u61 61),Z3641⟩,⟨Z550,(R u96 Z1433 96),Z2653,Z3875⟩,⟨(R Z749 u31 31),(R Z1770 u43 43),Z2948,Z3957⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4052,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1053,Z2034,Z3460⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,Z1288,(R (R Z2378 u109 109) u112 112),Z3739⟩,⟨(R Z612 u80 80),Z1500,Z2700,Z3902⟩,⟨Z795,(R u108 (R u98 Z1827 98) 108),Z2995,Z3975⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4085 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u88 (R u82 Z1114 82) 88),(R u107 Z2106 107),Z3536⟩,⟨⟨(R u65 Z443 65),Z4163,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1332 82),Z2511,Z3789⟩,⟨Z643,(R u96 Z1540 96),Z2767,Z3920⟩,⟨(R u82 Z906 82),Z1882,(R (R Z3119 u123 123) u128 128),(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z305,Z4102,Z305,Z305⟩,(R u96 (R u88 Z1216 88) 96),(R u107 Z2211 107),Z3589⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),Z2598,Z3832⟩,⟨Z703,(R u34 Z1723 34),(R (R Z2883 u24 24) u55 55),Z3939⟩,⟨Z941,(R u98 Z1948 98),(R u125 Z3212 125),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4021,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,Z1962,(R u63 Z3266 63)⟩,⟨⟨Z314,Z4108,Z314,Z314⟩,(R u88 Z1224 88),(R u108 (R u107 Z2258 107) 108),Z3596⟩,⟨Z520,Z1403,(R (R Z2620 u55 55) u59 59),Z3842⟩,⟨(R Z720 u80 80),(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),Z3944⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4040 u109 109),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1011 82),Z2014,Z3339⟩,⟨⟨Z340,(R Z4134 u112 112),Z340,Z340⟩,Z1264,Z2332,Z3680⟩,⟨(R u107 Z557 107),Z1447,Z2665,Z3883⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u107 Z1789 107),(R Z2962 u123 123),Z3962⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4058,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1072,Z2047,Z3488⟩,⟨⟨(R u88 Z398 88),Z4152,(R u88 Z398 88),(R u88 Z398 88)⟩,(R u18 Z1303 18),(R u63 Z2396 63),Z3760⟩,⟨Z622,Z1510,(R (R Z2724 u55 55) u61 61),(R Z3909 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u108 (R u98 Z1839 98) 108),Z3016,Z3980⟩⟩,⟨⟨⟨Z275,Z4091,Z275,Z275⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),(R u108 (R u98 Z2145 98) 108),Z3543⟩,⟨(R u65 Z452 65),Z1349,Z2538,Z3803⟩,⟨Z652,Z1551,Z2793,Z3927⟩,⟨(R u82 Z914 82),(R u34 Z1910 34),(R u127 (R u125 Z3163 125) 127),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4026,(R u65 Z30 65),(R u65 Z30 65)⟩,Z966,(R Z1982 u55 55),(R u63 Z3272 63)⟩,⟨⟨Z318,Z4112,Z318,Z318⟩,(R u96 (R u88 Z1228 88) 96),(R (R u108 Z2275 108) u112 112),Z3613⟩,⟨(R u107 Z542 107),Z1423,(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨Z724,(R u98 Z1740 98),Z2932,Z3949⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1032,Z2020,Z3380⟩,⟨⟨Z344,(R Z4138 u112 112),Z344,Z344⟩,Z1274,Z2341,Z3697⟩,⟨Z571,(R (R Z1470 u31 31) u61 61),Z2678,Z3895⟩,⟨Z781,Z1795,Z2969,Z3967⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4062,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1081 18),Z2064,Z3496⟩,⟨⟨(R u1 Z421 1),Z4156,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1319 82),(R Z2456 u44 44),Z3764⟩,⟨Z630,(R u96 Z1528 96),(R Z2749 u119 119),Z3913⟩,⟨(R u82 (R u65 Z866 65) 82),Z1866,(R (R Z3092 u44 44) u59 59),Z3984⟩⟩,⟨⟨⟨Z288,Z4095,Z288,Z288⟩,(R u88 Z1156 88),(R u108 (R u98 Z2158 98) 108),Z3572⟩,⟨Z491,(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨(R Z667 u109 109),(R u34 (R u1 Z1666 1) 34),Z2802,Z3932⟩,⟨Z924,(R u98 Z1932 98),Z3194,Z4007⟩⟩⟩,⟨⟨⟨⟨Z88,Z4030,Z88,Z88⟩,(R u18 Z985 18),Z1997,Z3321⟩,⟨⟨Z323,(R Z4126 u109 109),Z323,Z323⟩,Z1239,Z2294,Z3635⟩,⟨Z546,(R u96 Z1427 96),(R (R Z2646 u119 119) u123 123),Z3868⟩,⟨Z735,Z1752,(R (R Z2938 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨Z172,Z4048,Z172,Z172⟩,Z1043,Z2028,Z3437⟩,⟨⟨Z349,Z4142,Z349,Z349⟩,Z1285,Z2375,Z3735⟩,⟨(R u108 Z600 108),(R u125 Z1482 125),Z2696,Z3899⟩,⟨Z788,(R u34 Z1811 34),Z2990,(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4080,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1095 18),(R Z2088 u43 43),Z3517⟩,⟨⟨(R u65 Z437 65),Z4160,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1328 82),(R Z2461 u44 44),Z3784⟩,⟨Z634,Z1534,Z2757,Z3917⟩,⟨(R u82 Z901 82),Z1875,(R u108 Z3111 108),Z3992⟩⟩,⟨⟨⟨Z300,Z4099,Z300,Z300⟩,(R (R Z1181 u95 95) u119 119),(R u108 (R u107 Z2198 107) 108),Z3578⟩,⟨Z504,Z1375,(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨Z671,(R u98 (R u65 Z1692 65) 98),Z2871,Z3936⟩,⟨Z936,(R u98 Z1942 98),(R Z3201 u61 61),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),Z3328⟩,⟨⟨Z333,(R Z4130 u109 109),Z333,Z333⟩,Z1251,(R Z2302 u61 61),Z3644⟩,⟨(R u107 Z551 107),(R u96 Z1437 96),Z2654,Z3879⟩,⟨(R Z750 u31 31),(R u107 Z1777 107),(R u125 Z2955 125),Z3958⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4053,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1063,Z2040,Z3462⟩,⟨⟨(R u88 Z382 88),Z4148,(R u88 Z382 88),(R u88 Z382 88)⟩,(R u18 Z1290 18),(R (R Z2379 u109 109) u112 112),Z3741⟩,⟨Z618,Z1506,Z2707,Z3904⟩,⟨Z830,(R u98 Z1828 98),Z3004,Z3976⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4086 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u88 (R u82 Z1115 82) 88),(R Z2115 u109 109),Z3538⟩,⟨⟨(R u65 Z446 65),Z4164,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1334 82),Z2512,Z3793⟩,⟨Z645,(R u96 Z1541 96),Z2768,Z3921⟩,⟨(R u82 Z907 82),Z1894,(R u127 (R u125 Z3151 125) 127),(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z306,(R Z4104 u109 109),Z306,Z306⟩,(R u96 (R u88 Z1217 88) 96),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3591⟩,⟨Z513,(R (R Z1392 u95 95) u123 123),Z2604,Z3835⟩,⟨Z704,(R u34 (R Z1729 u2 2) 34),(R (R Z2884 u24 24) u55 55),Z3940⟩,⟨Z948,(R u98 Z1949 98),(R Z3229 u128 128),Z4016⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
