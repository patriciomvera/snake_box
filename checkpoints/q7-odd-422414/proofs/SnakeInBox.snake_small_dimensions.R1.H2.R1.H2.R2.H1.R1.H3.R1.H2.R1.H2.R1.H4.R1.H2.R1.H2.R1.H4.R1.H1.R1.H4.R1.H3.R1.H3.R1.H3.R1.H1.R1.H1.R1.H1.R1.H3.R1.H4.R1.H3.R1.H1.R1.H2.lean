import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s2394391 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131954281152576) (lf 90119) (lf 90119)) (lf 58827026571307) (lf 5436465229) (lf 3211535)) (node (lf 43432789811215) (lf 417811) (lf 8120901719) (lf 3293509)) (node (lf 47832447049751) (lf 9150449853405299277976) (lf 57731273482311) (lf 3506553)) (node (lf 10671562897) (lf 127007486173319) (lf 132506990543024) (lf 136349911810076))) (node (node (node (lf 2617434119) (lf 15369683030) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 1080978823360118984) (lf 3473695)) (node (lf 113810124955783) (lf 1499191) (lf 1117012018962530504) (lf 3424599)) (node (lf 118209782210711) (lf 4094009373) (lf 66527500754985) (lf 3539327)) (node (lf 1400995) (lf 13490512009) (lf 958517) (lf 1335342))) (node (node (node (lf 900812294115631238) (lf 16107044970) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189365777) (lf 7852499029) (lf 3457327)) (node (lf 5570224147) (lf 1515577) (lf 6241755165) (lf 3424615)) (node (lf 1946378259) (lf 12953526449) (lf 59930565173323) (lf 131951059927056)) (node (lf 56628003282983) (lf 5436448843) (lf 136905574121656) (lf 1335402))) (node (node (lf 13624369291) (lf 132504104607917) (lf 103366625961301253300994070) (lf 3440955)) (node (lf 117110136348821) (lf 66524279021593) (lf 193520355442768) (lf 3375473)) (node (lf 10478164998020038606868) (lf 125358554317000) (lf 132507057627309) (lf 131951596797976)) (node (lf 3825541159) (lf 44535523139655) (lf 3195139) (lf 105565330604086)))) (node (node (node (node (lf 1138823) (lf 1876035) (lf 1138823) (lf 1138823)) (lf 58827026554891) (lf 7583965261) (lf 3211543)) (node (lf 43433863536651) (lf 4094074931) (lf 5973385241) (lf 3342663)) (node (lf 100615582834835) (lf 3422904347) (lf 1612345298024710182) (lf 3375485)) (node (lf 12953297049) (lf 1035945575462789254) (lf 7852548147) (lf 100066161770526))) (node (node (node (lf 13355786375) (lf 136353804124246) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 5839167571) (lf 3195173)) (node (lf 1187857) (lf 1396146674501828630) (lf 1117012018828214424) (lf 3318163)) (node (lf 7896026205551422750854) (lf 4362575917) (lf 108807751456828358694338600) (lf 9663963152)) (node (lf 1384611) (lf 15638012041) (lf 134705476960436) (lf 12886237248))) (node (node (lf 1812045835) (lf 62125695688745) (lf 16443416787) (lf 3211569)) (node (lf 10134659219) (lf 35737953558569) (lf 121510263619740) (lf 3178857)) (node (lf 10404098780955983101962) (lf 680003) (lf 1630362445917470762) (lf 10200834072)) (node (lf 56628003266567) (lf 5436448781) (lf 1121530463204868280) (lf 16644333688))) (node (node (lf 86321394720907) (lf 132503030800529) (lf 119311441748167) (lf 3350935)) (node (lf 17044108140563) (lf 106115288719541) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 1302559) (lf 56630687948871) (lf 62129722695761) (lf 10940022812)) (node (lf 7046832169) (lf 12322848423588720623630) (lf 3326211) (lf 12214640694)))) (node (node (node (node (lf 1335435) (lf 117661569302606) (lf 1335435) (lf 1335435)) (lf 11476942986) (lf 7583965201) (lf 3277083)) (node (lf 81605370651179753903570950) (lf 7852236853) (lf 103972048106303450790821912) (lf 3359055)) (node (lf 100615582834823) (lf 172626681348122) (lf 1044962122311188646) (lf 3506557)) (node (lf 105563720712336) (lf 7047028807) (lf 203417436569650) (lf 117658348077086))) (node (node (node (lf 11208417415) (lf 1876074) (lf 11208417415) (lf 11208417415)) (lf 26941189349391) (lf 118211795902611) (lf 3162407)) (node (lf 11879456911) (lf 101717107859607) (lf 14161633435) (lf 3473761)) (node (lf 48932092846089) (lf 103915929829532) (lf 132506789404841) (lf 105562780467216)) (node (lf 1482921) (lf 58829174300683) (lf 66527500640313) (lf 14362001443))) (node (node (lf 2885902347) (lf 35737416605713) (lf 16443482325) (lf 3473719)) (node (lf 14161207443) (lf 66524279136297) (lf 6376054863) (lf 3359083)) (node (lf 10537361555) (lf 630857) (lf 7584194667) (lf 105563317338136)) (node (lf 88859811120682653817520134) (lf 15906480331) (lf 7315628093) (lf 13825065006))) (node (node (lf 112710479126669) (lf 1080961228892078224) (lf 118761685926086) (lf 3473729)) (node (lf 47830836387863) (lf 136902151184567) (lf 860261) (lf 3391859)) (node (lf 1288081172555022350) (lf 98530627489893313900199942) (lf 1657386792527921232) (lf 10469531676)) (node (lf 12416524455) (lf 114912858267791) (lf 3482023) (lf 131953610063926)))) (node (node (node (node (lf 2617319431) (lf 13825294414) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 114912858284177) (lf 3522845)) (node (lf 87420906365063) (lf 16443154611) (lf 119311441666201) (lf 3162451)) (node (lf 118208171532435) (lf 4362575901) (lf 66528037642343) (lf 3408255)) (node (lf 352291) (lf 5973286921) (lf 991349) (lf 10604068894))) (node (node (node (lf 22541666230281) (lf 16644874360) (lf 22541666230281) (lf 22541666230281)) (lf 1360113478899384334) (lf 1744981) (lf 3244331)) (node (lf 7674638247921714299016) (lf 101167352135830) (lf 1810525) (lf 3309923)) (node (lf 14564139161) (lf 175926223011896) (lf 136905372803241) (lf 9664503824)) (node (lf 1876149) (lf 113813212455051) (lf 1693419987324829752) (lf 1876131))) (node (node (lf 13624254603) (lf 62126769446929) (lf 48934106587207) (lf 3211577)) (node (lf 7748434236364146507923) (lf 66524279119897) (lf 6241853521) (lf 3539307)) (node (lf 1286173) (lf 1745097) (lf 7315742765) (lf 10201374744)) (node (lf 819747502366670982) (lf 14027432077) (lf 208914457788476) (lf 15435874350))) (node (node (lf 25839664226315) (lf 434227) (lf 118211594469526) (lf 3178821)) (node (lf 47830836371475) (lf 136902151184565) (lf 1908965) (lf 3375481)) (node (lf 87421510402190) (lf 127007486189767) (lf 132507057856721) (lf 15369207836)) (node (lf 15637881001) (lf 114363102478478) (lf 3211529) (lf 12885729344))))) (node (node (node (node (node (lf 548871) (lf 136352327729216) (lf 548871) (lf 548871)) (lf 7181017131) (lf 5436465225) (lf 3244303)) (node (lf 43433863553039) (lf 100617462112403) (lf 5973401625) (lf 3342661)) (node (lf 47832446984199) (lf 4094058539) (lf 1612345848116297798) (lf 3539321)) (node (lf 12953313433) (lf 127008023044231) (lf 132506722107568) (lf 10603487262))) (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 11879686285) (lf 941365585509941392) (lf 3490079)) (node (lf 711647915559436422) (lf 31339772796951) (lf 977398781112287384) (lf 3490135)) (node (lf 118209782145159) (lf 499757) (lf 66528037642313) (lf 83572547584016)) (node (lf 1466531) (lf 14564335817) (lf 8121131061) (lf 12214255651))) (node (node (node (lf 900812294652502150) (lf 16643981418) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688749) (lf 7852433429) (lf 3506479)) (node (lf 3422773267) (lf 35737953558581) (lf 761885) (lf 3457383)) (node (lf 1946378251) (lf 106115490054320) (lf 59930565173291) (lf 136349106503696)) (node (lf 56628540153895) (lf 6241755211) (lf 136905573990584) (lf 16107044899))) (node (node (lf 7453250302387237781643) (lf 132503030833297) (lf 12617996333166656897046) (lf 3473723)) (node (lf 954862087250813074) (lf 94298575369917379513745432) (lf 193520221225040) (lf 3408241)) (node (lf 10478164998020038606860) (lf 1630279) (lf 131957302001836) (lf 136349643374616)) (node (lf 2751782921) (lf 44535523106831) (lf 3227907) (lf 12214362166)))) (node (node (node (node (lf 1204359) (lf 868419) (lf 1204359) (lf 1204359)) (lf 7181000715) (lf 5436448785) (lf 3293463)) (node (lf 25840603750407) (lf 4094107701) (lf 8120901705) (lf 3162443)) (node (lf 118207768879251) (lf 172627352502314) (lf 128108608413863) (lf 3391869)) (node (lf 12953297041) (lf 1646665) (lf 7852417075) (lf 105563719991326))) (node (node (node (lf 10134610055) (lf 15435874405) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 5839151123) (lf 3227941)) (node (lf 10035389090457605750796) (lf 1396146674501730326) (lf 1810643) (lf 3375457)) (node (lf 1253401) (lf 4362575901) (lf 108807751488355205353373736) (lf 10939924496)) (node (lf 1417379) (lf 8560262142083443769480) (lf 2039929) (lf 1335363))) (node (node (lf 1812062219) (lf 35737416622097) (lf 14295916693) (lf 3359031)) (node (lf 12013707411) (lf 35737953558553) (lf 778327) (lf 3211625)) (node (lf 87421711769747) (lf 811075) (lf 1630362445917274154) (lf 10939990040)) (node (lf 56628540137479) (lf 7315628109) (lf 7852630109) (lf 12214255662))) (node (node (lf 95117487743115) (lf 132504104607889) (lf 119311441748119) (lf 3375425)) (node (lf 30238247673875) (lf 136901614297269) (lf 15302680738) (lf 3506545)) (node (lf 17044242358287) (lf 47834057990151) (lf 62129722695729) (lf 10469359644)) (node (lf 7046897705) (lf 12322848423588720590862) (lf 3350935) (lf 15369420854)))) (node (node (node (node (lf 1335443) (lf 13825253454) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 132505178595533) (lf 3293467)) (node (lf 81605370723237347941498886) (lf 12416622771) (lf 136903762043093) (lf 3457359)) (node (lf 118207768879239) (lf 1548349) (lf 127558852591782) (lf 3539325)) (node (lf 105563586494608) (lf 5973352521) (lf 203417436438578) (lf 10604027934))) (node (node (node (lf 13355901063) (lf 16107044965) (lf 13355901063) (lf 13355901063)) (lf 11142049619144025096206) (lf 14295916691) (lf 3211559)) (node (lf 14026940559) (lf 100617327796375) (lf 1728667) (lf 3490145)) (node (lf 10330573028832560988180) (lf 1581121) (lf 136904835915977) (lf 9664225296)) (node (lf 1876137) (lf 12175202411205714526218) (lf 1693419988130267224) (lf 14362632278))) (node (node (lf 5033385995) (lf 62126769446957) (lf 16443416725) (lf 3506487)) (node (lf 12013756563) (lf 66524279136281) (lf 6376054815) (lf 3391851)) (node (lf 10537361547) (lf 827477) (lf 62129722712141) (lf 10201096216)) (node (lf 100616656707719) (lf 13758980237) (lf 208914994790492) (lf 14362001454))) (node (node (lf 774704907479523466) (lf 1466419) (lf 972895731106496662) (lf 3506497)) (node (lf 30238247673863) (lf 101717107875993) (lf 893029) (lf 3424627)) (node (lf 10671579287) (lf 98531217785703672605851654) (lf 1657386792527921200) (lf 113260167282716)) (node (lf 15637749927) (lf 113813078204559) (lf 3514795) (lf 136351656640566)))) (node (node (node (node (lf 1543626759) (lf 131955220676686) (lf 1543626759) (lf 1543626759)) (lf 3288702989) (lf 132505178595473) (lf 3359007)) (node (lf 113809185431687) (lf 12685090997) (lf 136903762043033) (lf 3277139)) (node (lf 118209782145171) (lf 532541) (lf 62129454243913) (lf 3441023)) (node (lf 417827) (lf 14027399367) (lf 8121131093) (lf 131951999451166))) (node (node (node (lf 9740205152083657170950) (lf 15435907174) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1360112928808026126) (lf 6241820755) (lf 3359023)) (node (lf 1204243) (lf 828762948696850582) (lf 761941) (lf 3342691)) (node (lf 7969822186296669536392) (lf 175926223011888) (lf 8855486620552901755048) (lf 15369109520)) (node (lf 1026919682631073954) (lf 13893197963) (lf 136905641238745) (lf 15435874339))) (node (node (lf 10403045515) (lf 91882494582086001678942224) (lf 48934106587159) (lf 3309881)) (node (lf 1220629) (lf 35737953443865) (lf 1585318752055656528) (lf 3244397)) (node (lf 51129237069837) (lf 1876169) (lf 7584194637) (lf 15369175064)) (node (lf 1035920284480454790) (lf 15906611405) (lf 3129438) (lf 868398))) (node (node (lf 25839664226311) (lf 3691405331) (lf 1777753) (lf 3195205)) (node (lf 47832446984211) (lf 136902151184553) (lf 1941733) (lf 3408249)) (node (lf 10671595673) (lf 127008023060679) (lf 132506789224625) (lf 126454307012636)) (node (lf 15637749897) (lf 114363102445710) (lf 3227913) (lf 15369502784))))) (node (node (node (node (node (lf 155659) (lf 13825065027) (lf 155659) (lf 155659)) (lf 3154468875) (lf 7583965263) (lf 3490065)) (node (lf 25840603750411) (lf 98968060313746) (lf 66526426882073) (lf 3162439)) (node (lf 84022336846697872777953286) (lf 4094058523) (lf 1612345848116297766) (lf 3187075)) (node (lf 12953313425) (lf 963883583378350214) (lf 1085497268139327664) (lf 10940039198))) (node (node (node (lf 4765048839) (lf 14362165334) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 1080978823225868432) (lf 3522847)) (node (lf 927820697673220230) (lf 31339772698647) (lf 1117012018962530456) (lf 3539287)) (node (lf 6715326495144419672198) (lf 499741) (lf 66528037642281) (lf 85771570872336)) (node (lf 1859747) (lf 15638077641) (lf 136905641074869) (lf 12215148598))) (node (node (node (lf 1138699) (lf 136355548954736) (lf 1138699) (lf 1138699)) (lf 35737416622121) (lf 14564368595) (lf 3522863)) (node (lf 5570256915) (lf 31339772813337) (lf 14832803997) (lf 3506535)) (node (lf 2080595987) (lf 581699) (lf 58830516477995) (lf 85772107743256)) (node (lf 30239724199943) (lf 7315497035) (lf 1121530463204868280) (lf 16107462768))) (node (node (lf 1155085) (lf 106114751733905) (lf 12617996333166656798742) (lf 3506491)) (node (lf 954862087519248530) (lf 94300641405253634983526424) (lf 1859683) (lf 3441009)) (node (lf 14832345229) (lf 47834058006599) (lf 130307430383788) (lf 86871887822876)) (node (lf 7046766631) (lf 43435743043599) (lf 3260675) (lf 113261912113206)))) (node (node (node (node (lf 1335431) (lf 16107044931) (lf 1335431) (lf 1335431)) (lf 90068884478223274941366282) (lf 7583965257) (lf 3424537)) (node (lf 43432789794823) (lf 3825639445) (lf 5973286937) (lf 3244363)) (node (lf 100615985504407) (lf 172627352502298) (lf 127558852821190) (lf 3416479)) (node (lf 12953264273) (lf 5436416071) (lf 6644457523) (lf 10603749406))) (node (node (node (lf 11208351879) (lf 15436914790) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488486540) (lf 12470386349580669698066) (lf 3309861)) (node (lf 10035389090457605750792) (lf 1396146124410372118) (lf 1810635) (lf 3408225)) (node (lf 48929945346057) (lf 106115557138589) (lf 136905372803303) (lf 9664053264)) (node (lf 1482915) (lf 1663051) (lf 66528306077785) (lf 13825064995))) (node (node (lf 2885804043) (lf 62126769446959) (lf 14832836821) (lf 3408183)) (node (lf 10403111059) (lf 66524816023607) (lf 778319) (lf 3309929)) (node (lf 87421711769739) (lf 598083) (lf 1630361895557480490) (lf 10200924184)) (node (lf 88858040197222780681601030) (lf 6241755149) (lf 7852630077) (lf 12885426222))) (node (node (lf 112709673787531) (lf 864788446778294416) (lf 119311441649815) (lf 3408193)) (node (lf 17044108140551) (lf 106115288719529) (lf 1876069) (lf 3539313)) (node (lf 1288081172555055126) (lf 56630151012359) (lf 62129722499121) (lf 100066027552796)) (node (lf 7046766601) (lf 12322848423038629232654) (lf 3416479) (lf 126456051843126)))) (node (node (node (node (lf 89070240874630) (lf 15369617486) (lf 89070240874630) (lf 89070240874630)) (lf 3288703019) (lf 114912858316945) (lf 3391773)) (node (lf 87420906365067) (lf 12685058227) (lf 119311441764505) (lf 3490127)) (node (lf 118209782161559) (lf 4362575925) (lf 127008761233574) (lf 3359103)) (node (lf 1335331) (lf 7047094345) (lf 203416228479026) (lf 15369224222))) (node (node (node (lf 13356032135) (lf 16108003440) (lf 13356032135) (lf 13356032135)) (lf 1360113478899417126) (lf 14430134419) (lf 3309863)) (node (lf 14026940557) (lf 828762948696850582) (lf 1663131) (lf 3514795)) (node (lf 10330573028832560988168) (lf 35738222010417) (lf 136904835915945) (lf 113259361976336)) (node (lf 1482925) (lf 12175328511995280900106) (lf 1693419988130267192) (lf 1876003))) (node (node (lf 5033517067) (lf 35737416572945) (lf 9003002018649834406036) (lf 3522871)) (node (lf 14161240211) (lf 35737953542169) (lf 6375989279) (lf 3441003)) (node (lf 10671579283) (lf 11953940565911115726914) (lf 62129722712109) (lf 113259898847256)) (node (lf 127005875314855) (lf 14832771277) (lf 208914994790460) (lf 827438))) (node (node (lf 918828892453707914) (lf 3691421747) (lf 118761685926038) (lf 3522881)) (node (lf 47832447000599) (lf 136901614297257) (lf 958565) (lf 3539315)) (node (lf 10671579279) (lf 98531217821732469624815622) (lf 1657386792527724592) (lf 117658213859356)) (node (lf 12416589993) (lf 114363102478534) (lf 3547567) (lf 113262583201856)))) (node (node (node (node (lf 2617368583) (lf 136353267253326) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 132505178579089) (lf 3408159)) (node (lf 113810124972175) (lf 16443187381) (lf 136903762026649) (lf 3342675)) (node (lf 100615985488007) (lf 4094074909) (lf 62129454243881) (lf 3473791)) (node (lf 811043) (lf 14564270279) (lf 8121131061) (lf 136350046027806))) (node (node (node (lf 84122371432583) (lf 131956831289446) (lf 84122371432583) (lf 84122371432583)) (lf 1450033) (lf 6241853525) (lf 3408175)) (node (lf 1543675923) (lf 101167352037526) (lf 6241820701) (lf 3359079)) (node (lf 1269787) (lf 175926222979120) (lf 9150634525732254580904) (lf 126453501706256)) (node (lf 1368103) (lf 113263389532298) (lf 136904835801273) (lf 15436374118))) (node (node (lf 11476787339) (lf 91882494649641645356941328) (lf 48934106488855) (lf 3359035)) (node (lf 46732801187861) (lf 66524816023593) (lf 193520355475544) (lf 3309933)) (node (lf 51131384569883) (lf 1745101) (lf 7584194605) (lf 126454038577176)) (node (lf 1035927981061849222) (lf 8707854109071898132620) (lf 3162371) (lf 16107044910))) (node (node (lf 43431850270727) (lf 450611) (lf 5973401685) (lf 3227973)) (node (lf 30238650327047) (lf 136902151184537) (lf 2007269) (lf 3424633)) (node (lf 10671595665) (lf 127008023109831) (lf 132506990739664) (lf 10469851164)) (node (lf 1400875) (lf 113813011087502) (lf 3244301) (lf 126456722931776))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362001475) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7181033515) (lf 5436465169) (lf 3522833)) (node (lf 43432789794827) (lf 3825639475) (lf 8120901717) (lf 3211591)) (node (lf 84023517546404981246148614) (lf 4093992987) (lf 1612345848116068390) (lf 3219847)) (node (lf 10537345169) (lf 1035941177416278150) (lf 7852548179) (lf 10603577374))) (node (node (node (lf 11208302727) (lf 131955757547606) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 1728595) (lf 3178789)) (node (lf 927828394254614662) (lf 1396146674501828646) (lf 1117012018962432152) (lf 3211609)) (node (lf 7895918115861830975622) (lf 4362575925) (lf 108807456308923179341512744) (lf 86871082516496)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 136355885383860) (lf 12885426211))) (node (node (lf 1006739467) (lf 26941189333009) (lf 14832804051) (lf 3178801)) (node (lf 5570453523) (lf 66524279136309) (lf 14832738461) (lf 3539303)) (node (lf 2080595979) (lf 614467) (lf 1630362445917470794) (lf 86871619387416)) (node (lf 56628540203047) (lf 6241787981) (lf 136904768684216) (lf 16643981347))) (node (node (lf 9887797121271134789642) (lf 132504104607913) (lf 12617996332616565440534) (lf 3522875)) (node (lf 1237015) (lf 94300641436780481642561560) (lf 7181492323) (lf 3457393)) (node (lf 8117414155484147122316) (lf 56630151028807) (lf 1974385) (lf 10469269532)) (node (lf 3825606697) (lf 12322848423588720623686) (lf 3293443) (lf 117659958689846)))) (node (node (node (node (lf 1204363) (lf 16643981379) (lf 1204363) (lf 1204363)) (lf 11544125602) (lf 5436416017) (lf 3522841)) (node (lf 43433863667727) (lf 7852204085) (lf 8120901657) (lf 3342667)) (node (lf 118208171548823) (lf 172627352436762) (lf 127558852821158) (lf 3441021)) (node (lf 86871888822416) (lf 5973286983) (lf 203417436569682) (lf 113260301500446))) (node (node (node (lf 13355835527) (lf 868453) (lf 13355835527) (lf 13355835527)) (lf 26941189349415) (lf 14430150867) (lf 3326245)) (node (lf 10035389090457605734408) (lf 101717107957911) (lf 1728715) (lf 3440993)) (node (lf 48932092846103) (lf 106115557073053) (lf 132506789404873) (lf 100065222246416)) (node (lf 1417385) (lf 58829174317131) (lf 66528305946681) (lf 13825761358))) (node (node (lf 5033287691) (lf 62125695688721) (lf 16443449557) (lf 3424567)) (node (lf 12013723795) (lf 31339772715033) (lf 778271) (lf 3342697)) (node (lf 10671595675) (lf 630851) (lf 1941613) (lf 100065759117336)) (node (lf 88859811084653856798556166) (lf 14027432139) (lf 7852499005) (lf 548910))) (node (node (lf 95118293049483) (lf 1080969475564863656) (lf 118211661586583) (lf 3440961)) (node (lf 30238650343447) (lf 106115288719513) (lf 827491) (lf 3359091)) (node (lf 1288081172555055118) (lf 56630687883271) (lf 62129454063665) (lf 105563585773596)) (node (lf 11879653543) (lf 114912858300615) (lf 3449251) (lf 12214681654)))) (node (node (node (node (lf 1105927) (lf 126457662455886) (lf 1105927) (lf 1105927)) (lf 4094009387) (lf 132505178595529) (lf 3490077)) (node (lf 113809185431691) (lf 12148170901) (lf 136903762043081) (lf 3539279)) (node (lf 100615985488019) (lf 4362575917) (lf 1908841) (lf 3383707)) (node (lf 319523) (lf 7047159881) (lf 2007157) (lf 126454441230366))) (node (node (node (lf 7305658333200028598407) (lf 16643981413) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360113478899417102) (lf 117661972979858) (lf 3326247)) (node (lf 14027202705) (lf 101167352135846) (lf 120960373571738) (lf 3539297)) (node (lf 14563877015) (lf 1441187618913452080) (lf 136905372803273) (lf 117657408552976)) (node (lf 1876141) (lf 13893214411) (lf 1693419988130136120) (lf 1335397))) (node (node (lf 9597722763) (lf 62126769446953) (lf 1761367) (lf 3178809)) (node (lf 14161436819) (lf 66524816023605) (lf 6376071249) (lf 3457387)) (node (lf 10671579275) (lf 1679561) (lf 7315742797) (lf 117657945423896)) (node (lf 127005875298439) (lf 15906513101) (lf 208914994659388) (lf 1876014))) (node (node (lf 1171471) (lf 3691421747) (lf 118761685827734) (lf 3547567)) (node (lf 30238650327059) (lf 136901614297241) (lf 1876195) (lf 3252619)) (node (lf 10671546511) (lf 118211393167559) (lf 1657386792259289136) (lf 10469810204)) (node (lf 15637815465) (lf 936862535504150670) (lf 3383707) (lf 117660629778496)))) (node (node (node (node (lf 4764852231) (lf 14362124374) (lf 4764852231) (lf 4764852231)) (lf 7315234829) (lf 132505178546321) (lf 3440927)) (node (lf 113810124955787) (lf 16443220149) (lf 136903761928345) (lf 3359063)) (node (lf 118208171532423) (lf 499765) (lf 66527500755017) (lf 3506559)) (node (lf 1368227) (lf 15638012103) (lf 958549) (lf 376867))) (node (node (node (lf 756688309946753158) (lf 136354877866086) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416622125) (lf 5973385237) (lf 3440943)) (node (lf 1812127763) (lf 100617260679318) (lf 761933) (lf 3408231)) (node (lf 2080612379) (lf 12953559225) (lf 9150666052578913616040) (lf 9664544784)) (node (lf 30239724216359) (lf 1679437) (lf 136905574121688) (lf 868387))) (node (node (lf 13624270987) (lf 106114751766673) (lf 12617996333166656897094) (lf 3391803)) (node (lf 117108525670547) (lf 66524816023577) (lf 193520355475536) (lf 3285391)) (node (lf 51131384569877) (lf 1876181) (lf 110016382146554406048989228) (lf 10201415704)) (node (lf 3288670247) (lf 1695823) (lf 3187075) (lf 16643981358))) (node (node (lf 25840603766799) (lf 3691405331) (lf 5973401673) (lf 3260741)) (node (lf 47830836371463) (lf 7084382990303170461848) (lf 1892455) (lf 3449251)) (node (lf 12953313437) (lf 118211393151111) (lf 132506990739632) (lf 131951865233436)) (node (lf 3154485291) (lf 1712209) (lf 3326221) (lf 12885770304))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211e12782590f99 0x211c396824d0e61 0x212e26683e69093 0x21361a2834b0a05) (w 0x213e0cb819d0a09 0xfe2428c3a306c1 0x8da429c3fd0736 0x1c5c35e485580fe)) (q (w 0x186e38b861a90af 0x1bfc31f48598cd6 0x1d7242ec6c110b7 0x1c5c335485f891e) (w 0x218e42c833a90c3 0x2196422848f0ec1 0xcf433ac5f50ce9 0x217e42f883e90cf))) (q (q (w 0x19bc434c6ff0df9 0x1bf437f86e48cdf 0x21ae12c833c8dcb 0x18ea24cc49906c1) (w 0x1bfc357486d8e2e 0x14642d946fd8dfa 0x21c630d86aa90df 0x1c542ed487382e2)) (q (w 0x1c5c37c48758bee 0x21e638b86aa90ef 0x1aac43dc7170e29 0x21fe270887d8bb6) (w 0x21bc28188570df1 0x1c5c32e48818a32 0x20f4208873c8cbb 0x1e6c20887269107)))) (q (q (q (w 0x221e2f886c2910b 0x21ec37c48898a12 0x18ea445c5db10f7 0x21dc325463b90c2) (w 0x223616082b890ef 0xfea447c1f30a7d 0xf3c42848918056 0x1b8244ac3fb1127)) (q (w 0x226638a88978e2e 0xd8244dc5db0aee 0xd8244ec4150832 0x17d4312489f8772) (w 0x181635a86049143 0x71c11a48a38dd6 0x229e43686e0914b 0x1c82454c71f0bb5))) (q (q (w 0x189631285db0bea 0x22ae32086e90c41 0xfea456c3190efd 0x39c15c48af86c6) (w 0x22ce20884e09163 0x8da44ac89507f9 0x22de3c388b5840e 0x138445cc5b10aed)) (q (w 0x19ac35586e1067a 0x1cdc1be873c9177 0x22fe0908178917b 0xee620983b907e9) (w 0x175219bc31b066d 0x15fa2d1c5a3063e 0x11da460c58307ae 0x76a461c39b0746))))) (q (q (q (q (w 0x1af2462c03506f6 0x141c2b886bd912e 0x15ca44bc5510a32 0x154428c85b90dca) (w 0xe1c2098360918f 0x22ac0b748c98736 0x233607781709197 0x15fa467c65d0cd5)) (q (w 0x111444948d18a5a 0x234e24d85c69127 0x235619d885902e1 0x235e385870d0d59) (w 0x1c2246cc7b30029 0x1ad435948db8bee 0x1a4a46fc67311bb 0x1ad434a46938dd2))) (q (q (w 0x23862f7864e8d2b 0x238e385870d0cd9 0x52472c70d0cbd 0x17ac34148e78f52) (w 0xfd2474c62f06aa 0x1c6c2ed48eb86fa 0x23b61dd87f48e37 0x190224ac4950931)) (q (w 0x19c411c84998be2 0x23c616082aa91df 0x1f4a479c4cb0fed 0x1ee400a48f58996) (w 0x5540ab80148f73 0x23e638b864a91ef 0x19aa47dc66f0b6d 0x23fe15588fd91f2)))) (q (q (q (w 0x1a7a350c6ff0d41 0x240637c869f8e2e 0x240e2bb85f50dd9 0x1c723d2c7a50029) (w 0x19062ed86410dd2 0x17d432249058472 0x242613e82ac920f 0x242e3f384810fe5)) (q (w 0x1c2a486c69f0d55 0x17cc311490f8e1a 0x188e24d85c28be7 0x69c32c87070c51) (w 0x20843d981ba9223 0x208633c83548f67 0x17ae0d385eb0c5d 0xa361aa828d0d06))) (q (q (w 0x18be2f686f10b25 0xcea489c46f07f9 0x10d423a491591be 0x246604f88e6922f) (w 0xafa48dc7f5086a 0x1fd248ec19f0346 0x235c27149199232 0x248613e830c923f)) (q (w 0x52477c8ef0675 0x1c5c348492382aa 0x208a492c6ab0d23 0x193a493c8270a5a) (w 0xb042e1485b90b6 0xfd402f80a29253 0x225c3ec492b87f6 0x225e3ef87dd0fb6)))))) (q (q (q (q (q (w 0x176c19d88610e29 0x1daa496c32b10c3 0x1464283492f8656 0xb9648882e49263) (w 0x1e8400a4911906e 0x247648e80148f43 0x1e423d7c7af0029 0x1e5a499c4cb099e)) (q (w 0x139c3cc4935899e 0x39249cc4cf126f 0x133c3ca40e5852e 0x24f626787849277) (w 0x24fe11c88ab02e1 0x11d24a0c8c90b05 0x67c0ed49438862 0x15fc1d2853c83b7))) (q (q (w 0xa6414249458b02 0x1c7e35a871e928f 0x17024a4c62502e1 0x160a4a5c4f909fa) (w 0x1b9a4a6c3a3074e 0x12043ef494f8be2 0x14bc1d549518fa6 0xd7421243ab882e)) (q (w 0x16642db495386b2 0x1b4638b86d092ab 0xe041fd49578df2 0xc94103830e92b3) (w 0x2576125833c92b7 0x1bba379c6ff0de5 0xf5c2b247178e2e 0x6cc0fc85830afe)))) (q (q (q (w 0x25862cc85d692bf 0x1bd24b1c5ed0e16 0x7d413646f58bea 0x175c471833892cb) (w 0x1c224b3c4c30656 0x25ae2a389698da2 0x19324b6c7170dc1 0x1bba4b7c6f10e1a)) (q (w 0xc942c885d711b6 0x1be42dc46ef84fa 0x47c08c801491b7 0x25ce2c0884092e3) (w 0x1bea4bac4fb0ac9 0x216c1534977921e 0x216e13e82070476 0x189c4bcc7050bb9))) (q (q (w 0x16da4bdc1a7000e 0x16643ce497d891e 0x1bc638686f092ff 0x26062c8896f0551) (w 0x8ea4c1c23d0b01 0x6f42844985840e 0x16444b782ac930f 0x1fd40c187549313)) (q (w 0x8dc31d833a9317 0x2636125831b0c77 0x1a15ac2730569 0xe222eec5df0bba) (w 0x123c27145df8736 0x264647286be931f 0xfea4c9c90f0dc5 0x16642c949958066))))) (q (q (q (q (w 0x266613e830a932f 0x17b631e85ed0cbe 0x177e1fe85df07f1 0x197e32f870d0c79) (w 0x192c4cdc27d0551 0xc6c19c866b0bee 0xb2c1668762933b 0x233e467830e933f)) (q (w 0xd0a4d0c31b0672 0x6c413389a38662 0x81c3ef49a5835e 0x26a626687e4934f) (w 0x26024d5c4cd1039 0xedc1fe49ad84fa 0x26c620b8360935f 0x8ea4d9c27d0621))) (q (q (w 0x17d433349b5838e 0x130c19285d68beb 0x23cc16587568ccf 0x25f6169897c936f) (w 0x1c224dcc0e702f1 0x17c432849bb8cba 0x26fe2a785d4937b 0xcf24e0c4cb1021)) (q (w 0x93c2bb49c3859a 0x14642dc49c58822 0x27262f88670938f 0x272e26684cf0f1d) (w 0x1d1a373c9c90dcd 0x133c3c449c9899e 0x273e13e8594939b 0x524e0c4cd1381)))) (q (q (q (w 0x23f4154493d927a 0x42c23949d18672 0x133c3c34473892a 0x2756267879893a7) (w 0x198c36bc6e90dad 0x26f64de86c28dd3 0x81c28489911365 0x1b4a4d9c4e7038e)) (q (w 0x153432686d38e1a 0x13343d749d79212 0x276e273850893b3 0x1ba618786e90a91) (w 0x26624eec449086d 0x17d41854999840e 0x229e453823693bf 0x15f24f0c1c7054d))) (q (q (w 0x133440b49e38a9e 0xb4c266898a93cb 0x1a624c5c9ab059a 0x279e33c86998e0a) (w 0x1a2a4f4c355085a 0xecc33c868b8e0a 0x2843d049eb86aa 0x160c28b85b893db)) (q (w 0x1f74125874093df 0x27c24f9c24d13e3 0x15442ec49f19092 0x27de169880293eb) (w 0x27e6050803102f1 0x27ee08d83bb11cd 0x11e423a839d070d 0x10d41f9847893fb))))))) (q (q (q (q (q (q (w 0x27ec47b801502f2 0x133c3fa878b0776 0x27ee47987a9099a 0x1e2c4ffc4b102f1) (w 0x12c44fc4a0189aa 0x28043fa84cf0f16 0xb4018803508f2 0xb41fe88f313f6)) (q (w 0x12cc0bc49f9806a 0x27e43fa84d50f16 0xb4018803508f2 0x15442ba49f991e6) (w 0x1b0637f86c093f7 0x139c11d885d0a11 0xdf43ff87fd040e 0x246c3e6847906c6))) (q (q (w 0x1ea447b817900ee 0x13343fa89f9037a 0xff242ec8f30242 0x133c3c5491b86fa) (w 0x1dba42ec85d13f3 0xd423c4a01864a 0x11341b04a038062 0xf544618475140b)) (q (w 0x1b0c4ed87fc9187 0xff42f8836306fa 0x46415689190ca2 0x1ffc13e88c301ce) (w 0x1e2c50188f7096e 0x6f43d487fb099e 0xf7c42e87e111e6 0x28261be81dc940f)))) (q (q (q (w 0x23cc3d48a0307ea 0x1fd2503ca0710ba 0x281e5038a0b899a 0x139c32a86f50b29) (w 0xddc1fa46f5855a 0x1fd40508918941b 0x1fd401a83fc9233 0x1e2c26684351232)) (q (w 0x283e4798a07099e 0x23dc1fe846f02f1 0x1e2c21a8919141e 0x281c26684cf0fea) (w 0x5e2503c8f30f52 0x1ea45044a0f82aa 0x217601a885d11e6 0x165c2cc85bf1005))) (q (q (w 0x217642e8a0a9413 0x10d423c811913f1 0x1ea400a885d11e6 0x2846257847093f3) (w 0x27e4476c4cd11d9 0x224c23b49f9940e 0x23cc3fd8a031127 0x27e4018885d140e)) (q (w 0x14142a185729427 0x284c1fd4543846a 0x21764fc802d10ba 0x281c47989ff1405) (w 0x1e2c4fc8031005a 0x217642e87f509aa 0x15f42c081f70a79 0xb4c15e87e093f3))))) (q (q (q (q (w 0xdfc23c49ff8582 0x133c0bc878a940f 0x153c4c14a13896a 0x1e2c21a8918942b) (w 0x23cc23c8a17899e 0x282c50983df07e6 0x1e2c48c83fc9417 0x133426784350fea)) (q (w 0x246650588f308f2 0x16fc2e3829d0b51 0x286627387fe9427 0x1f8450dc5990ddd) (w 0x4e424d82bd1006 0xd84263876f0326 0xddc42e84b9089a 0x1ffc2738475013a))) (q (q (w 0x23dc3fd8179142e 0x1ea4267878b06fe 0x13343fa837d0ffa 0x285c25b88f31232) (w 0x1e2c1bf88f702f2 0x23cc26684cf0fea 0x21763d48a0b1232 0x27c47bc913096d)) (q (w 0x244e3d4897102ae 0x18c29d81af041d 0x1bbc05a841b1412 0x1314273876f0326) (w 0x11b41be83610ffa 0xff43ff839b07aa 0x55c48984b907f2 0x43c3f0809f11da)))) (q (q (q (w 0x1fd43c5812112e2 0x1ea43fd84cd099e 0x28643fe40b590ba 0x21761db83f68f53) (w 0x150a476c3ef08e1 0x17c4370863f0d86 0x193c32885f70bde 0xb4c28c82ab0c96)) (q (w 0x7e429d4543838e 0x141a2f7c5bf0b86 0x150a2f8c5770d7a 0x25ac2ec4543849e) (w 0x2d605a88f28bef 0x76a322c9030c89 0xafc15c864b83e2 0x1b0e3a580148c9f))) (q (q (w 0xd5400389790cf1 0x9d413d897a8cf3 0x6a60d480148e97 0x23ce2df84fd1425) (w 0x1702481c2070dd1 0x69a489c2c10a2e 0xb2c3a648e991d2 0x133440c49198f96)) (q (w 0x25c626687d092d7 0x1baa48ac91509b9 0x7e42e146eb8d6a 0x23f419e49798b7e) (w 0x1fc39748fd8552 0x3c40b64a098f96 0xa0c15c4a0b89a6 0x176c43d85b6942f)))))) (q (q (q (q (q (w 0x137250cc59910f7 0xb8409a4a1d90fa 0xcac19c40398072 0xcae47d8338826b) (w 0x16522b2c3db0ac9 0x115247dc54d0612 0x151a50fc46f08da 0xe840214a218aa2)) (q (w 0x14b42c140298052 0x119448684e08743 0x289628b85829447 0x8942b24a27847a) (w 0xd822b2c5830afa 0x15864a6857f0ac2 0x101c0b7887109c1 0x4fc0b648718102))) (q (q (w 0x28ae1be84789453 0x28b61fd802d1255 0x28be030805b07f1 0x15c2359c6eb0d65) (w 0x15c2375c51b081a 0x100c2704a31880a 0x176c38f86a29467 0x1c642ed471f88ca)) (q (w 0x28de2618a1c946b 0xbce0e982f30579 0x1c2e385870d0e31 0x28e62e987198bb6) (w 0x1752341c68306a9 0x238c2ec4a3b8e12 0x5c2471c31b0672 0xffc26f4a3d80ee)))) (q (q (q (w 0x1c5443c84da947f 0x15c435e85028e2b 0x1a8e35a86a28d7b 0x1c2e2ed870b0bb1) (w 0x1c8238fc1010e3d 0x176c18888798bea 0x21bc37285708623 0x19dc32a46e58a32)) (q (w 0x176c15487210cab 0x11c401984749483 0x291617b85c49487 0x291e1fc802f07e9) (w 0x281c1bf802b07f9 0x292e18d87cc9493 0x2936521838708e1 0x293e1fa8a470711))) (q (q (w 0x21ba528c4050ae9 0xc40ed4a539116 0x5b252ac2b70572 0x22642ed4a578202) (w 0x143c0f885c69133 0x7542874a598a6a 0xd5252ec53514b7 0x264c2e9467d8cfa)) (q (w 0xd41c24a5f8ae2 0x14521c2c50d0a1e 0x223c28a4a618702 0x14b42df488f8a1a) (w 0x299601683fa94c7 0xd52533c1f30a75 0x1bf42d946818d02 0x14240f2852a8dfb))))) (q (q (q (q (w 0x42c3a6452b8a06 0x29a623d848f08ea 0xd5238ac7150bb5 0x21e42ed49e793ce) (w 0x29ae08082a890f3 0x29b63ec8a530fb9 0x16ca537c8790619 0xdf42384a718a2e)) (q (w 0x29d6296857c94e7 0x170a53bc36307d5 0x32c0724a7985e2 0xa160d1828481cb) (w 0x7720ecc19f03b1 0x13f42d441dd833e 0x13ae0d284ea8b53 0x169a107c1a1041d))) (q (q (w 0x68410845a789fa 0x84627c853a8343 0x158a29dc4f90a7d 0x13e429e453f89f6) (w 0x158e0d189468a7b 0x27b24a3c33313e1 0x66410649ed813e 0x23160cf88c4841b)) (q (w 0xdd2293c4f10a4d 0xd1c1da4375868a 0xece1a383b2876b 0x732294c4f10a51) (w 0x13cc2af41cd832e 0x10b61a4842c8abf 0x73a0e8c19703a1 0xd141b941cf832e)))) (q (q (q (w 0xdc61a2837086e7 0x2332274c19d09d1 0xde41d548cd899e 0xbce08882f28757) (w 0x272a491c7c91245 0x1f1c488498b9316 0x27c616f89fe9223 0x21c24ffc4cb1445)) (q (w 0x179c003487189aa 0x17a62f480068bcf 0x1a2f0c5e1000d 0x179400345e38bc6) (w 0x179631381a6800f 0x69a313c629034d 0x18b40d346298c56 0x18ae33d8354834f))) (q (q (w 0x176a1aac67f06a9 0x1c742ed462d8e42 0x185638686148bb7 0x185a306c6ff0c19) (w 0x19dc30346178d6a 0x183e33b860e8c0f 0x1a1230cc6770c31 0x1c1431846778e0a)) (q (w 0x178638385e08c63 0x18aa313c7070c4d 0x1bdc2fd462b8e0e 0x178e37b85e28bf7) (w 0x19f2314c6f70c51 0x1b7c003467b8dee 0xd5636f8354800f 0x184a305c6a90c15)))))))) (q (q (q (q (q (q (q (w 0x1aa42f346138d52 0x19f635486808bcf 0x18da2ffc6690bfd 0x19a42f446378cd2) (w 0x67e0cf80148bd3 0x520d6c1ad0029 0x65400a41a5834a 0x68e0d18014832b)) (q (w 0x520d5c1ab0029 0x1edc00a46698f56 0x1a063c280148cff 0x52342c7bd0029) (w 0x1da400a46a98f8a 0x1b7e3e480148d6b 0x5237bc7c10029 0x340dd40158e56))) (q (q (w 0x4600881ba801b 0x13a2009c0130375 0x13aa0ddc4ef0696 0x134c52b44e989ee) (w 0x1bfe269871e89d7 0x8940d7853d0b05 0xcd42da470592ea 0x243c37c85730baa)) (q (w 0x176c51a8875129e 0x1c361c988e88e0f 0x1c7628f852111d1 0x1c7e00580d10c9d) (w 0x15d2390c8750cd5 0x1b9c2ba472b9132 0x1e161db8a4e8ed3 0x15f42c1822512e9)))) (q (q (q (w 0x288436b85da8f57 0x17a23dbc7db0fba 0x1f0607f87bd81f2 0xca42f547c582e2) (w 0xc6c373833a8f93 0x295e390833c9447 0x17523b4c7690675 0x19bc2dc4a7b9326)) (q (w 0x17a434e4a7d867a 0x4c00687a094ff 0x80c4744a818022 0x1f742a8870a9507) (w 0x14b42b2470b8fb6 0x2236139888c950b 0x1caa543c5510fb9 0x884136472b8aa2))) (q (q (w 0x22a42f9816c9513 0xbe417d8a809517 0x1c8419c42f98fae 0x17642a785808e43) (w 0x28d4496890f047a 0x2a3e0738476951b 0x163a458c2731161 0x19f43664a918b2e)) (q (w 0x157c33e86dc9527 0x189c36585268dbb 0x2a5e02f87a0952b 0x139c43789571441) (w 0x1dc45749578b32 0x7c4bd48af88ca 0x15742ad88e89533 0x2a7600982849537))))) (q (q (q (q (w 0x2a7e0ab81550f41 0x15c244cc8990ae1 0x14b41c24aa18aa2 0xb042cb85c29547) (w 0xac423a4aa58bae 0x2aa618d8860954f 0x1c7a555c2f10b8d 0x145c2be471f81ae)) (q (w 0x222e44585b2955b 0x2a02557c68706e9 0x7c1ba4a818fae 0x2ace04686789563) (w 0x16cc55ac1eb0a4d 0x98c5404ab790f6 0xf9c3438ab084c7 0x122c26c862b07d2))) (q (q (w 0x15dc0f385b49573 0x15442e94abb8a4a 0x157e36d855e957b 0x1b6e1bd852f0a19) (w 0x16cc2e9851713c5 0x2b0608a81d8957f 0x1432561c4e90a19 0x2ac41f34ac586f6)) (q (w 0x9ac2c14ab187d2 0x119400d83ec958f 0xa940e6436b86d6 0x1d3407887869593) (w 0xca43e6818902fe 0x147c145867d034e 0x28642d985d503d6 0x130c25f876b0b32)))) (q (q (q (w 0x1e7c3e787d50a9e 0x10ec51a890f10d2 0x1c6c350845f08ca 0xf0c1f34acb86d2) (w 0x1f42f44acd878e 0xfac1f3872d009e 0x1f3c2be83ff083e 0xffc4fc407d8f3e)) (q (w 0x17a2567c4ff0fae 0xfac1f3804f0036 0x2b4403e8ace95a3 0x2544232845f0182) (w 0x1f3c3cf87d306d2 0x16cc28b851f0d06 0x10ec5658acd0b32 0x1a84434869508be))) (q (q (w 0x1f541b4871b1152 0x25443e987df0f9e 0x1c6c4348ab680fb 0x28cc55bc62b0d96) (w 0x1f3c3ea84bf0b32 0x1f42b389510fbe 0x1f625d88a911ba 0x2ad62d98ab50b6d)) (q (w 0x21fa565c62b0d96 0x1f43ee8acf880a 0xae43e5407d92a2 0x39c2c982730546) (w 0x31c21642a38582 0x1e82569c5910b1e 0xcb40084ad582a6 0x175410e833a95af)))))) (q (q (q (q (q (w 0xca616b81a70652 0x1cb4194818b0f99 0x1dac3cf87d5080e 0x13c1da43298986) (w 0x140427383eb07ce 0x1a3434c832915a6 0x147c33d867d1042 0x28642cc85b30a42)) (q (w 0x18b433a87cf0faa 0x243c38d88690de6 0x12fc4548695146a 0x100c2028ab70976) (w 0x12ec25f87cf0faa 0x115c3ef84e10b32 0xca645488dd00fa 0x1f32280c4350f41))) (q (q (w 0x15042ea831b0312 0x1f543ed84e71572 0x12fc24384570f9e 0x1d34261876b0b32) (w 0x243c34a8ad3091e 0x1c6c51a88a90de6 0x12fc2cc88210d32 0x122c22b87cf0faa)) (q (w 0xd8c23b4521890e 0xf2c1e18546956f 0xca4290807c9573 0xa8c231407d8fbe) (w 0xca62f586ce8547 0x292a290c07d1439 0x101c396858104d6 0x2b4c2a08ab107fe)))) (q (q (q (w 0x18ac41086870d32 0x174c2eb854f0aae 0x22a4379890f0d2a 0x13fc3ed871b146a) (w 0x120424587cf0faa 0x2b4a2a0c599090e 0x1f6c273855713ce 0x28d4379890f0ba6)) (q (w 0x16642a087d90e36 0x120424587cf0faa 0x1f7c290807d090e 0x2b4c0638a7e8a43) (w 0x16b40e5858f0b22 0x1f2c2818509008a 0x290c08a83630f42 0x1f3c534847508e2))) (q (q (w 0x121c240847b0f3e 0x2af2063c48f0e9a 0x1f7c3ed85418b32 0x1f7403e8a35121e) (w 0x39409d407d8a42 0x14541cf850e81cb 0x279e55685028a43 0x11da521c0870cf1)) (q (w 0x42c3d04a4b8706 0x34c15c410b8226 0x29a62a785848227 0x29a253fc5af0bad) (w 0x14bc3d54a698a2e 0x109c2c9452f86ae 0x243c4348abe955b 0x2af61398aac9563))))) (q (q (q (q (w 0x131626384c506c1 0x83631486390419 0x11da31cc11f1495 0x21f426f4abf823e) (w 0x2b6e345882095b3 0x14a256ec2810b25 0xe5c25d84bf1526 0x15d426f84e103d2)) (q (w 0x22a44a788dd0ae2 0xbc41a14a938bb6 0x10142a88a9295bf 0x172c2a34ae18fba) (w 0x1dac4978a8c95c7 0x284c23484b6951b 0x1eac1c2835d07a2 0x14b4286852f0afa))) (q (q (w 0x235c2ec4ae589d2 0x235e261832509be 0x1cb4261817d0ed5 0x2a343e64ae7880e) (w 0xffc573817d030a 0x101c39684050fba 0x94416a85ea951b 0xcec19c868303ce)) (q (w 0x1f343a6831b091a 0x5f40bf817b0e5a 0x130c25d84bf0ed6 0x19d454684df09c2) (w 0x1f54454862d11ba 0x2a363c3879f0f9e 0x143c286803503b1 0xaf4149828495cf)))) (q (q (q (w 0x4740eb8293857e 0x101454287dc95d3 0x11da542c7d707fe 0x170a575c37b092e) (w 0x1dc53b4aed88f6 0x108a53bc17908ee 0x15fc2be81f504c6 0x98e17e87cc83eb)) (q (w 0x2bbe21580f908cd 0x10a420184011485 0x2bbc22f83e707da 0xd821b5c36906d6) (w 0x163a521c4970926 0x14cc2864af188b2 0x2b162998ac495e7 0xe12525c1231495))) (q (q (w 0xd8257ac50d073a 0x16a224fc49f093a 0x170457bc2b90532 0x4043a687cb05ee) (w 0x2aca57cc0e701e2 0xdac1f6847d010e 0x1004201836915de 0x2ace2288a1286d7)) (q (w 0x214257dc52d14c6 0x284a428c44d07aa 0x2a9a57ec3590a6e 0x171c2878ae7085e) (w 0x2bf452c8a13070a 0x1f545494aa78a5a 0x2bfe27f85ab0f9e 0x5c2280c50108e1))))))) (q (q (q (q (q (q (w 0xce2580c0ad025a 0x154457f4b038636 0x2a9c3ee840515ff 0x2c1603e83df0fae) (w 0xffc572815115a9 0x1aac26184e10ed6 0xf7c3eb8875143a 0x13a4296850d0706)) (q (w 0xc6c19d4ad580fa 0x14b456a8af495cb 0x2c1423d807d07be 0x13fc57087db09d2) (w 0x1f42d587cf0faa 0x21c2ee4ad58fb6 0x2b864a48a8b0186 0x153c2a483030ba9))) (q (q (w 0x16942cb81f50b22 0x284c2df85c706ba 0x23ea0fac7d715fa 0x139c4a48a8b07ca) (w 0x28d4369871b0de6 0x11c423b842701ce 0x140c1b183690fa6 0x1f41ef81f50a2e)) (q (w 0x1b0443a870909ce 0x28d4369871b0de6 0x7d63ed8ad50fb2 0x17ac2d082790b21) (w 0x174a1f2c79f0faa 0xf9434184bb0b3e 0x15c42ba82150a3a 0x15441d786eb0a92)))) (q (q (q (w 0x1f543ee87b7080a 0x1c2437084e70f9e 0x1b4c38d86f310ea 0x2b4a1f2c7db146a) (w 0x14ac1b483e115c6 0x2084366869907c3 0x100c20084bb0cfa 0x1aac27384e1143a)) (q (w 0x1c6c37986c110ea 0x7d423d8a350da6 0x2b543ec83e50ace 0x1f42d587cf0faa) (w 0xf9a0fac7db151a 0xda4351869506d6 0x7c415881d886d7 0x144623b85110062))) (q (q (w 0x18d215ac2c10569 0x79401081cd0bce 0x2bbc37f84650762 0xda41b585030a12) (w 0x139c3cf87cf0faa 0x2bfc3ee41cd8d46 0xf7c3eb8a85154e 0x23ee3ed84e900fa)) (q (w 0x11f433e86cd0a55 0xdac0e683af08fe 0x1e7c3e787d506d2 0x39c57041cd89ce) (w 0x20841b1836d08ee 0x145c1df84030a06 0x284c1b084df0b3e 0x109c223858f0b2a))))) (q (q (q (q (w 0x7343e98afd149a 0x159c35586c10de6 0xf9443a88a90e36 0x1f5c47d87d909ce) (w 0xf7c3cf87cf0faa 0x12e43ed807d0b56 0x73623d8a1c80fb 0x171a03ec4b900fa)) (q (w 0x1f40fa436b8a22 0xe94509407d951a 0x1bcc2c741f586b2 0x145c283436d8e36) (w 0xbd617a85c6875f 0x16a21f2ca230aed 0x1c6a223c2110362 0xffc2c045118de6))) (q (q (w 0x288e52c8ae691f7 0x138252cc3a30a5d 0x2a1617b874d0906 0x1c52546c4051541) (w 0xdf4286471587fe 0x15602a89ea95ab 0xd7454f8af90f0d 0x15943d583d1096e)) (q (w 0x293a4f5c7d70afa 0x140a570c3f5073a 0x23ac1b187d909ce 0x16942e14ae387ea) (w 0xbe613082f91502 0x96e12d86270c91 0x19261bf889108ed 0x76a448c44906c1)))) (q (q (q (w 0x1f72540c5390a5a 0x2a8628b852d1542 0x2a842e38a851445 0x145c1b785029543) (w 0x165c06185bf0bba 0x2bfe273858f0b2a 0x2a14582c27d0f95 0x163c2ca85970b86)) (q (w 0xedc51f8ae2960f 0xd8428b86ab0d82 0x2b1456a88750e36 0x29cc21787db09d2) (w 0x1f43e887d70fa6 0x171c17b8a22958b 0x170c12b82629613 0x8642cb85a10bd6))) (q (q (w 0x10242b985d30d06 0x14b43ee870b0aa2 0x120c3a68b090a2e 0x1f3c3ea847f08fa) (w 0x1b8455087090f3e 0x28743ed88750d56 0x98e0e68ac509d2 0xd742e987ab150d)) (q (w 0x1f5c2df8a130b2e 0xd8c280470b8fb6 0x139c57185030776 0x145c38545018c92) (w 0x137c1ff87db0a02 0x1c6c35587090d82 0x1f43e887d310ea 0x28742e68af0950f)))))) (q (q (q (q (q (w 0x8f417c87cd0676 0x14e42a783610b02 0xedc3db854715fa 0x140c1b183f5075a) (w 0x1f443eb870b0a2e 0x1c2433584e700fa 0x1c6c37986c110ea 0x2a1c3ed8a350da6)) (q (w 0x2c142c842f98fb2 0x16fc2e38597150a 0x2c1c22c85030a2e 0x1bcc17c83ff09b6) (w 0x21d438d86ab0d82 0x1f6454387db09ce 0xfea0e6c1cd04c6 0xdf44758649152e))) (q (q (w 0x165c16085c484c7 0x17262cb85c885f3 0xdca324c6b30ae9 0x1c2e231845f0046) (w 0xdf413180d108ed 0x2ac4357426394e6 0x42c3a64a858d5a 0x42e23d848f08ee)) (q (w 0x11dc3a680091581 0x42e23d848f0216 0x764217811b1455 0xeec01683610f42) (w 0x23ac1fd83a7076e 0x7cc1be87d704c6 0x21a42cc85b284c7 0x98c1ff84db0d5e)))) (q (q (q (w 0x145428b81f30216 0x7343ef837d15aa 0x1abe03e87d109d2 0x1f7443a87090a81) (w 0x2a1426e4a878fb6 0x1c545438a858b32 0x7343ef86af12a2 0x163c2d685008d5f)) (q (w 0x287423d80c7084e 0x1b04273807d0fa2 0x1f7c3ec871b0de6 0x31e43a86ab147e) (w 0x15542b982150a91 0x141433e81e1034e 0x10242cd859d0b72 0x1f745368519081a))) (q (q (w 0x139c3cf87cf0faa 0x1b0443a86f90dc2 0x1f6451a86d30e36 0x136c1ff8a848a03) (w 0x31c4a884db0a02 0x1f6c3ef88750d56 0x14063158686818f 0x31e0e686af018d)) (q (w 0x73612982570bd5 0x7622d6c10102e1 0x7c1b946af805a 0x28fe08d84748e2b) (w 0x23ac536c3d10af9 0x26c2542c4130a5a 0x14dc3d549b18826 0x2832543c361082e))))) (q (q (q (q (w 0xd742504a97882e 0xf4438244a186ae 0x1c1653687aa87a3 0x13821e8c3d113f1) (w 0x98c1ff85710d66 0xdf456a85150a2e 0x1524375805484c7 0x176c3db86d3129e)) (q (w 0x1f3c3ea84e7146a 0x1f6c3ee855100fa 0xff44508a3c80ab 0x15c425780e70dda) (w 0x11ec26c847108ee 0xdf456a82630a2e 0x98e03e87d1018e 0x1a8423287151291))) (q (q (w 0x13c0b747158e36 0x13e10581470a96 0x208433b87c10e29 0x12ec26c840d0d06) (w 0x12042704715897e 0x13c38a8a930f6f 0x21d436988a10d56 0x98c3e98a350c5a)) (q (w 0x1f742a880550fb2 0x1f43cf87cf0faa 0x31c3ed84bf0976 0x1c562968ad484c7) (w 0x140c3e0c5170f55 0xfec1fc8363076e 0x11e41f984b693f3 0x172c1848548947b)))) (q (q (q (w 0x28f4213858f0b2a 0x25240b780e7027a 0x1f6427389f900ee 0x1aac27083ff0e2a) (w 0x1b4c37886c11142 0x28d438d862d10ea 0x13a413187db0972 0x172e03e87d1018e)) (q (w 0x139c02783b30a8d 0x2084565854f0d16 0x145c1ca83ff0afa 0x228435585b309c2) (w 0x18b443a86d310d2 0x16642b38a350e36 0x1f542e5804f8fbe 0x1f6c25f84bb0f9e))) (q (q (w 0x1f406384e904c6 0x10bc47684b68b97 0x4f44fc8413150e 0x1b044a48a8b00ee) (w 0x145c57148ed8e36 0x12bc1bf8a131192 0x39c23a8477085e 0x1f6436084e711da)) (q (w 0x1f6c3eb87150e36 0x23b603e87d109d2 0x2b5428a85310215 0x1444569410b86fa) (w 0x1a6408587d909ce 0x1f7c2cc848b1042 0x1f4c2e5847b11da 0x12ec25c87cf0faa))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c03e87d1097e 0x42e06384e904c6 0xd741b18af908c9 0x13a429687ab0a1a) (w 0xe341ca85028a23 0x3e40a385e90d06 0x1dc4a4816f01fe 0x14443ec84e713f2)) (q (w 0x228435584e107fe 0x18b443a86a10d82 0x1e7c3e787d50e36 0x13c3ed807d0fa2) (w 0x12fc25d87cf0faa 0x13a413187db00fa 0x2bfa027c10b018e 0x116422e8a8b028e))) (q (q (w 0x2a843ec84e70a56 0x1bc4360894f0d56 0x28d438d85db10ea 0x11ec3cf87cf0faa) (w 0x11fc22b89510902 0x11fc410867d0d9a 0x159c085804f09b2 0x1f543ed84e904c6)) (q (w 0x31c25f84bb0f9e 0x16cc1ca8aca809f 0x1aac37c84e10217 0x46421a8a3c84c7) (w 0x24644ce445993da 0x39c09087cd0f96 0x11640bc817f02f6 0x12045494459829e)))) (q (q (q (w 0x21d435584111166 0x1f543ee80550aa2 0x27aa02ac7db0f9e 0x119422f83ff084e) (w 0x22a435586a309c2 0xd8c1c0852d10ea 0x154274852d0a1a 0x11643e9817d0e5a)) (q (w 0x130c3b5804f0f0e 0x12fc03e87d10972 0x5e2288c0c70976 0x109c07384b707e6) (w 0xa8c28684650b97 0x2b2c2db85170722 0x13fc3e787d50b66 0x129c2d384548547))) (q (q (w 0x37c06c817b0506 0x27b40ec8361022e 0x14c401684af076e 0x143428a83f507f6) (w 0x14bc274814f0fae 0x11942e5845e81b3 0x13841ff80d906c6 0x1c5c151870111ba)) (q (w 0x1f7c2cc82630d3e 0x1f3c3ea84ff0a22 0x1cb402a856709d2 0x11643e9814f02fa) (w 0x130c3b5804f0f0e 0x12fc03e87d10972 0x153206cc0c70976 0x17a41d682638416))))) (q (q (q (q (w 0xa8e1b1836f07ea 0x840f28ac91431 0x142428184650a56 0x18dc36680bb0546) (w 0x27e4341867d13da 0x1b0427083ff081e 0x1c6c35586a30da6 0x139c43a88a9146a)) (q (w 0x1f3c3ea80d90fb2 0x1542b387db0f3e 0x11643e9817d0e5a 0x130c3b5804f0f0e) (w 0x12fc03e87d10972 0x1d3202ac0c70976 0x1f4c02a848302f6 0x1f43e884b908b2))) (q (q (w 0x130c3b5804f0f0e 0x75c530404f818e 0x75c1c0851280ab 0x11dc0688a7280fb) (w 0x33451540c786fa 0xe9c44740d581aa 0x1be42d940d98a1a 0xdbe37e84e08547)) (q (w 0x21fa22cc37915e5 0x85c2f5451187fe 0x16e42b7833c8a27 0x2374434866b09c2) (w 0x14be454871b10ea 0x104445986b30aed 0xcae2cc832a8b97 0x10dc25b46fd8636)))) (q (q (q (w 0x1eae13982b68f0f 0xaaa3e8c5f5061d 0xf6c2be48ed8caa 0x26f4281491986c2) (w 0x14b428649518552 0xbee17d85c6937b 0xc4c4f5c23d0685 0x258e4b186ac8627)) (q (w 0x29862e0844f0b51 0x192620886491165 0x29b601880d1033d 0xa32549c37f08ed) (w 0x79c10d83c9087e 0x1fca10dc16302c2 0xc942ec428d85be 0x12c625883fc887f))) (q (q (w 0x2252550ca0706fe 0x281c1bf8477088a 0x148c2928a9a9563 0x2b1637389fa9583) (w 0x17a2564c5990fe5 0xce2565c145028e 0x175a578c2d7064e 0x2bce1938339051e)) (q (w 0x2be611f82450bc9 0x233e18d88cf15c9 0x2bfe18a82d50671 0x2c1611f8245034d) (w 0x23ea538c59914e1 0x23742e984e30a9e 0x1bee37d8701121e 0x129a380c92507d1)))))) (q (q (q (q (q (w 0x29f2252c4a506b2 0xd82253c24d0a32 0x13a428a48fb86f2 0x24f42598a4894fb) (w 0x3541be83fd00b6 0x273206ac9cb1266 0x255c49a4b07857e 0x11ec521879d111e)) (q (w 0x272c1d683ef08e2 0x24ec1b0842f0f36 0x223e27489d51266 0x25fc06a86e51269) (w 0x214452184b70f3a 0xffc499893b08f6 0x273417880b48dcb 0x1d9426186ef12ce))) (q (q (w 0x12dc066893d02a6 0x171c2cb84510582 0x145c28c879d0bde 0xd8c49a89390d7a) (w 0x1b94238847514e6 0x27542a8888f1492 0x106c1b0879b085e 0x24ec1ff84150832)) (q (w 0x24f2372c9cb1266 0x1af2447c4b7019a 0x139c4bf888109ae 0x1d9226bc79d0a32) (w 0x24f43748151064a 0x28bc49c8551040e 0x12dc4ea813d148e 0x24cc4e588eb126a)))) (q (q (q (w 0x27d44b485488d7b 0x24e41928551040e 0xc94481488193aa 0x256c4dd89f49207) (w 0x22043b24967864a 0x274c35e84b9098a 0x1e6c47589351276 0x283449989cb0dca)) (q (w 0x1af637289cb1266 0x1b944e5809707f1 0xdfc04d83f692d3 0x8dc50a85489377) (w 0x1b1c35f89070da6 0x24e428b82070a06 0x24d425b856513aa 0xfe403b836311d6))) (q (q (w 0x24ec49989cb07ea 0x153c44389e6941b 0x24e44ad89030cc6 0x4f40a8876513aa) (w 0xfd41b189d3141a 0x23ac49a84350d7a 0x1af649986e51396 0x26ec35e89691279)) (q (w 0x1af637289cb1266 0x240e1bf809b07f5 0x1b4c2a6820713a5 0x24d449c89f90d7e) (w 0x27541d683fb06fa 0x24cc4e586bd0dca 0x216c0de851492d3 0x25f242dc4e907a2))))) (q (q (q (q (w 0xaac47c897f0df2 0xe9c5618935038e 0x274c03b89d510b6 0x290c3ce82d301ce) (w 0xedc23989c908e2 0x11e408d89cd1276 0x24f421a896907e6 0xeec49986e51206)) (q (w 0x24f2239c9cb0d7a 0x216e499811b0246 0x14244e681c713a5 0x1b5423a86c110b6) (w 0x24e426b8a210926 0x24d449e8361086a 0xd8c1be837f06ee 0xedc1d689331276))) (q (q (w 0x1e6c2a889cb0776 0x135e35e89d508e6 0x11ec52189570f39 0x24f24abc43508e2) (w 0x24cc49d89571206 0xeec1db83ad0dca 0x1e6c35e89d51396 0x3624abc4d708e6)) (q (w 0x24f40638a4309d2 0x272c499893b1206 0x240c4ab89349207 0xedc1dd847309ae) (w 0x11ce4e586e50d7a 0x272c4998a49111d 0x24e44bf89ac89af 0x39c42d89cd05a6)))) (q (q (q (w 0x2724521879d08f2 0x24ec4998471092a 0x214402d84b68d7b 0x1b961dd83f507fa) (w 0x11c44e5893b0d7a 0x214426b46bd9266 0x1af41db83f50dca 0x24cc49d847108f2)) (q (w 0x243c4fa46bd9396 0x138c3cd888f8d5a 0x27d2481c3ff0826 0xf7248fc411123e) (w 0x58c2ec80650a9e 0x1adc3568619121e 0xf74111807280cb 0x79431440738b02))) (q (q (w 0x1424281867b01ba 0x186442b868d02c2 0x80c38987090766 0x17dc37485d90416) (w 0x138c20780730a9e 0xf7c1df890300ca 0x1e6c3c9878d0f06 0x1d9419284c3123e)) (q (w 0x215c4c340658e4e 0x199c4e68709057e 0x194521897f0dde 0x54449c87650986) (w 0x24ec25b813d01a6 0x24f41b189d508e6 0x11b423d89cb06fe 0xfe2032c9330d7a))))))) (q (q (q (q (q (q (w 0x11b403288c30146 0x1af41bf84731276 0x2542032c9cb1266 0x16fc2e185170582) (w 0x1bbc2cb897f00e7 0x13143b2893904fa 0x216c26b89cd0972 0x24ec032847501ce)) (q (w 0x272c35e837706c6 0xbf409240659266 0xb0419c80b505e2 0x199c2cb897f0b86) (w 0x1b1c35f8675121e 0x2acc2df40dd864a 0xffc4c789c889af 0x1c442b2811511ba))) (q (q (w 0x1bbc333879b139a 0x135c3ce897f0a32 0x11b406e85030a2e 0x1d9425c837f06c6) (w 0x24cc4e58377098a 0x274a06ec9391276 0x11ec48f879b141a 0xc9406e84751186)) (q (w 0x12e4032800f13aa 0x1af41bb84c50eca 0x1c9c49d89331396 0x374461461988e6) (w 0x1af449d8619145e 0x19400789331396 0x18662cb8a1e81bb 0x1c240b0866701b6)))) (q (q (q (w 0x199432e88c90c2e 0x274c440895b0f36 0x24cc1bf84ff1276 0x19ee26183251396) (w 0x290c487897f0ccd 0x11ec27189030d5a 0xc94261867b08ea 0x54c517876507fe)) (q (w 0x19406e84b7027a 0x27544e589331276 0x186433340658d7a 0x1afc23a890f0192) (w 0x1e6c1e889f91486 0x130c19285f70aa2 0xfcc1f783ad09fe 0x3261bb83b706c2))) (q (q (w 0x165c4e6827d0b21 0x11d422a86f110b6 0xf444fc8a430d7e 0xd841dd84ff1266) (w 0x37649d89cb076e 0x1b844fd824f13a5 0x104451086d10bef 0x1d9406f80dd0f36)) (q (w 0x24f425689390192 0xeec1f783f306c2 0xddc03283ad076e 0x24cc49d86bd06fe) (w 0x275423987271396 0x284c22385ee80cb 0x163c4b685708193 0x3763ce897f0a32))))) (q (q (q (q (w 0x6f4139827d160d 0x215c38b85050b2a 0x23a206fc5710dc2 0x163c10185a10b3e) (w 0x17dc36887170a92 0x11ac06f851d0a36 0x24ec1b083bf0192 0x13fc3c9878d0f06)) (q (w 0x27542a880dd085e 0x1e6c23987270822 0x19421389331272 0x125c0fa83f481bf) (w 0x154406e80df06ee 0x272c49d879b0822 0x109c4ea84730e4e 0x19425789331272))) (q (q (w 0x37e20b83f481bb 0x1b0445b8a270a05 0x7d636c86d5120e 0x81c0fa854f0a91) (w 0x24f402b89d307ba 0xfe4523836300ee 0x2a5c1b0841307ea 0x24ec25584af01ba)) (q (w 0x10bc21a89d51396 0x19649980651272 0xb042c7896f0555 0x3762df85c70b2e) (w 0x3620fac48f094d 0x13a452183610db6 0x1e5c1be893b076e 0x24cc21789cb00ca)))) (q (q (q (w 0x11c4536847687e7 0x1c0c16988ec888f 0x39c42d85b3139a 0x28ac3ce897f1392) (w 0x11ec1f98a43092a 0x145428b81bd088e 0xdf449d84e90a1a 0xedc49980650f2e)) (q (w 0x12da1f9c9cb0776 0xb4428893d086a 0xff4475893b088e 0x3544e5893306fa) (w 0x29f4032879707e6 0x1943cb89cb06fa 0xdf453e40d59266 0x272c03287971266))) (q (q (w 0xee44e2879a894f 0xe9443683610dc2 0x81c286823b0a2e 0x1c9c49d89d509d2) (w 0x274c03b88eb08e6 0xdf41f983fd01aa 0x272c03287971266 0x29ca1f9c4a7037a)) (q (w 0x3541f9842f0dca 0x24ec032879706fa 0x19626789cb1266 0x260206ac41b031d) (w 0x8da1f9c59905a6 0x191411c4473920e 0x27ec10388a6894f 0x17de08c8a0e8a3b)))))) (q (q (q (q (q (w 0x23f230cc2cb13a1 0x23fc19e46458596 0x1af606781a28cf7 0x175236ac89307f5) (w 0x23fc19c46e98ab2 0x27f2381c3190596 0x85c4bd485b886a 0x130c4c989f49103)) (q (w 0x2762449c32513f6 0x229e032815702aa 0x23b612c8ac515c9 0x123c4d5898b12a9) (w 0xef425b48fd9356 0x12a41ae844d077b 0x240e13e864491ff 0x19ea499c27d0c31))) (q (q (w 0x7cc0ec467b8596 0xa9a49ac50d0a2a 0xc6419d493984fa 0x281c22284769277) (w 0x13942a6493d86fe 0x2546050895889cb 0x26a24aac3830a29 0x255e139827d057e)) (q (w 0x197e11b865f0615 0x24d24b4c37d0a29 0x139c37b496d86fa 0xc3433188870a12) (w 0x2644284496f864a 0x71c13e896e92fb 0x12c6258847892df 0xd8c1be896f0d09)))) (q (q (q (w 0x1ad448e87a50962 0x53c0ab8155153e 0xa1415c44b1827a 0xa4c0ed81b103e2) (w 0x26060c280b492df 0x261e0e481c112f5 0x12c603281730961 0x1ace4fd86b309c5)) (q (w 0x12c24c8c4c312cd 0x12c603281731542 0x145c2cb8a7b0ae5 0x20e24c9c5c70b86) (w 0x165c33349ad9296 0x145c23d85bf1393 0x237448789c509c6 0x1944329864d129e))) (q (q (w 0x272e0e384110556 0x1ec1a2850106e1 0x129c2f884f30ab6 0x171c2cb851714be) (w 0x11ec24684890b86 0x27242e043718822 0x253c48789c50a2e 0xdc427186b10d5a)) (q (w 0x10440e389cb0582 0x1b8c487843e8a03 0x1f6c2a889fb0be3 0x10441ef84570a02) (w 0x165c23d85be8a03 0x145c19286ef123e 0x154427385f10ae2 0x39c280824f0fb6))))) (q (q (q (q (w 0x15742ba45018822 0x19c42f3894f034e 0x9dc13f81cb0386 0x1914165867b10d6) (w 0x5fc02280b5108e 0x1f3c3b5879f0f42 0x195447841cb8faa 0x27ec35986ed06e2)) (q (w 0x19ec05a817f0efa 0x14040e581c7049e 0x39c1ef84570822 0x72e032811f0232) (w 0x924143827f1531 0xab415585090486 0x193435f82350476 0x81c2a486d30c7a))) (q (q (w 0x11439f855109ce 0x1ccc39c8729002a 0x19ea121c1c7030a 0x90c05a8249849a) (w 0x24bc4994277838e 0x1cb40c2817d016a 0x46407381cb04ee 0x1d7a0e5c065023e)) (q (w 0xcec336890f13ea 0x141213fc31b049a 0xb0442b85c70a2e 0x272c27386e108f6) (w 0x93c3af89fb0d66 0x5fc12187450822 0x1d340e3827f016a 0x43c08c80e70396)))) (q (q (q (w 0x19ea0e5c065023e 0x1e840e38277049e 0x1b0c35a817f016a 0x12e426188f70776) (w 0x43c08c80e70396 0x1942588179023e 0x90e1ea84248397 0x9de1fe83f906ee)) (q (w 0x23dc12480b5030a 0x1d8c3ef83bb038e 0x46407385670dbe 0x12c40bc811f021e) (w 0x23da1b8c1cb00ca 0x150c00a450184ee 0xeec3d086c30dee 0x39c2b381850a02))) (q (q (w 0x5e408f810f0232 0x150e1b880650962 0x7d63d081f50d85 0x9260e3824904fd) (w 0x123c2a08977138d 0x12e4124874d0fb6 0x267c0fa83bb11ee 0x72c1b88543016a)) (q (w 0x39c08c810f023e 0x72e258806502f2 0x7d624782df118d 0x92625c855111c5) (w 0xc6c1fe846d1325 0x7d43f982490582 0x15441dd88f7049a 0x2d40c2850083eb)))))))) (q (q (q (q (q (q (q (w 0x1d3c1dd87ef03ea 0x464087811f0f4a 0x22fc0e587cb0ace 0x12c40bc80650962) (w 0x241c11a41cb80ca 0x13e456a882c83eb 0xeec0d2424989ee 0x9fe1be891b126a)) (q (w 0x61405a824d1205 0x1fb4073856704ee 0x23dc087875d0fb2 0x22fc13f86850776) (w 0x72c0bc85f7023e 0x28aa0e5c4b100ca 0xdc61be891b0daa 0x140622284691129))) (q (q (w 0x2d22a1c3ff09c5 0x13140c2877f0e06 0x72c41a876104ee 0x23dc032810f01ce) (w 0x9de1fe83770962 0x139c13e897d0615 0x17c642189a7064a 0xaac32988dd131d)) (q (w 0x20fa322c4b905a6 0xc944cc46538be2 0x239428387d91076 0xaac328864d110e) (w 0x170c2df82c10a2e 0x9f403946538ca6 0x1dec3be878109ce 0x131422886450ca6)))) (q (q (q (w 0x19161ff83631192 0x83c264816500c5 0x194a0b2c1b706be 0x1d7c3a284e71436) (w 0x39c13b86450eba 0x46408f827f021e 0xd8c25c8065117e 0xd8422884c508da)) (q (w 0xff41bb83f907aa 0x25ea107c4b111ee 0x91c03d80c304f2 0x8ec4ad830b0482) (w 0x1b1c48385f5046a 0x139c192872f0a12 0x1fbc3b6841b040e 0x1fa43e587f10fda))) (q (q (w 0x9fc10787a30fc6 0xd8c45f8119023e 0xf540b284c5008a 0x23dc03281cb07f2) (w 0x72e1fe83770962 0x30c13c855912f5 0x1b4c4ad830b0a92 0x81c36386bf0bea)) (q (w 0x258c4c74277864a 0x140c28b84d70fe6 0x704273832504ee 0x1d3c3f7876d0392) (w 0x1f8c3f487cb0fda 0x1f7a13bc1970972 0x139c13e83f300e6 0x1ce0e3874d0fb6))))) (q (q (q (q (w 0x263c1548929107d 0x199433088dd11c2 0x81c13e83250616 0x1f643ae883b0ef6) (w 0x11440e5827700e6 0x1140b284c506c2 0x47c13f810f01ce 0x12e403288bf0232)) (q (w 0xff4236837706c6 0x23dc1fc83d507fe 0x71c10740738962 0x1e843d287b90d0a) (w 0x46408f827f00e6 0x1ce03284b1117e 0x81c0e384e713ad 0x1e843d286f70d0a))) (q (q (w 0x9fc03983ad0776 0x22fc0738119023e 0x12c40bc80650962 0x133440a407380ca) (w 0xe9c1cf847682cb 0x12cc50182928397 0x1940398179114e 0xe0c4d989e4841f)) (q (w 0x12cc4b5847906c6 0x26a4453813d12e2 0x1cc0328179041e 0x1d52107c0650bee) (w 0x71c37a4277899a 0xa6c19f82fe84ff 0x186217fc5c312f2 0x13343b943838636)))) (q (q (q (w 0x2792258c32507e7 0x109c237827f126a 0x25ac08f80e712e2 0x4844d4827d09d2) (w 0x9fe0398065041e 0x23843848aa50551 0x12c418586610cba 0x2d40bf84b70972)) (q (w 0x206a258c0650706 0xb0418944c9899a 0x1b84154830b0ae6 0x1b6436886550bea) (w 0xeb426485510a96 0x2a9c51185170962 0x2d44b8820702ca 0xc4e4d4827d0706))) (q (q (w 0xaa447c86f911f9 0xc4a1c1c27d1316 0x5cc08f893508da 0x25ac1c1827f09d2) (w 0x4844d4810f04ee 0x1cc10780e700ca 0x15242e6830a821f 0x194432686d711ca)) (q (w 0x71c27382ad1312 0x9f4103810f13ca 0x39c09089a912d6 0x1940398971041e) (w 0x2d40bf83f280e7 0x43e032831b064a 0x26ac2de88c30b09 0xaf425b84c908ea)))))) (q (q (q (q (q (w 0x153c2a884270b32 0x164411e81bd075a 0x8ec2a685490b2a 0x126436b86f3046e) (w 0x1dc18586630cc2 0x194039817702ea 0x43c4b8820702ca 0x255c016864e82e7)) (q (w 0x1cc0bb817304e6 0x5ce4f284e700ca 0x5cc4d485ed1369 0x1cc03b8207021e) (w 0x5ce4b589e512e2 0x83e4b7802d0525 0x68213fc47b156d 0xbc28a405d80ba))) (q (q (w 0x16642da41a1805a 0x19844d588690627 0xc2c28b852d1316 0xa4c4ab850f1352) (w 0xe0e087806502ee 0x442cc89bf0459 0xd04174833f1356 0x26a40ea82b905e2)) (q (w 0x243c185827304fa 0x6f411d863d11ca 0x29400780570706 0x43c103805d0342) (w 0x1dc0c2896b09d2 0x25c4032807302ee 0x1cd202ec17302ca 0x92c5724165899a)))) (q (q (q (w 0x19404a8165045b 0x21b445a433f92e2 0x594125833f0cd6 0x2d44b88077012a) (w 0x25ac032807300ba 0xe0e27481a0867f 0x43c4d589f10655 0x11ec2c1852d0a16)) (q (w 0x276421a847908ea 0x2cc0c080b104ee 0x5dc19f8383014a 0x1cc0b9805d016a) (w 0x14744b5405d80ca 0x2540b2824f0822 0x25c4039807700ca 0x18ea059c05d0992))) (q (q (w 0x2940c280b5049a 0x25ac1c1810f040e 0x25c4032807300ee 0x2cc02e84c902e6) (w 0x2ce23986c680bb 0xc2a087c2071319 0x5fc47286b5064a 0x26344da80b50c7a)) (q (w 0x1a1437b827d040e 0x247400a89ed0f4a 0x27404f817700ee 0x194039805d0142) (w 0x18fc36089da82cb 0x1cc03b8207136a 0x244c2f84173838e 0x258415385070b2e))))) (q (q (q (q (w 0x243c47086c10cce 0xc9413e863d0c7e 0x8f4127897284ef 0xf6c3be82770472) (w 0x20c439f8361098a 0x17404e807702e6 0x71c25c806500e6 0x165420789e882e7)) (q (w 0x1afc46e86f109c6 0x159428b8ae30d8a 0xc942cf891f0fba 0x9f41df876b0dde) (w 0x1cb41b084c509ce 0x1f543e787d70fb6 0x17404e845702e6 0x12b425c806500e6))) (q (q (w 0x197c4c1883c82e7 0xf6c3bd8325123e 0xd84262820704fa 0x9243ec873d1076) (w 0x2ec04e807702e6 0x5d451e844d0972 0x11e41f8837706c6 0x10d423a847b00ba)) (q (w 0x194039817702ca 0x8f4059850282e7 0x1fc42b285810a2e 0xf6c3b68325123e) (w 0xd84262820709ce 0x1f2c39787ed0fde 0x12e404e80770fd6 0xd8c0ba8a3d089a)))) (q (q (q (w 0x17423c83f106ee 0x59421a847508f6 0x5cc032807302ee 0x1cec08788308167) (w 0x2d40c984c50fae 0xaf409c84a905e2 0x11d422683770166 0x1dc21a8a3d08f2)) (q (w 0x17404e817702ea 0x2ce0b2806500e6 0x4e6218844d08e9 0x28ac28a84350349) (w 0x27c0bb80b306fa 0x194039805d0142 0x1f7408788408167 0x19ac572410f8e82))) (q (q (w 0xd0c05a894710da 0x6bc1bb84c50662 0x7c40ee864f0506 0x7bc51e81391282) (w 0x76c0d981f308f2 0x2cc0cf84351456 0x5dc0ba80a1013e 0x1cc032805d013a)) (q (w 0x1cb4208889682cb 0x251c08781650472 0x17041988343016a 0x7bc4a085a9098a) (w 0x6bc0d981f103e6 0xd8c1bb864f0506 0x11e40ee81db0272 0x67c21a8a2b147a))))))) (q (q (q (q (w 0x27405080b3037a 0x5d40bb805d013e 0x176032807300ee 0x45c46c407391ea) (w 0x81c41240b3823a 0x9344c08736821f 0x224c4124139849e 0x6143ba87370822)) (q (w 0x1cc265813902fe 0x5e20b2c05d00ca 0x16242ea41738166 0x1b44487830b0a92) (w 0xc6c335866d0cba 0x64a0bac55115ca 0x524054815982b2 0x43430086110122))) (q (q (w 0x30c3f385e1000e 0xc2c00e81c70096 0x21b432e8235061e 0x1940b4833b0cd6) (w 0x201c3d88073099a 0x5d2048c0b500ba 0x59405a8825040e 0x17403284cb0272)) (q (w 0x6f43d5413980e6 0x241c2fa82350616 0xadc08e86bc82cb 0x132c4134175857a) (w 0x143a0bbc13900ba 0x113c25141f18a5a 0x14b422c85c10b8e 0x9de0bb805d1382)))) (q (q (w 0x143c11e81bd0469 0x6bc0f789a28657 0xadc08e81db0362 0x127457b433f8572) (w 0x9dc2e085c7021a 0x9de0bb80650a5a 0xfe425a83bb02e5 0x5e20b9c09d0836)) (q (w 0x208c0c9814f0122 0x1d5c16f882904ee 0x92c18d833309d2 0x5cc39b898d00ee) (w 0x81c03289c102ee 0x1cc02e84cb104a 0x123 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(20,109412682498185),(28,84629271881429188815798289),(39,770094),(42,1040455772629557383),(46,1761375),(50,1294431),(57,778286),(62,1044962121035997319),(72,6789226061426183381049),(89,7896030709700805869654),(90,12885680192),(99,1040450275608486035),(100,75264487744119319828267208),(106,8892272009660182266008),(108,74962256293719262833090758),(110,616564265231091863081573466134),(111,1085481323207401670),(114,534854176828931903333271257224),(133,511804786775564539325184919369362681987138),(135,117653515919403),(137,828762947153215635),(154,175926222979101),(156,925791),(172,105563317993501),(178,130873009199294453656182826),(185,72845676770590694315270230),(186,828762947891486858),(187,1966175),(202,80273610948643),(207,91819019944070),(208,127008760782983),(209,98416089710726),(210,124804368777350),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(221,194620672491619),(229,128107534688406),(230,123616834470152191827386402),(231,10847144907794660253702),(232,10847144912192706764806),(236,100066833784966),(237,126455112851590),(238,126456052375686),(248,1121528813870399654),(250,1950085030084952102),(262,2150183021712667094620374800023562),(263,1035928529676681359),(264,1080992019110232232),(269,25942769225122153660684405521167855167062856146970),(278,175926222905361),(289,1080985420631179408),(292,125908511481958),(301,2271877479334687806636249575604240),(305,1630361895557480459),(315,9187519004478442758239),(319,118207567044679),(322,12081062034),(326,9150404751430072582169),(329,100616455241874),(337,1855549574715605080),(346,824250001340702771),(370,2434136757675242939008448914014232),(377,100616656593031),(378,1121523865061089449),(380,1121523865060548665),(381,1121523865061171369),(383,9187577545776375971992),(392,51680402292762),(393,206716307046456),(404,13318999609771288756258),(405,91282459710610474537443370),(411,175926222979120),(415,69520355899816578129322140),(426,14794739153262386675778),(437,75264192600716640591208646),(438,63778251849810),(439,4464634540575400067152),(440,8523422700980246069390),(441,12027736546106405347334),(442,12027736550504451858438),(449,15503319175),(450,8560329705974331457736),(464,1121528813870252208),(469,8892371093803075444872),(471,1612416766616059942),(473,1486230763086635018),(474,1486246156249423882),(476,1085481323408703627),(478,8117513261617339646090),(488,74962293182703809416749256),(496,18582440459704435528977437114447777298044776602632050820374600),(498,508963937866752048),(534,1522263958689046546),(543,208914457788445),(547,972895730300936330),(556,1121523315976560841),(586,1026940026482163865),(588,3481903),(591,1121521666105114777),(592,136354006221005),(594,136354006220952),(595,34155991687194967395319822),(610,125359158263965),(619,1121523865866707160),(626,1630427866859126826),(628,227),(629,1288077325875011610),(640,8412692696942356586638),(648,14026522712),(649,123616354679158742481960994),(654,4169446089802174029838),(656,127008761258150),(659,13282160193960348811304),(660,13282196222757367775272),(661,7302553858654636807934968194465862),(663,4464621024278556975160),(669,1117024664621220008),(670,1117020816129196200),(671,16108069036),(672,1711434386438447196),(673,193528072994904),(687,14610325769466728251436),(688,72846340947971635288604845),(689,16443138194),(690,1085495068847743184),(721,208915330334773),(723,16645005492),(724,16443408564),(726,10551960996359283400718),(740,1121523865061097589),(741,4169432586702557675537),(749,3473502),(750,14351864145614343323654),(751,8486466158039661658246),(752,14499438098204019736582),(753,14647012050793696149510),(754,14315123789751604543522),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(759,75264635363109006095352008),(761,3514655),(762,3547451),(765,3252489),(767,3350797),(770,3514641),(771,3547409),(773,3318039),(774,3449113),(775,3547417),(777,3318043),(778,3416349),(779,3514653),(781,3383583),(785,1121530462063755417),(786,2351198),(787,14499591230488700059682),(788,14647165183078376472610),(789,14499591248083033849922),(790,3539038),(791,229255959691314),(792,3186983),(795,3350823),(796,1040450275608092807),(797,2398346971951317467150),(800,2482270),(804,4169450601101067157521),(805,126456253702278),(807,1035928531555762310),(810,3547447),(814,3383611),(819,25502318621),(820,80273610948675),(823,3088705),(826,3547457),(827,3187015),(828,2028448957264014187361744988487686),(830,14942313105852063088706),(831,80273610948709),(832,711649014735487006),(833,15052993570294320398402),(834,1035908187906162790),(837,3187019),(840,3383631),(841,3481935),(842,3514703),(844,3187027),(847,3383639),(848,3449175),(849,3514711),(852,1080944184179867760),(855,100066833784975),(858,702641815480746012),(862,98416425255046),(864,3449191),(865,684627416971264024),(873,3416427),(875,3481963),(877,1085494518957662409),(878,2271899778577775247328590166507564),(879,1116972981198831736),(882,8412692694193309008011),(883,3023169),(884,1711431637256339501),(885,1657386792527913033),(888,3416435),(889,3449203),(891,80273610948714),(893,13909930495852006834264),(894,66526359593016),(895,396364600662482975),(896,13023824698389683585038),(898,132506722107595),(899,36574286196933771651694657),(901,6937391252185562137352696987500616),(902,16617155289764583561958767352223170594),(906,9187564043226314367183),(907,3383667),(908,3121246),(909,3440734),(910,20106703344301110340738612848971055138),(911,126457998663827),(912,51681409073208),(917,508965588073840688),(933,2028404385074964498368057458114566),(948,4169450593402942357552),(962,8486466158589753532616),(963,8117531279314249793682),(978,819735405792378934),(980,126456722907200),(983,927821796849270862),(985,963869287847886934),(987,1585333595596841040),(990,1012661248707141040212998701062),(992,132505111461993),(994,8296213658008971232580548327227402),(996,123616354697178089397747746),(1000,238048294289434),(1040,14315123807345938333762),(1060,105562780868657),(1061,1504246261309063238),(1062,196819561537603),(1063,196819561537571),(1064,125359158403281),(1065,113813011112078),(1066,11142049619144025038865),(1068,2629919),(1069,8486470661086043594886),(1070,936862535705477262),(1071,1117019161626460249),(1072,51681409073200),(1073,157784281153584),(1074,1117024659184681049),(1075,238048629948464),(1076,3449209),(1078,3383599),(1079,13872496542763753201752),(1080,396360199998488593),(1081,1589822347588845582),(1082,3383390),(1083,3088695),(1084,2580574),(1085,544999332895195192),(1086,2891870),(1087,6308954192),(1088,16616688737389691836617105506075492358),(1089,1080990364070625361),(1090,1080950781651853342),(1091,3481959),(1092,1914086473058533414),(1093,544999333566333016),(1094,100615380738099),(1095,1589832798050156604),(1096,1103507267192979656),(1098,8412692695292820635790),(1100,508966138500857936),(1101,508963938806399024),(1102,1026937277300465809),(1103,8412670174545636294795),(1104,3547423),(1105,3023121),(1106,11142297321521979711530),(1108,3506270),(1109,2482463),(1110,1080949679992610877),(1111,846813858651195502013163159567),(1112,101167351095319),(1113,1585329197550338065),(1114,1360145914559586318),(1115,11142545048088787271694),(1116,111225640025567413313937456),(1117,124523824041331083014840368),(1118,7637848342013284106256),(1119,968374535870169230),(1120,132506722082992),(1122,968384434159288487),(1125,1364642366220353550),(1126,1288059732078305294),(1127,35737349472282),(1128,1121528814205984944),(1129,1121523864993988761),(1130,28412155107915735849156622),(1131,59379936788509),(1132,963850593868234838),(1133,1855549573910167608),(1134,3514721),(1135,2892097),(1136,3449143),(1138,3416379),(1139,864771402066083904),(1140,2028448957264014187371642338213922),(1141,1040449725382910154),(1142,508965587134193681),(1143,2398346971951317434382),(1144,1396217593001721878),(1145,136904768684244),(1149,8523422699330979070151),(1151,614083851459823072425442214026),(1152,3088727),(1154,423364756406321166),(1155,3547439),(1156,170427993604118),(1157,1117010367546597430),(1158,2892119),(1159,3416445),(1160,614054529363309102598229131288),(1162,3468402265405987979312),(1163,118761685434515),(1164,72846340947973834312122568),(1165,1040449725315760270),(1166,824241204979908742),(1168,172627352543258),(1169,9150301218122102784120),(1170,2892111),(1171,9187528005075795230806),(1172,136905573990457),(1173,7674777888648294695046),(1174,51681408974877),(1176,13208413754460270542886),(1178,1040455772025569414),(1179,86868331618334),(1180,170428060852262),(1181,175926222913565),(1182,968391031765778567),(1183,28411527860064937010446350),(1185,972895731307430035),(1186,74962293209726508034556072),(1187,131951059542065),(1188,51679127060494),(1189,16711983288),(1190,132505715417264),(1191,3481969),(1192,1040445877024710791),(1193,131955691233424),(1194,1040455773166289031),(1196,1040445877024571527),(1197,1414189110020775962),(1198,1441187618644942865),(1199,1085469226834428073),(1200,208915330203708),(1202,864792845160382608),(1203,4169446096399176540186),(1204,1040455773166624934),(1206,8523413693780991590534),(1207,1035928529676681350),(1210,15906472108),(1215,136350046003230),(1217,132506990542897),(1218,1360145914492403726),(1219,17115838850114959986196219847254360074),(1222,292759817121046542),(1223,1585333595462565913),(1224,508965584919306266),(1226,936862532081139847),(1227,203417771982898),(1229,170428060852246),(1230,35737886449686),(1231,1116976274834137143),(1232,35737886343194),(1234,1085473625417785500),(1235,136347495784491),(1238,15369437304),(1239,113813212414094),(1240,1085492868750647503),(1243,64684615583706341249065015),(1244,87421510336535),(1245,7933036814230610911367),(1246,1121528813870399686),(1247,208923115028540),(1248,14362984543),(1249,1441218405574565936),(1250,1657386792259018769),(1255,203416228479031),(1262,134704537428114),(1263,238048294354986),(1264,11437445227251558137903),(1265,132506722107501),(1269,106115490054193),(1271,113647919311264158063460408),(1273,1080943079768596527),(1274,1711429987989159996),(1275,9150449786876590481433),(1276,108207753123015370616922210),(1277,1657386792460615728),(1278,8486470663288824971398),(1279,396364601333694486),(1280,105563585773629),(1281,118211594215559),(1282,1026942225639637192),(1284,819734300642762767),(1285,1288077324264357913),(1288,118761685868742),(1291,828762948898046099),(1292,66526762434616),(1294,6308986968),(1296,1630365194696540234),(1298,132505111232617),(1299,132505110650929),(1300,1288081172555079702),(1301,1040449725517127830),(1302,7674777888648898789520),(1304,1657386792527921231),(1305,1585318751787147337),(1306,3407966),(1307,6308954141),(1308,63778922938460),(1309,226507180834876),(1310,66498853124626031253307535),(1311,972895731106373779),(1312,423369154989801494),(1313,1121521666105204940),(1314,9187577554574280941721),(1315,114363102478471),(1317,1040450275608289415),(1318,8486475169637500305608),(1319,8486466158589753508040),(1320,1657386792527716400),(1321,4464634545523806421080),(1322,1035929081647349928),(1323,51681409040432),(1324,132506655072457),(1325,1044962122311065769),(1326,1121523315976364201),(1328,1121523865128206516),(1329,1121530463808970968),(1330,936862535235461255),(1331,8855486620552901755047),(1332,1085481871217631337),(1333,11437373169657520209951),(1334,116009685147786),(1335,51681073446938),(1336,206723823378520),(1337,1040450275608510671),(1338,1121528814205984976),(1339,6774859662702258768415708425093199),(1340,1121530462130938039),(1342,15503769766),(1343,14020070482157679116345),(1344,1121528814004134022),(1345,17780452892580513814275791073520713762),(1346,9187564043225576104141),(1347,9187564041576107335884),(1348,864795044183605392),(1349,51679127093270),(1350,1657386792460812367),(1351,118761685827607),(1352,203426093613138),(1353,972895730904776839),(1354,2271889873848535090615370251567138),(1355,1085485721589465289),(1357,2292182186367447838471540521107490),(1358,1026919683100868776),(1361,75264524642109967228846280),(1362,14020647011079904788537),(1364,6308765744),(1365,1121523865061171383),(1366,203423812059186),(1367,14462706768234112671750),(1368,8412683685340961161351),(1370,931039717331005828323848421448),(1371,118761685434439),(1372,1630361895557636173),(1373,113652604392412726822567977),(1374,203423812575348),(1375,972895730300870791),(1376,2454451369437833468400015279292450),(1379,1085495067505336465),(1380,136351656615990),(1381,15089733908563597942790),(1382,12322848430735546228806),(1383,62128715923535),(1384,67963555842068352477073370509482319890),(1385,13652112894997371207764),(1386,1044962122311327951),(1387,68915893012521213693763723),(1388,6308986960),(1389,12212194982943049449538),(1390,203417436438547),(1391,1121502422705299632),(1392,8486479672687237652682),(1394,21475369008),(1395,1044962122311057576),(1396,1040432129908031623),(1397,1121523315238314134),(1398,136905573728345),(1399,12617996332615759814675),(1400,175929981149237),(1401,1711543786435780661),(1402,8560329705974532849870),(1404,117269494144196338226946082),(1405,9187564043226448634072),(1406,1121528813668991177),(1407,175926222954521),(1408,47525417897482564647499574857294815246),(1409,21475369016),(1410,122105197422654854925770786),(1412,9187523510829668040857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394391,get4 s2394391 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394391 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24409e810d02f1 0x92c4c688cf00ee 0x270403281730e6e 0x132c412820702ee) (w 0x8b2048c05d00e6 0x60432e87370cd6 0x1f9c13e89b70616 0x209410380650122)) (q (w 0x132c18d833300e6 0x92c11a409180ba 0x5cc15b8737037a 0xc2c139827d0fce) (w 0xce4335886d0cba 0x5dc4e080650122 0xc6c0398825040e 0x522048c05d0996))) (q (q (w 0x5e4308810d02b2 0x1e403d8077000e 0x1f9c0b98737131a 0x1974185827d0502) (w 0xce44d0866b027a 0xccc18d80910582 0x5dc4e0806502d2 0x209410388070f62)) (q (w 0x1ee02e80730996 0x166424786fb0b6d 0xb041a082f11052 0x11ec2a18ae08123) (w 0x16441d685970b86 0x1b5c46e86f30a9a 0xc2c33186650cc2 0x208c19f84e704e6)))) (q (q (q (w 0x209410384e904ee 0x130c048832500e6 0x60c3ab817f0eea 0x132c03d80b500ca) (w 0x56602e81771382 0x16cc0b9c3ff1449 0x2374434823d131e 0x1c4c388870f02ca)) (q (w 0x20a42cc848f12c2 0x81c0bb809102b2 0x60c3ab8073104a 0x5fc3ba84c3064a) (w 0x132c032807b016a 0x2294493409180ba 0x5662c0857d047a 0x298c49489e11045))) (q (q (w 0x5641ff84e308f6 0x17642cb88290a9e 0x2384384866712c2 0x198432e849911ba) (w 0x9f418586630cca 0xc9426180910fce 0x1ec05a817f0eea 0x5dc2658825040e)) (q (w 0x19402e80730272 0x9d418f830a80bb 0x81c273854880cb 0x1ee1c08a7c80e7) (w 0x15f2048c39f0711 0x23c39340b58a6e 0x1fc39a41398106 0xfaa09cc1390f1e))))) (q (q (q (q (w 0x23c4a4415986d2 0x101438084e082ef 0x1e3c09f877284eb 0x1e6c09f877e84ef) (w 0x10c64ef862c87e7 0x23c3c544738636 0x44340449d8fea 0x1e540098795001a)) (q (w 0x4400988e6895b 0x25d2258c7fb001a 0x12d62bf858307ae 0xda264c02d03b5) (w 0xda43fb44e38702 0x55447345438ffa 0x101c208881a8b0b 0x4840aa891c8b3f))) (q (q (w 0x1e0424787448b7b 0x16f60ab85bc8bdb 0x23fa0e5c1cb0a79 0x17c621a8479073a) (w 0x28aa2fbc0d70509 0x2c5744601886a 0x1866090891c8c23 0x48404a80991239)) (q (w 0x18fe05281788c7b 0x1e62322c4e70fd9 0xe9c533464d8aa2 0x171a328c5c10b86) (w 0x16a4227835914ce 0xf1c38646538ca2 0x15c410c81e70516 0x197e2b985d50ba6)))) (q (q (q (w 0x661cc80190075 0x1a02330c35d0845 0x137a331c0970136 0x14642b94667880a) (w 0x19c633b85e48cdb 0xd8233dc6f30b29 0x8f4433441f883e 0x1ace2a888988d63)) (q (w 0xada35fc2070a91 0x22242ed46c585e2 0xd422346c789ce 0xe9429d46d18012) (w 0x120424187628dab 0x1b8e24787568db3 0x17da377c48f0e8d 0x11442d445f78532))) (q (q (w 0x5540ab819e8deb 0x1b6437188288df7 0x1d5424188108dc7 0x1c0e14c82b68e03) (w 0x67a386c4830ebd 0x33c142472d8022 0x1e42399c2bd056e 0xcb4256474d822a)) (q (w 0x14e425a44ad865e 0x11c41cf85c68ed7 0x11ec2e386e28f3f 0x13e425185be8f43) (w 0x1eae1ad84fd06be 0x18c4315800303a1 0x79429486c90d96 0x10143f246c989e2)))))) (q (q (q (q (q (w 0x16403a46cb8fe2 0x1d604787e480b3 0x2ca3dcc4f914cd 0x78c00c40b38242) (w 0x78e04e86628033 0x2bf205ac4170169 0x134c577435b86b6 0x198e02e804e882f)) (q (w 0x1e7a2d6c4d30b59 0x252c328479f892e 0x1dae0d7876a8ca3 0x1e122b0c1b70ac1) (w 0x13cc54d478586ae 0x1f562788ac08f9f 0x1c723ebc197130d 0x134c3e2471d89e2))) (q (q (w 0x199e266866689a7 0xfaa13ac4cd04e9 0x132c1b484070106 0x178c30180928f8b) (w 0x180e03b89b88127 0x13723ecc4e70a09 0x1dca3edc4c311ba 0xd0a3eec725080e)) (q (w 0x45c50b481585d2 0x215e46b8774908f 0x219e142800b03b5 0x222614a886b8e66) (w 0x224e27c84fb0afd 0x225e28785210a75 0x189e313865905c5 0x216a32cc6fb117d)))) (q (q (q (w 0x754399485b8236 0xca619485289133 0xada294c52d0b81 0xa6415c48a78506) (w 0x4c36f48c38b82 0x20e641c800d0022 0x5e2089c1170225 0x298455548c7822e)) (q (w 0x233e08a82b89193 0x2b23a6c74d0e8d 0x4c0d248a39146 0x235e27b800d0022) (w 0x16a2471c013033d 0x14642da48f58892 0x23e601a83fa91ef 0x17a2447c88f0ccd))) (q (q (w 0xcc15e48fd81da 0x240e0e6868291ff 0x11d423c839d1409 0xb401582bc9227) (w 0xe941d185c6923f 0x24be08a87469253 0xae2499c24f0e4d 0x1c644b049418236)) (q (w 0x255e29c88c88e33 0x1b0a4b1c3690f1d 0x1b0a4b5c117023a 0x343ad80110026) (w 0x71c3f249718eb6 0x14b45734973902e 0x404077875692ef 0x25e610387ee8eaf))))) (q (q (q (q (w 0x1d5c3a780f10fcd 0x4c00686848eaf 0x2bd2009c82d0022 0x9cc52a482d88da) (w 0x7d60fa862c92f7 0x21ca4bec41b0b05 0x22024c0c667011e 0x261e11c8235009a)) (q (w 0xab24c4c24d0675 0x14d417d427b84f6 0x14d613e847285f7 0x2bb24c5c5a1034d) (w 0x13e42df498f8b2e 0x212440044fd89fa 0x71c41d484993e6 0x264e11c88b50fde))) (q (q (w 0x5ba4ccc2cd14ad 0x12ec33e49a180fe 0x26a616f83389347 0x294a193c3270f91) (w 0x12ec34147c98b32 0x122c51949ab897e 0x268e25f89a29367 0x16ca4dac1110579)) (q (w 0x740e849b7872a 0x73a4dcc235046e 0xb1c2f549c18042 0x268c2e942c785a2) (w 0x271e2e685908ba7 0x26e62f286311371 0x25624e4c07707f5 0x229c39949598136)))) (q (q (q (w 0x272e36b8548914f 0xdd24e6c5e91355 0x1f3a344c5e90d12 0x29b24e8c4870916) (w 0xeec1fc49d38776 0x17724ebc09713ab 0x18a42af49d9828e 0x18a607389488abf)) (q (w 0x176a4edc13f0ee9 0x18b24f0c5511396 0x133c39047d18fa2 0x2d605a8a4e93cb) (w 0x1dd4261840715b1 0x27a602e8a5693cf 0x29024f6c32f0f65 0xcb44f649f180ba))) (q (q (w 0x27ce0bf877493db 0x19e2502c0fd0bb9 0x110c05e801b0726 0x137c2eb83c9008e) (w 0x5840b7816d09ba 0x17cc46e870902c6 0xc34332865d0c2e 0x133c192813f0986)) (q (w 0x2f62048902808f 0x21820b0c5971559 0x1b8c43d4163847a 0x17443a416d80ba) (w 0x110e13e8a6e8793 0xfe2190c3210bc9 0x2b62121c8530486 0x113c2b044cf8822))))))) (q (q (q (q (q (q (w 0x185e29484b50b8e 0x240e4118827124e 0x14d2493c24d1551 0x25f229ac825040e) (w 0x17429a4a078a2e 0x14d63fb87d30fce 0x16044a683db06c1 0x281e1358a0687b7)) (q (w 0xa9a506c26b12f9 0xab2507c2d1037e 0x2762509c23b02d6 0x28562f289d9828a) (w 0x284c19181c5037e 0x241c188830b00ca 0x285e31685f50caa 0x1ec43c8827d021e))) (q (q (w 0x1f9c02e8807103e 0x3dc502410f8fa6 0x286e11e8236940b 0x2094218c2070861) (w 0x27ca50fc05d04fa 0x1f4c3f38a1f064a 0x10b2087c535021e 0x16742c845358182)) (q (w 0x167635c81a70376 0x179a3f3c23d0471 0x8d24f9c08b010a 0x1d5c3c841ff83fe) (w 0xf6e22683da943f 0xc6c511c05d0e41 0x28ce4d18b04945f 0x26ac24589b710fd)))) (q (q (q (w 0x1c242ea821d0bd6 0x1c6443a8aa90df2 0x1ec440f88070636 0xb5c2cc882900ba) (w 0x29064148a2f05ba 0x124631586a70921 0xc2a20ec41d083d 0x1740b1441f840e)) (q (w 0x100c1f341638636 0x1a3c34183b506ce 0xf9e4d186cc86cf 0x1a9e02e82c10e41) (w 0xb044f24a498636 0x1745544a4f8636 0x297e27389e094af 0x240c27f897b0861))) (q (q (w 0x292452b823d0ed6 0x290418d805d104e 0x249c3e98825021e 0x1f4e3fb805d0fa6) (w 0x194632882990ca5 0x296a46cc10911b1 0x1b4c2a641f983f2 0xada481c4e7146a)) (q (w 0x22d214dc2950536 0x27cc582497b80fe 0x6f407382bc9483 0x1382524c23b02e2) (w 0x101c40e487390e6 0x296e26e84df0902 0x22ae0b888ab0475 0xd161a2834908cd))))) (q (q (q (q (w 0x2352530c2550679 0xb0c2f248d580fe 0x8a411088d094cf 0x11fc20189fe8443) (w 0x2044a4436586ca 0x13c24e894893ff 0x1fc4a44a7b8f16 0x235612588d49533)) (q (w 0x296c26e84810e85 0x1e043ee87b694b7 0x1fc23dbca5b0986 0x10252dc7ed0a5a) (w 0x10143a04a9b8752 0x25722cfc59f0e6a 0x1d4254fc8750cd6 0xe9c2514aa18906))) (q (q (w 0x2a9e2e185c1089a 0x106c29c82690b05 0x1d603a878884d3 0xa364cf828d0e9d) (w 0x267e4cf89f70ea1 0x115c3ab80f50e8d 0x2ab6047817093ef 0x226a559c24d10c1)) (q (w 0x71c4824ac18822 0x2b162cf887e9587 0x92c3a182cd0e5d 0x1c82571c33b0672) (w 0x9345284721859a 0x2ba60cf82b694a3 0x1a0a1eac3d50845 0x1e72576c4c1097a)))) (q (q (q (w 0x2a2a390c7890e42 0x1f42577c17704ee 0x13c42d94af7840e 0x7bc2bf4afd89ea) (w 0x17ee2fd85fc960f 0xcf40de82c10579 0x14b42e345fd8472 0x26c0eb84e29617)) (q (w 0x26aa01ec03d0222 0x68c57444e3864e 0x2c364d3884295d3 0x41a587c3b30a95) (w 0x190411d41078c12 0x2be431881d08c13 0x42608486808c63 0x179a320c3690a11))) (q (q (w 0x2034474404d809a 0x27ba474c7c31066 0x28942d949ef87fe 0x2c462148678944b) (w 0x1f62589c2290afd 0x4fc0b74b15838e 0x279e4f38736962f 0x20ec42088f71085)) (q (w 0x2c6e10388429633 0x1e6a58ec2070e7d 0x4fc4ad49339266 0x2c863c0879d163f) (w 0x2102591c8b51031 0x279c4084b25840e 0x45407288ce93cf 0x1adc10389de81cb)))))) (q (q (q (q (q (w 0x6c40da827093bf 0x26062618980964f 0xfcc127813f0e49 0x204c02387729653) (w 0x39c5144b2b900a 0x2cbe54c8736965b 0x2cc61a1826b031d 0x5da599c3691079)) (q (w 0x123c40e4b3581e2 0x123c41c4b378eaa 0x1d0c24787229673 0x137426f8b37080e) (w 0x22843038b009677 0x2cf609c89489603 0x1dca59fc4c30f01 0x130c3bf4b418986))) (q (q (w 0x1cdc4d087909687 0x1c045a084dc9343 0x35606a85808e03 0x137c59b840510c9) (w 0x286441c4b4589ba 0x22c0a289cc968f 0x2524545840d010a 0x20143d688131036)) (q (w 0x273659a8726900b 0x27340c58b350ec9 0x62c59e49cd880e 0x115c3c7870101e2) (w 0x130c27089cd0256 0x26b454e470190fa 0x252435088ae939b 0x2cd607888af8e36)))) (q (q (q (w 0x59403c85d1161d 0xf7c3cc8207116e 0xc8c4df4079920e 0x16cc28b871d0afa) (w 0x28d4369807882cb 0x103c410868b0c5a 0x62c1a18727047a 0x1e343c98765095a)) (q (w 0xffc25f84bb166a 0x12b643f84c30e02 0x1c0443f83ff1669 0x174450c879c8ba3) (w 0x287425682c105e2 0x21fc1ff88ae895b 0x1c0657a8aaa8ba3 0x26c425183791459))) (q (q (w 0x2aac14c85a5056e 0x14a4296818b1192 0xf9c29348af85e2 0x16cc01c84e1072a) (w 0x186c434860d0d56 0xe603f81710c3e 0xf9e09c859f10e5 0x232414f88af1661)) (q (w 0xbc44a585290a5a 0x22be24184ac90e7 0x287443f84b51009 0x5dc39981f303de) (w 0x6bc0d880f10906 0x3c424185d105da 0xcbc3ba45d1915e 0x207c13080470686))))) (q (q (q (q (w 0x20163d987b1100e 0x215c11e89ed0685 0x23c2a884050a3a 0x215e4088825104e) (w 0x204441386e3159d 0x1044127851c915f 0x9940c7451d80fe 0x6bc0d883310686)) (q (w 0x170424b821084cb 0x59a4dfc2f114f2 0x88e19783430446 0x97c05c82270685) (w 0x24fc19789ea844f 0x14324f5c139031e 0xd0a2ddc4710b76 0x23024f6c2611626))) (q (q (w 0x12a41b084770a16 0x23060db86db04c2 0x1d0a132c18b04c9 0x123c43288430a3a) (w 0x2c4e196872c961f 0x11da59ac6d51255 0x1bc0b34b3d81b2 0xd74254406f865e)) (q (w 0x63c19688149693 0x2aaa196c1b504e2 0x2a162968a851486 0xbc442b852d0e01) (w 0x26f42368aaa8e03 0x23c45548578a5a 0x1ebc37b8b4b840e 0xcb44f58010969b)))) (q (q (q (w 0x9dc4b38772969f 0x1df25a8c81b1682 0x260640c88411302 0x62c4c08b4b16a1) (w 0x250442b8b4d169e 0xbc452a894b0e02 0x1b1401884e9037a 0x276c4c8498181ce)) (q (w 0x147439b818b0eea 0x2d2e4128873104e 0x67c53c846b0dc9 0x24ac19689530b52) (w 0x4fc4b346e58062 0x1bdc35a8b4f8986 0x25c48d4b518d52 0x1b940c58b510776))) (q (q (w 0x2d2c4a0885706fa 0x295401884e91302 0x252c2e8812b0d8a 0x62c597485785e2) (w 0x201c40f80470eea 0x101c58e49418f62 0x2c8c4c0c23709c2 0x188430d84990d56)) (q (w 0x15ec495813902e2 0x11b428a89bf04d6 0x11ec27489410246 0x2b7c53c85c1047a) (w 0xacc14282950532 0xbc442b8273019e 0x2cda42bc0e70ba2 0x20424a0c12b02ee)))))))) (q (q (q (q (q (q (q (w 0xcbc56b481182ee 0x224c1a1818f137f 0x24fe09c893f047a 0x2bba56bcb211085) (w 0x2d3449f8b1d8316 0x174409588110236 0xe450e493f81ce 0x20a437187370b32)) (q (w 0xe60958807103e 0xd0c06a832f1625 0x924495857b0af2 0xe408d837d15aa) (w 0x13a407385d10256 0x3562b384ff0062 0x8a44ba83b707e9 0x28342c083430a16))) (q (q (w 0x24fc06a841b04d6 0x35601881bd10ae 0xcb41f389eb1671 0x215c0738b1d0256) (w 0x2cd456a43e7837a 0x2a2a40fcb2f06fa 0x23aa49fc18b13b6 0x36423886d5095e)) (q (w 0x24fc1be8ad50492 0x13fc06a83e7103e 0x174415b8a550062 0x356274885701ce) (w 0x59c4a684b308e1 0x160c115853d073e 0xcbc13081b7128a 0x6ac0a9806e8457)))) (q (q (q (w 0x138406d84c30fba 0x12e44a08133168e 0x186c30686ab1676 0x46c09181710c3e) (w 0x174409588110272 0xba4160885701ce 0x25a401c406f81aa 0x8aa01cc4e909fe)) (q (w 0x138406d84b907fe 0x1834355813309ba 0x1d0a06dc61f0c36 0x8ae0b8807f1432) (w 0x4ac5a3818f01b6 0x123c54c874281b7 0xe459780db065f 0x215c07385d100de))) (q (q (w 0x35415882e90582 0x39c58e406f8ace 0xddc4a68a1081b7 0x24fc4b4853d152e) (w 0x1bc13580db141a 0x13a442b80e70ba2 0x2c3a037c0d50562 0x189411540db8256)) (q (w 0x2e2115c0e701b6 0x21fc1ff83f70052 0x2d441dd809700d6 0x1ae5a3825f0316) (w 0x217c42189a714bd 0x25a4035848f10ca 0x24fc08d8123163a 0xba4158806f0456))))) (q (q (q (q (w 0x4ac27480d50582 0x1ae42b80e70ba2 0x2d0427084051685 0x2c8c4a0898080df) (w 0x188430d84990d56 0x356073813902e2 0xf44115c153096d 0x24ac1bb846f0346)) (q (w 0x137427084b907fe 0x48c43e832f019e 0x9ac06a8039165e 0x174409585671662) (w 0x8f40dc82af01ce 0xa14159829b102a 0x27545774039819e 0x2c40c5812316a2))) (q (q (w 0xe4196893f016e 0xacc142829b102a 0x39c42b806b019e 0x2a9a01cc5d10256) (w 0x35c11184790dea 0xa1428580d30196 0xcb40c788c9139a 0xae44a586510b56)) (q (w 0x2322035c2f1057a 0x2412058c2f11186 0x9ac2bd8a2d0272 0xa1414a8adf047a) (w 0x6f4540800b006a 0x2b7c05b83dc81ab 0x1b40da82950a7e 0x12ac5218285123a)))) (q (q (q (w 0x11e423b80d7095e 0x1c02036c2f10572 0x75c285806d1696 0x2c406a865100d6) (w 0x252c15c82bd09d2 0x8f4482406b85e2 0x6f415c8295102a 0x2a72036c139057a)) (q (w 0x142c25489ed06be 0x76c23c84750db6 0xa14402800b086a 0x4ac2e8806b00da) (w 0xe415e82b904e6 0x81c0fa406d89d2 0x15ec56a40b7904a 0x75c48e83bb11d6))) (q (q (w 0x76c1078ab0831f 0x205411e80b7031e 0x6f40dc82950506 0x28ac0ed40b789d2) (w 0xa14402800b086a 0xae413982bd016e 0x11e4285857e831f 0x2c06b822903b6)) (q (w 0xa5414288050662 0x1b4135818b0686 0xae415e8273031e 0x26c2036c5d10072) (w 0x9245168477088a 0x63e27f8a2b06fa 0x88e41486e31431 0x97e27489690779)))))) (q (q (q (q (q (w 0x160c141c3ef096d 0x98412f89fd0396 0x11341af835d153a 0x11e423a839d0952) (w 0x2c00780d301ae 0x2d1a12fc293057e 0x160a14dc839091e 0x10bc21184790a16)) (q (w 0xa6c13088c106ba 0x13a436d812b031e 0x11ec2888ac6831f 0x10bc23c84750a16) (w 0x13a4095829b1182 0xba412f82c1031e 0x11142b0418f8256 0xd4501826108ee))) (q (q (w 0x63c0ed81cb0536 0xb04174822304be 0x174401c806b00da 0x11c3c0406d8256) (w 0x63e40787c7106e 0xd7454e8421044d 0xa446284a906be 0x35c053847908ea)) (q (w 0x29e15c8285001e 0x8d404781991655 0x1bc26e41cb8472 0x8f40e5864311ba) (w 0x9cc14a83430316 0x1be174832d0572 0x72e26e8a19167d 0x2b12111c08f04e9)))) (q (q (q (w 0xe4035806d01b6 0x63a113c12b0ba2 0x29c037848f0316 0xaf413981bd03ae) (w 0x1ac03688af0572 0x1be09585d10072 0x2d140e5848f167d 0x1bc160818b10fa)) (q (w 0x4ac2e8803900d6 0x1dd2037c22700da 0x287439b84c30316 0x209437188270a3a) (w 0xdf41248b3c814f 0x13a427f806f044f 0xe4035806d014e 0x219a037c12b0ba2))) (q (q (w 0x9d615c82bd065a 0x1d0c421851d1089 0x9d41608a190537 0x174401c806b01b6) (w 0x36e037806d0256 0x130c2cc886f0ef5 0x1c6c0fa8869164a 0x8f443e818f09ba)) (q (w 0xa5423d83430316 0x2c01a828508ee 0xaf413981bd03b6 0x259c42142758572) (w 0x21942f6813f167e 0x62c43e81cb091e 0x1bc06d82750582 0xe4035806d014e))))) (q (q (q (q (w 0x23aa01cc5d10256 0x36436a8a7313a6 0x13fc1be824915aa 0x13fc113406b912e) (w 0x83c47c896e80db 0x6c444c406f8526 0x7cc2888582814f 0xbb413381b10e66)) (q (w 0x154403940d98072 0x8ea039c73f0e82 0x1cc03f88b3164a 0x220c46e89070da6) (w 0x21fc454862d146a 0x29c06c812b04ca 0xbb40d88733037a 0x1c7c23a40738072))) (q (q (w 0x1fc4a480e712de 0x7cc3d08aab0e86 0x29c0d8873303a6 0xbb4132847b05da) (w 0x4ac01c8073091e 0x1ce3f383428073 0x220c3a0859910dd 0xbb405340d98e86)) (q (w 0xbb40d8895681b7 0x89e1be84768397 0x36008800d11c5 0x12a213ac87511b5) (w 0xabe23a8479073a 0x1992158c37d1129 0x62c3b242b38fb6 0x287420384c30e4e)))) (q (q (q (w 0xcbe01c878f10fe 0x29321afc5171191 0x14dc2968a550bee 0x101456c439d8a72) (w 0x2aac2e1839d0f36 0x1e44247879d05e2 0x1e3c197847b0906 0x24cc44d43bd8072)) (q (w 0xef426187650316 0xe743cd84050a2e 0x1e741788aab0b86 0x11ec2418791091e) (w 0xcbe01c878f065e 0x2b6a1ceca8510e5 0x8f43938079081e 0x12fc25d86d30316))) (q (q (w 0x18b451a8b3115be 0x2954444887f143a 0x1e54095839d0396 0xcbc01c87930f1a) (w 0xd7c2e5407985e2 0x4ac4998727065a 0x72e01c879b05e2 0x1ab448789f50f31)) (q (w 0x1d94261832509ba 0xbc405381cb0316 0x72e01c80790f36 0x1e6c49986490e4d) (w 0xc944ef84dc865b 0x29543b282730986 0x154419682650316 0x1e43cd82f10256))))))) (q (q (q (q (q (q (w 0xe43cc81cb0072 0x17dc51f856280f3 0x2aac1ce853914aa 0x1b920e5c2f10b86) (w 0x1b141b088eb082a 0x158c23b842f095e 0xbec299837d14e6 0xbc42e18aab018e)) (q (w 0x2b0439340c78396 0x1e6c55585171266 0x11ec24187910396 0x4ac3ca832f00f2) (w 0x17dc3cf432d8072 0xcb41328a550422 0x170c3c881cb018e 0x1e423d84831556))) (q (q (w 0xe43ca812b05e2 0x14c425a4079865e 0x72e0d78267018f 0xffc1be8a2d12d1) (w 0x13a4256887f0f22 0x1e43ce848f01b6 0x222a132c32f0072 0x994506851712fe)) (q (w 0x1e43ce848f065e 0x25fc0b242658072 0x1be43848a1905b2 0x21d41ff84bf0976) (w 0x9943cb887f143a 0x1e7424787830f1a 0x69a0b2c03900f2 0x268c3e785d50646)))) (q (q (q (w 0xb6420684bb0e12 0x21fc50e887505c2 0x1e0c3c6897f1432 0x1e6c3ce848f0f26) (w 0xe601c807902ca 0x15443248b4f0e49 0x1dfc159895a80f3 0x596420818907e6)) (q (w 0x1adc15c88a11659 0x130c02384dd04e6 0x1efc41781890efa 0x264439242659016) (w 0x1e603c824f1652 0x2252159c9db1341 0x20b405842d980ee 0x26f4296839d1556))) (q (q (w 0x27b419584b485c3 0x1be448385b30a2e 0x1d8c2cc88750c5a 0x1d6c3af820705c2) (w 0x4dc05842e189d2 0x1df2195c52d1556 0x241c261872512f6 0xcb611e862d143a)) (q (w 0x2892197cb3f1439 0x21fc37c83ff0b32 0x634196832f10ea 0xe4170832b0312) (w 0x1c8c0c5874485c3 0x1d843af851d169e 0x99403c81648657 0x63401c832b0312))))) (q (q (q (q (w 0x1e601c82e10656 0x2aaa0b2c2790b39 0x1fc52442658a5a 0x62c58f85ec85c3) (w 0x241c2fa82e10e46 0x81c454862d0be6 0x11ec13280390ebe 0x10bc072432f80f2)) (q (w 0x292c36d84750082 0x21e456b40e5822a 0x1874472895a86bf 0x20943ba89db073b) (w 0x3941af84810566 0x13a4197818d0312 0x1e423d8265014e 0x2c9c14f8ade81cb))) (q (q (w 0x2cfc2678742853f 0xa5c09d432f908a 0x18a214bc2850082 0x104516813b0272) (w 0x75c285845312a6 0x170c14f87330b52 0xbec1958aab0a66 0xe4072807908f6)) (q (w 0x39401c832b031a 0x1d7c28e872285f7 0x1474413435f8ec2 0xa5a1dec8250e6e) (w 0x11dc23a837b01ae 0xef408a88cf1496 0x11ec14d835f0902 0x6341954297814e)))) (q (q (q (w 0x1e407282fb052e 0x194c39940798072 0x14644e240e59296 0xd406b896e852f) (w 0x233c23b8475057a 0xd40ed429b822a 0x1e0403f8b1685f7 0xace15984810e86)) (q (w 0x1d1402388b11451 0xcae3a987490eb2 0xe721afc86b14a9 0xcae3a2832b027e) (w 0x241c170818b0e45 0xcac454862d0be6 0xb8601c875f040e 0x20f441d851d0e79))) (q (q (w 0x1d042a8866c8657 0x2524370807f0e7e 0x9cc555818f10ea 0xaf415b80e7026e) (w 0x99c0fb81ef0656 0x6bc1988343047a 0x62417041b18362 0x9c406a82bc83ef)) (q (w 0x29e42e08815026e 0xd7c14c81b5052a 0xb8403c81b114aa 0xa6c15940d583ee) (w 0xa5440a832d08f6 0x17cc0d88a5506be 0xb8403c80d51152 0x1e6170818d03ee)))))) (q (q (q (q (q (w 0x1e401c81890e8d 0x29e423d84dc81ab 0x1c642eb879d0b2e 0x3543b284c3064a) (w 0x1e443a86ab0e12 0x8ec0de825e80f3 0x2524103890701ce 0x1fc3af862d02da)) (q (w 0x1d1c160818b0e46 0x1d8c2cc82ed05d2 0x1e4178803905de 0x268c0b287ce81ab) (w 0x1c242cc87190baa 0x4de51a86f110ea 0x5960d387cf0ba5 0xc7c2d18551026d))) (q (q (w 0x16d428c852502ca 0x121c24586f90e12 0x3543b08a1910ea 0x1d243ac82c10b32) (w 0x84c17887630ea6 0xbbc17682e912e2 0x2bda06ac03900f2 0xc9438c4137864a)) (q (w 0x1d8c06a87450986 0xe403c82ef05e2 0x1e612785ca8073 0x279a06ac5511471) (w 0x59643a86ab0f6e 0x2d0a0b6c8cb046d 0x287443f80d90822 0x128a06cc8750df2)))) (q (q (q (w 0x2964058844f08da 0x9942968529137a 0xeec57440b189d2 0xfe404f8ae88363) (w 0x224c1b041b18362 0x115425b823d076e 0x1dc06580d70472 0x5e415c85a7037a)) (q (w 0x55408b884702ea 0xffc25c81b1001e 0x21fc50e89070756 0x1b8c252862d02ca) (w 0x36c0bf8611007e 0x1ca01fc0b10072 0xa14039c907052a 0x29459d800f0d6e))) (q (q (w 0x10d414240b180ee 0x115c06d8a2b016e 0xa14039862c816f 0x1dc05b80a5001e) (w 0xaf40de86fb02f2 0x184401f81210572 0x130c3ee403f8072 0x1bc08e81b080e7)) (q (w 0x2874039887e80df 0x11ec2bd806f016f 0xa644238a790b82 0x26941af82950686) (w 0x32e01c817f067e 0x2cec06dc4c30bd9 0x2de43a86ab016e 0xffc56c80db10fd))))) (q (q (q (q (w 0x211c06580b700de 0xe40bf89a506be 0x120c413403f807e 0x10443bf406f8ec2) (w 0x1c3441240cb8e4a 0x1d14241877481b7 0x5d60bf803882cb 0xcfc59382950685)) (q (w 0xa5c39140e581ca 0x217c432894f091e 0x36606c85db065e 0x6c6464829f0b81) (w 0x28dc39280790efd 0x1c8c241873680f3 0x1c4446e84df0822 0x59426183250bae))) (q (q (w 0x142c22485bb00de 0x165c14f87330b52 0x145c03c847b0b86 0xfc0ba84e90362) (w 0x6c626180ca80f3 0x19620fbca1d10fe 0x11dc0de837d0162 0x130c09082b9057a)) (q (w 0x7dc23d85ed0dc6 0x5d401c861100f2 0x39406c4079807e 0xe401f817500f2) (w 0x1e603680b6807f 0x60c01c8185007d 0x27bc59f403f8072 0x21d450e887f0df2)))) (q (q (q (w 0xe40bf83410dc6 0xfc16082ef05e2 0x12dc02f80a48163 0xd7421789131456) (w 0x230421a872c814b 0x1bec0bc80a5055e 0x48430884e904be 0xbbc17488930162)) (q (w 0xfc1a082ed05e2 0x1b8c0fb40a58072 0x484274807881cb 0xbc40bf80a501ca) (w 0x1e601c803f05de 0x280c26485010da1 0xba412f80b70c96 0x2c4449812105da))) (q (q (w 0xbc401c817f00f2 0x36401f834105de 0xbbc01c817f00f2 0xe40c2803f05e2) (w 0x1d0c041881c8073 0x1e604f8178807f 0x27da052c10d12d5 0x13440ac40b18542)) (q (w 0x36617588c2816f 0xca2072c4cd1365 0x13cc36e415989e2 0x7de279855e82eb) (w 0x5da109c19b0e95 0x132c3db417789aa 0x99644983da84bf 0x2da133c4cd06cd))))))))) (q (q (q (q (q (q (q (q (w 0xd643304271880e 0x20f43e2881a852b 0xa7e4b187968537 0x81c592824f0e7d) (w 0xace22284b6855f 0x198a170c345100d 0x146418940398072 0x246048858285d3)) (q (w 0x197a176c363151d 0x7cc03542ef8f9e 0x1ae56a896900da 0x1b6192813f0619) (w 0x20e20f9c8b70f31 0xba2178c7b30902 0x21d442f88650df2 0x46c48b42e99432))) (q (q (w 0x1ff43e488008653 0x1d843e4875c8657 0xcb6174832b05be 0x1d643af85510cbd) (w 0x217c432884d109e 0x16c42d7848f090e 0xcb437087090d82 0xe443a871b05d2)) (q (w 0xc9c582886085d3 0xcb650e89ab1346 0x45423a8abd0c9d 0x120423d87f70b32) (w 0x14642a88706865f 0x1502198c823104a 0xcf458c81cd1356 0x13bc13988cf0582)))) (q (q (q (w 0x163c2c9819d0696 0xcc408a8475084e 0x120423d8af10b32 0x1c2437c866b0916) (w 0xcc651a86f110ea 0xad2196c51f0659 0x16642c985b5037a 0xcfe3fe85191262)) (q (w 0x2aa42cc856d0ba9 0x21d443f87090636 0x21821a0c0390656 0x16cc2ea871d043a) (w 0x1c2416b84bf0976 0x21d450c87190df2 0x166441e880d0f86 0xd0401c832b0636))) (q (q (w 0xafc06b82928657 0x1b04198833e8683 0x28d438d86f90de2 0x11dc1b1842710ea) (w 0x1f4c08a847b08ea 0xcac17480390902 0x20f436388408663 0xd8c1a081bd0662)) (q (w 0x1f4c08a847508ee 0xe4195847b0902 0x2540bc42e985d2 0xcc608a88d88657) (w 0x1f4a084c10d0211 0xcfe23d848108ea 0x2ce0aa80b31239 0x33606683310d85))))) (q (q (q (q (w 0xd0e0738a8b0e99 0x1360d3801b0099 0x200c42289270fbd 0x1d42174c2e90072) (w 0xcb2197c48f065e 0x286457885b305ba 0x19ac38d88690b32 0xb74530432d90ea)) (q (w 0x175410e871c86cf 0xc6c5548af10b66 0x1be433584bb0b32 0x28741e388750e12) (w 0x122c519439d90fe 0xcb45548af10e32 0xeae43a866b0636 0xb8441187b10659))) (q (q (w 0x29a42ea42e188c6 0x1522196c5990b66 0x81c1ff851713c6 0x1ffc43f85b309ce) (w 0x1be437986d3065e 0x21d42cc871b146a 0x21ea197c04f0ffa 0x287416f89a90b9e)) (q (w 0xeaa1dec8750cd6 0x1d741e8c7530e92 0x1be457e8115077a 0x2bc451943bd90ea) (w 0x175a1edc7bb15ca 0xeaa1f3c5990636 0x163c0cd834b09de 0x13bc1ed43ab932e)))) (q (q (q (w 0xf9c2c783ab0696 0x1c24335848b0b32 0xeae38d86f310ea 0x25bc07383bd05c1) (w 0x13c25b84270e3e 0x1be457e88a90d46 0xb8650e84b910ea 0xffc1708a710e09)) (q (w 0x1be4174832f10fe 0xf42170c03910ea 0x25bc08a885f0eb2 0x120424787d30652) (w 0x13c19782e108f6 0x12da170c2e90072 0x2ada197c5170e0a 0x1c7c4b743bd822a))) (q (q (w 0xf6e2a187f487a3 0xfd21f3c23d15c9 0x130c3b743ef9362 0x81c51b877c882b) (w 0x287420a831b0fa2 0x108e09e8153009e 0x19a434281950739 0x8f4196439d91ce)) (q (w 0x10541ff831b10c2 0x287443f86f90e12 0x108c1ce815110ea 0x1ffc09b876e865b) (w 0xcfc213804f0756 0x1204247813d0686 0x13e0ab81530072 0x239c3408a4f0575)))))) (q (q (q (q (q (w 0x2cc06681a3033e 0x123c3e98329009e 0xe4196847b0902 0x1ada027c2e105d2) (w 0x16c2ef40b38d62 0x10ac588406180c2 0x4de20d89d6819b 0x11d203dc1d700f5)) (q (w 0x12cc45f42e18966 0xc6c20f43299406 0x1e60ab8078865b 0x59a1a1c05f07f5) (w 0x434180439d81c6 0x67c0d18ae9057e 0x15f20d1c1ad0352 0xe1a180c4f909f6))) (q (q (w 0x1b43b94387873e 0x9341f243ab8f1e 0x29e0fc80a687cb 0x287a0fcc95b0ed9) (w 0x6a444b40b18162 0xdfc55f4423833e 0x7e60fc87ee8857 0x2a1a22ac52d15e9)) (q (w 0x7bc3b544798602 0x12a64bb852d0a1e 0x1cba256c83506c1 0x2840bc44b391da) (w 0x13264cf87e0896b 0x160201cc05d0071 0x243c53f43e787ce 0x17451a8a1d13ca)))) (q (q (q (w 0x1740e386088997 0xbd629c82f4899b 0x17ba267c2f7119d 0x19343cd44d189fa) (w 0x13ee16b85e489ab 0x1cba288c8ad1001 0x31a28ec73d038e 0x71c3f840c7835e)) (q (w 0x11442684541907a 0x150e2cc881c88a3 0x5c20c7c18f0f39 0x17422f417180ba) (w 0x138602e84e088bf 0x5ba26ec05d09b9 0x174459416f80ba 0x137e02e84de8abf))) (q (q (w 0x119226dc05d09b5 0x174233446580ba 0x118e02e846288cf 0x22ea230c05d08c1) (w 0x1741f4456180ba 0xfae02e83ea87d3 0x25221f6c05d07d9 0x174496457b80ba)) (q (w 0x169e02e8a1c8b27 0x28622d4c05d1229 0x17451445af80ba 0x170602e887a8b77) (w 0x1c6a2e5c05d0c59 0x17451a45cf80ba 0x174e02e88a88ba3 0x2b422edc05d0bb5))))) (q (q (q (q (w 0x17418845ef80ba 0x182602e8a8a8623 0x29da306c05d1599 0x174385461f80ba) (w 0x18a602e887e8c4b 0x1aca239c05d08e5 0x174363462d80ba 0xdb602e836c8c93)) (q (w 0x2b621b7c05d06dd 0x174529464b80ba 0x194602e8a388c9b 0x29ba329c05d0e31) (w 0x1744cc465980ba 0x198602e89e08cbf 0x1caa218c05d0861 0x174493466580ba))) (q (q (w 0x1ab602e88608cdb 0x240a358c05d142d 0x1740fa46b380ba 0x1b0e02e872083eb) (w 0x29ea362c05d1585 0x1743e846c780ba 0xd1602e83448da3 0x27fa36ec05d11a9)) (q (w 0x17459d46e580ba 0x1c0602e8b008deb 0x110a383c05d1565 0x1740b6444380ba) (w 0x35602e80d482db 0x9d2385c05d1155 0x17451b427580ba 0x13e02e804e8e1b)))) (q (q (q (w 0xba2388c05d153d 0x17456742e980ba 0x14be02e852e8e33 0x119202ec05d1559) (w 0x2c43c4471b8d46 0xd447f40b18eae 0x1dbc192841e8e43 0xc943bd441f8ffe)) (q (w 0x1cb604081708e57 0x23aa3a5c07f02e1 0xbb41f5474d876e 0x2c2c14e88f485db) (w 0x1234341429d94c6 0x237c27047578912 0x1dd64c486628ed7 0x1c0e17587030b85))) (q (q (w 0x4fc49d885902dd 0x1e7e04b83fa8f2b 0x15d23d0c11b1285 0x1aac37084df0796) (w 0x48c54947b18812 0x170c29b88908f67 0x23c1f545378b8e 0xf3e1e784208f6f)) (q (w 0x5ba210c46d0b8d 0x3a42f4446d827e 0x2400781268f8b 0x186c35584e08f93) (w 0x1f6e02e84050fa3 0x10ee21d80c50cf1 0x220233cc1e10469 0x2fc028802103c2))))))) (q (q (q (q (q (q (w 0x5c40b78239046e 0x1f7614588a1120e 0x89653a82250741 0x5623b5c76b12b9) (w 0x19e44dc47df83d6 0xcf43ee833a900b 0x241c2fe47dd8cea 0x1ee415e45fd8cea)) (q (w 0xbdc23b85c7073e 0x22842e547b98936 0x204648785d0900f 0xfaa188c2070621) (w 0x205620284e1124a 0x17aa40fc24f10a9 0x1a7c23148238432 0x20b602788029053))) (q (q (w 0x1d0a146c28d0991 0x1fc0b744c98496 0x211e03b857a9073 0x18a2426c09f13a9) (w 0x1bcc2e7484f8906 0xf2437048558b22 0x143242cc57710af 0x22e21c2c3850736)) (q (w 0xe6e2ed89e9129e 0x27a2430c6a308cd 0x18bc2e84865849a 0x219e34985da8c5f) (w 0x1ab2435c41b0b01 0x1b5c2ed486f8496 0x15441e48a3a90e7 0xfec1db88fa90eb)))) (q (q (q (w 0x138243cc89d07f2 0x7a454a487b880a 0x21f616985c083d3 0xfea43fc3ff0c51) (w 0x20442ec4881813a 0x8e4157823a9107 0x11f423f8682855f 0x222e403816e9113)) (q (w 0x1ab2448c4c30c95 0x1c6c2e9489584b2 0x194a44cc3690e37 0xc6c441489b864a) (w 0x19462cc86509107 0xce4128825509f5 0x103c41042518676 0xd6447942558816))) (q (q (w 0x46c09186a88817 0x1536439854c881f 0x9be0d581a904dd 0x8d21e5c3cb03ed) (w 0x5c44994235849a 0x21ce48388a1046e 0x29421d1c3a30849 0x28540b744258dce)) (q (w 0x3f416182c9062e 0x15ec4f486ad1142 0xc542f246e78b96 0x22a60b58a05061a) (w 0x18244f889d914cd 0x172c2fa82131152 0xb24043808d0427 0xcec19e86e7062e))))) (q (q (q (q (w 0x262219ec3c90cd6 0x1fc0b64425884a 0xcc608883308dcf 0x1e2a132c85104c9) (w 0x139c42a48a98d5a 0x22ae241872290ab 0x49a02cc3d300b1 0x1cda1e9ca43093e)) (q (w 0x1e6a39bc73d1132 0xe941e748ad8e0e 0x15ec42488a8874b 0x1eaa1e7c077012e) (w 0x15ea3d5c94b05ee 0x9cc32c48a981ce 0x1ffa457c0e70572 0x15dc2b8824d0aa2))) (q (q (w 0x113c4a684a28ae3 0x15ea458c5291616 0x20cc0d388b393e6 0x115c331824d1162) (w 0xb040cd823d0256 0x22c6078828703ce 0x22c245bc87f07f5 0x198a458c0f1068a)) (q (w 0x22c441b81a71166 0xd1414381e70336 0x198a078c2df01e2 0x182078c0f1047e) (w 0xbec53240618012 0x4fc37342fb83b6 0x1b9e4578608868b 0x21563ff88550ff9)))) (q (q (q (w 0x422457c48109b9 0x2c42d41098222 0x996449826490b7 0x135a2b2c3010ac9) (w 0x66410644d789fa 0x22c606b8474841b 0x10ea0f4c4f103d1 0xd24066443b8692)) (q (w 0x32627e80c8819b 0x22c2027c5ab009d 0x4543dc40cf819e 0xf3e04f83ce8693) (w 0x1fc125886302dd 0x1ee6114897489fb 0xdf400482b1088d 0x6864b689690342))) (q (q (w 0x592158c3230dd1 0x169a0b2c6291122 0x14da039c62900e6 0x1021e9c00f07a6) (w 0x31a020c13b031a 0x143a063c1d903de 0x2c0a0ecc531160e 0x1f440b741ef859a)) (q (w 0x1e6c047881a888f 0x1f4624787508dd3 0xa2431c36908bd 0x1612458c0b9030e) (w 0x2ccc40d458582ae 0x113442889189167 0x1f4c01c810e9173 0x200420287f48fa7)))))) (q (q (q (q (q (w 0x113622684509177 0x26aa228c9470d59 0x230626e84e10806 0x1764579821d0bc9) (w 0x176619d833903ce 0xc2c02882150419 0xb7c3ce420d861a 0x233c09088c38e8e)) (q (w 0x24ba462c2c10572 0xe4c10d48c98242 0x26c41a18a968437 0x4082434386ee) (w 0x166443a4001800a 0x14b445c8afa800b 0x1fbc4e18842820b 0x92c2c943938ffe))) (q (q (w 0x232e10386d09173 0x20cc40688490fb9 0x1d1a467c8010f86 0x1dba46ac79d090a) (w 0xb4c16f876d0072 0x137c10d84dc91b3 0x19ac355833b0672 0xc6430e861b0c2a)) (q (w 0x185646c87448437 0xb2457c81ff0bc9 0x22426641ff8586 0x3ec13d4089840a) (w 0x7ac0f0850481f7 0x23441eb83a084f7 0xe64451857687af 0x19143f74399872e)))) (q (q (q (w 0x14162408628899b 0xfb230ec2071149 0x7ec54d46458d2a 0x234620386289147) (w 0xf43fe84e71441 0x176c36b884f0ea2 0x1ffc01c8801075a 0xfec1ff841b0072)) (q (w 0xe4473809b07fa 0xd40198292807b 0xe43fb88e7007a 0x4f41398310807b) (w 0xafe08e84b5057e 0x2366400884913f5 0xbdc2e185a506bd 0x12043a8880305e6))) (q (q (w 0x26c4314847b0906 0xbce1ff80390ff6 0x1e2c03f88a90525 0xafe01c87ff057e) (w 0x7d417d82f31091 0xafc0de81d703a6 0xe43ff8731040e 0xafe01c88e70cc6)) (q (w 0xafa179c11d0969 0xf601c87f7007a 0x1ef215fc07f0fb9 0x92c15f45a5810a) (w 0x1d0403f879a857f 0x1fde4a389e88f7b 0x26d215fc2bf0b95 0x114c1b048db85ee))))) (q (q (q (q (w 0x127c09d89290b86 0x44417d89af0f56 0x74c0eb802d05ee 0x9e46d8027006a) (w 0x2be43cd89d91415 0x1f0c2888aff02fa 0x9343b0880d1066 0x288c4f485f30cea)) (q (w 0xe42e985cb0fee 0xb04016c663002e 0x114e39083fa83a7 0x4f4139831b0619) (w 0xf408e82f30572 0x172c2fa80090016 0x18242d287dc85e7 0x1d243a987470d06))) (q (q (w 0x1bc24187b10eb2 0xf242e5847d08fe 0x18a41ff84528b4b 0x1d1c565888888a7) (w 0x1ec43ac87490ea6 0xf2403784830b4a 0x169448f84528b4b 0x2c01e8017066a)) (q (w 0x9c33187d30012 0x2854505445385e6 0x1e6c122823f15fe 0x1d8440688330f86) (w 0x172c33a87070d5a 0x5c01682f308a6 0x1f4c004800b007a 0x198c2e985f3004e)))) (q (q (q (w 0x24005803d03a6 0x2c0a016c0270fa6 0x2c01e81d38582 0xbce2e586750012) (w 0x2652229c6a308c5 0x25d41f345a58056 0xa142e581b50cea 0x1e14004800b007a)) (q (w 0xbec2d282bb00f6 0x1ec52387050a72 0xedc521407b85e6 0xc0403d87b3148e) (w 0x138416080b280f7 0x290c3fd894b1126 0xffc01c87b308f6 0x21ba059c07b0826))) (q (q (w 0x120c39182858636 0x18a420d82bb8fa6 0x2cc01e80270cc6 0x2c004807b07fe) (w 0x12b4208873a804f 0xffc52383b706c2 0x1ecc24b8123127a 0x11ec3148027005a)) (q (w 0x1ee013802d0f66 0x9341ff885d0959 0x11ec24b89e90c52 0x1ecc091837f127a) (w 0xb403d809b004e 0x2ac2059c2c1004e 0xb6016809b0246 0x1ec01680b31295)))))))) (q (q (q (q (q (q (q (w 0x1cc2016c663004e 0xedc1ff84111376 0x11ec01388010c52 0xe43fd87b31486) (w 0x24005802d007a 0x192c2b68882804f 0xe6c314402d94ae 0x7ec29d407b849a)) (q (w 0x16c417740b38752 0x1ad20fdc2d705ba 0x1942177c117023a 0xf2435584db0ad2) (w 0xa2c19185ea85e7 0x1d9c3bb85690baa 0xa2c41142fb83d6 0x1672180c5d50aea))) (q (q (w 0x15442ae87d5050e 0x26ac4d182fb0602 0x19342d981eb0a46 0x16643b887670eee) (w 0x1c2437c86e10976 0xbee2e786f30792 0xea601c82c70ed9 0x2aec180876f0aba)) (q (w 0x122c26c89ab03f6 0x1b8437c870905f6 0x1dc43b387770792 0x1dba0fdc4bb0b32) (w 0x1ddc18d83230752 0x16bc3c042fb8ece 0x265c29a82a88603 0x17ac01c82890eda)))) (q (q (q (w 0x199419382190ede 0x1bcc56981bb10ea 0x14942e585cf0caa 0xf2437c85b511ee) (w 0x268c41086b90d32 0x120424584d91356 0x12ec25f81fb0602 0x16643b887670eee)) (q (w 0xa242ce41fb8f02 0x16d447b85250faa 0x19f417d855d0b32 0x1944379855b0d06) (w 0x1d9c3bb85cf0ca6 0x1be42cc80d50ee2 0x1e04243848b0792 0xbcc151428983f6))) (q (q (w 0x16640fd82890792 0x18b43cd41fb8f02 0x3446b81f08513 0x1abc0188ab0801b) (w 0xd82018c96912da 0x19b447342a3935e 0x92415142f38d52 0x1624239424986fa)) (q (w 0x176c36b85510a92 0x2c0a151c31b10ea 0x172c33a82fb8586 0x73420686828603) (w 0xc061808883078e 0xf1c15183951505 0xcdc33285730592 0x172c33a85db129e))))) (q (q (q (q (w 0x220c18d88750882 0x1ac3e943a98aa2 0x161c425845f103a 0xf9e35186950a8a) (w 0x179c1f5801b08c9 0x288406283b3085a 0x146c41f83e70b2a 0x1f1c3418391072e)) (q (w 0x1a8c34a8837101e 0x1bc42ed86d70ba6 0x21d422085670ba2 0x82c2a888830636) (w 0x56200dc69d0d1e 0x6c1a88ab909ce 0x220c2ed86d70ade 0x94c0d38551039a))) (q (q (w 0x6e41b82570f8e 0x13a400d83010c59 0xea4151827d1242 0x17d441b880f0f8e) (w 0xc6c43a84410b96 0xbec42185511106 0xeca00dc5cb0cea 0x1a3c25f89ab01ca)) (q (w 0x15b44e8836e818b 0x2bfc50a41598ad6 0xa8e2f085f884a7 0x158a17dc0ef00b9) (w 0x2c2c52a85c3019e 0x91416d89e8819f 0x1d5c1e680ae8603 0x181432586290262)))) (q (q (q (w 0x123c3b540af8ba6 0x1014448413185be 0xae617b82b886a3 0x1c64202845d07d5) (w 0x894296838486df 0xf363e287568753 0xc9c43a828f1445 0xfc428641cd839a)) (q (w 0x1382147c3a10a5a 0x16a446e84bb04aa 0x956572831b0ce6 0x22d2193c0390f99) (w 0xd641a143e79092 0xc6c5528b028687 0x204176872c885b 0x24e4117830a89b3))) (q (q (w 0x81c35844db84fa 0x1f92291c27d0a37 0x2072292c72f0102 0xd12040c7430102) (w 0x1db439787ef040e 0x13a425443458cc6 0x11d229dc0390a6b 0x180c15645458bee)) (q (w 0x158e135886a8abb 0x15a640085110d59 0x7da2b5c08f1115 0xb0c10641f7843a) (w 0x8aa106c1e704fa 0x171a2b6c3bb098a 0x1bbc3ce43af875e 0x45424d85448adf)))))) (q (q (q (q (q (w 0x45617b8623099e 0x1e920d7c1af12bd 0x9f44f844cf8c32 0x176c27389ca8a8b) (w 0x162648385ca8ae7 0x1dea070c0e102cd 0x15d22cec77d0c92 0x1afa2d2c79b110a)) (q (w 0x16a63cb8799126e 0x133228cc5190fb1 0x103405e45b184fa 0x1f8413e8854817b) (w 0x1ffc58a87e08bef 0x1c643f245f98ffa 0x193613e83108c07 0x2d2234cc47b0e19))) (q (q (w 0x1c643f8469d86ae 0x1a6634c876c8d5f 0x1aaa35cc4c31135 0x1a842e746ef8792) (w 0x1fcc14685ae8e0b 0x89c058472188f6 0x2c34185472d81ce 0x1d2630e883e8e77)) (q (w 0x1e2c362c07f0d89 0x197e32f87310ffa 0xb342da866f0671 0xaa44e082a68ea7) (w 0x23ac0c484a2854f 0x19b42b987e10fda 0xd5c3f789790aa2 0xedc34c87cb06ba)))) (q (q (q (w 0x12a447584a08947 0x5443d247598826 0x1e14234856d096e 0xfbc52384e90eb2) (w 0xd7426383b70826 0x11a634c87eb06ae 0x1fcc56487c10b65 0x21a423d87eb1486)) (q (w 0x25e435947598b9e 0x1fb43ac8ae1075a 0x2ad2234c4690fde 0x21a408547678d9a) (w 0x173c31483c70976 0x12a43f98ac90b4e 0x11ec3f187e909fe 0x11a2085c4e90fe2))) (q (q (w 0x11ec3f8810b10fe 0x1dae23d887e88d3 0x161c505830710e9 0x5f4510854b0f12) (w 0x1e940a884b7075a 0x154427f89590c4a 0x174c35185f30ed6 0x1cbc2e886d30fde)) (q (w 0x103441086770822 0x1fa431483c70976 0x1d3c521810f0fc6 0xd84222856d093e) (w 0x169c25c86990fd6 0xeca2c3c3df08f6 0x13342b985470416 0x15442c385478fda))))) (q (q (q (q (w 0x1a2c2e886d30fde 0xf1c25d840d1042 0xf7c23d86290b4e 0x1fba2c3c7e30fd2) (w 0x1a2c2a885478a8e 0x116423c88210fe2 0x1f8c3f483590716 0xd6627487ef0fca)) (q (w 0xd642c384690f95 0x18a41e3876b0fca 0x169c25d85d10da6 0x1334295435988f6) (w 0x1fa41c5c7ed06d2 0x101408785cf0d82 0x11e623d86290806 0x9ac16089e90fc1))) (q (q (w 0x11e41d08529047a 0x16ac3b58361089e 0x10143f887eb1486 0x19f436684070e5e) (w 0x1f8c3f483590806 0x18a42d383c70976 0xc04271444f88f6 0x8f43e587e10676)) (q (w 0x1e8c3f483a1158e 0xe2c1e4866b0fc6 0x19f4366844f074e 0x101c20187f10e5e) (w 0x1fa425d8359080a 0x169c1e3876b0fc6 0x173c360847b0c52 0x1d3c521810f0b56)))) (q (q (q (w 0xdb21acc7eb093e 0x1c721c5c4290882 0x16442d982870562 0x13341c58ac90b5e) (w 0xf1c3f187a30fda 0x21a423d86290b4e 0x174448785cf0de6 0xb8a143c7ef0fe6)) (q (w 0x2ad400284e30516 0x7ac33e865b0d9a 0x2b242d785b3072a 0x1f8c3d187e90976) (w 0x7ae3f983c708f6 0x1fa44d18ac90ecd 0x1292171c7f30fc6 0x13a456a81eb0256))) (q (q (w 0x2b242d985170fde 0x18a42d387e509fe 0x1fcc2e7886908f6 0x1d643f8438b86b2) (w 0x1c840c5872f0822 0x1dac34c87eb092a 0xe9e23d862906b2 0x1cbc203838b050d)) (q (w 0xe9c08784a5030e 0xd6423d86290d32 0x4ac27381ea850f 0xd5434d8ad30d3a) (w 0x1fcc43485b3072a 0x1f8c1df87e90c52 0x169c25d85cf0de6 0x128422b847b1592))))))) (q (q (q (q (q (w 0x180a0f5c7ef050e 0x18a41ff82870946 0x42c266435988f6 0xf843f6438b86b2) (w 0x7ac2d587ef0216 0x1b4c2e786f30d82 0x268c366838b0ba2 0x1f9420183550d36)) (q (w 0x18a43e5835908d2 0x11ec2d384bb0fd2 0x42e3f18287077e 0x7ae28b8a8d14b5) (w 0x1c42143c6af0fc9 0xb3419c435585be 0xe2e43085d286b3 0xe9e551845506b5))) (q (q (w 0x27d21f0c31b1401 0x15442b944299022 0x12c40b188928883 0x58e0dc81b70366) (w 0x6e40d986ad0961 0x20d4331824d036e 0x6cc258831b02c6 0x234a0b1c1b70372)) (q (w 0x6243bc444f85ee 0x26b416986b90eb6 0x58c01c87eb0582 0x16444d1898a88d3) (w 0x110427386eb0406 0x1ed427688310aa2 0xf24370827d1012 0x4c0e185cf0de6)))) (q (q (q (w 0x13dc27c81bd0a1e 0x1fac0dc81b3036e 0x179a23cc1630072 0x82c2ca81a70182) (w 0x110427385a10646 0x1ed427680d50852 0xe43f5827d1012 0x20c42e786f302c6)) (q (w 0x143c00981c308f2 0x8427b84f9037a 0x1fac234899b1272 0x6cc01c85cb0caa) (w 0x3560b181b9036e 0x2b9c009861d1061 0x20d4449823d0cc6 0x13dc2e5890701aa))) (q (q (w 0x58c01c87eb09f2 0x4e0dc81b70366 0x1c9a06ac24f0d89 0x1dc0f1878b131a) (w 0x2bc289887282c7 0xf3c180888505aa 0x10bc1f787110b96 0x1e0c3c6879300ee)) (q (w 0x1e2c393824b00be 0x11bc46480130072 0x344331868101ce 0x70417240af8056) (w 0x85c24c828b0472 0x4ac2ed87110d5a 0x13c057812702c6 0x1e4c15080770f2e))))) (q (q (q (w 0x198c125802b0f06 0xe43c5872701a2 0x85c0f08670815f 0x8e423f802506e6) (w 0xa2c2318467046e 0x1c4435686a10932 0x109c12585cf0bb6 0x1e2c39387830f26)) (q (w 0x39c3c884ff0072 0x129a0b1c66300ee 0x2b540de879b0a2e 0x1e7427489690e2a) (w 0x23ac1ff88c90262 0xac0b1868100be 0xe43c5824b015e 0xf7c06886630e4e))) (q (q (w 0x9c46a40af80ee 0xfda098c6810212 0x145c14441638776 0x106c44e84490b8a) (w 0x11ec1b1879f07fe 0x173c350846308ce 0x4c3c884270f32 0xd741e989528367)) (q (w 0x58c06884370026 0x173c350846706c6 0x1e7417b81b3015e 0x1e4421380e7009e) (w 0xb1c1090222 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10256632915856673923083),(2,66528037658684),(3,14794586003383372562438),(6,75264524642111064458494120),(8,1026919682631073931),(9,229),(10,657604719695413264),(12,1188999232510689289),(13,1116958685869383735),(19,136903090692231),(20,109412682498185),(22,7584055361),(24,69823878815974173573562536),(28,1581239),(30,7896138809285666750528),(31,9150512881256066572303),(32,4381495708741934918596408827347078),(35,3689646079807389425693),(38,16616688715104353277841031299877453839),(39,126456119214201),(42,1040455772629557383),(44,111611974221965),(46,1288072927291629590),(48,1035945575932190859),(50,172627016982570),(53,9150666051479267893455),(54,172626681258013),(55,1080981568514555993),(57,113260167823448),(58,7600878300365559554063),(60,113810125013131),(61,544997682688041007),(62,1044962121035997319),(64,9150512881256066441231),(68,463914196019830795),(72,72846267097939996992471174),(73,1582191371073917348503010435743750),(82,824246153117777944),(83,127008761110697),(87,522473265241815515808834641950),(88,963870386419859479),(89,136355549880457),(90,616566986052650306674447999178),(91,12322888959833724805134),(94,2292159898610926715681485860773922),(98,1010265461993558868617832448010),(99,1085494516004479110),(100,9187559539076260069576),(101,1080949682140225564),(102,247614305056154502556540813318),(103,75264524574549923490881704),(106,4169428061659701960721),(108,1121523862846480534),(109,117657945587801),(110,616564265231091863081573466134),(111,1085481323207401670),(112,66498779238556251163148428),(114,193522167308361),(120,56829182271844811085889124122568630290),(125,1396163716931960851),(130,9187564043226448634056),(131,118477903405421912725274630),(132,824242854582894622),(133,14564114486),(135,14362787926),(137,828762947421692051),(138,136903627563161),(152,4198911921768415676027224652963870),(154,175926222979101),(155,132505043869835),(156,927828394320977935),(172,2454458798287142421108902867566626),(176,203426094538802),(177,4665484110955173101229332837359646),(178,117658214400080),(182,1771099123350428139534),(183,157232243359758),(184,157232243326990),(185,132502963167313),(186,277331515939597768003812868140),(187,43433863667734),(199,1116979579476443186),(202,80273610948643),(207,91819019944070),(208,69823878815974173909311670),(209,74960485190077466081837190),(210,124804368777350),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(215,132503567728809),(216,1080949682140323921),(221,194620672491619),(229,132506654875817),(230,1012669108237898805615666724898),(231,10847144907794660253702),(232,10847144912192706764806),(233,21476352065),(236,1085497268072366249),(237,126455112851590),(238,126456052375686),(241,932325396946477086),(244,277330306866150144393750085666),(245,911199133143313345303431209014),(247,175929981149239),(248,1121528813870399654),(249,1360173952105955342),(250,26391433527334),(251,277331515939561726011110653986),(252,11585375019187311075354),(253,136349911752732),(255,7870322672226120318008302663680034),(262,6368939089060496851080344542519342),(263,1035928529676681359),(264,1080992019110232232),(265,136123914217833421882641177194013288120326),(269,710607809089796826395838750746),(272,1121528813870096557),(273,4169360520861243007007),(274,1121528813870252205),(275,1040450275608486038),(277,990907380299702411),(278,175926222905361),(282,11142342363015744405542),(289,8855432564711244300430),(292,69823399137573463825432678),(296,960738189015586725194300145681),(297,435578046347548524027308050943421544865798),(298,117269494247786827311611921),(301,2271877479334687806636249575604240),(303,12987624833859280044119),(305,1630361895557480459),(306,132505983983792),(307,67797402372312751034098613982509678602),(308,1121528812259319953),(311,8855301943825617993862),(312,12322888959833657188366),(314,66527433523256),(315,927828395126538267),(317,1612345298024603689),(319,118207567044679),(321,8117513263266808783002),(322,4362461201),(323,1080977172481114166),(324,8855148782952561377310),(326,1116998272919207993),(327,75264524642109966758838415),(329,100616455241874),(330,117112015798416),(331,13577348635934461386769),(333,827016490278240978391219429393),(334,1121528813870317779),(335,8486430102296889712670),(337,9777071615334374522886),(339,767611684168065468537604784168),(343,11142914363599129722894),(344,208914994782253),(345,990911229328965786),(346,824250001340702771),(348,1121496924475826326),(349,7895891089861858828335),(351,30225580753343275612758033),(355,123617129618052973334986786),(364,8412692695292820635663),(368,118761685475478),(369,7626800084242770950576950026502198),(372,136355549855927),(374,100953275899579284265820174),(375,6752224489090489335836),(376,9150548929847785488473),(377,8855301926782650859567),(378,1121528812863414441),(380,1121523865060548665),(381,10551893424772149927961),(383,9187577545776375971992),(384,35737282355225),(392,58827227914266),(393,206716307046456),(400,117269494126181939113377821),(403,12281446446),(404,7932924202246808387719),(405,716157013214765195),(406,1414189111228907567),(407,8892321550908706209897),(408,824242854582894678),(411,175926222979120),(414,247611886577276425851256455199),(415,945861484931391577),(416,116010759012502),(417,8892357582454437519499),(418,6715317483540608057375),(420,9187559539076192723097),(424,7583948829),(426,544971292194054161),(428,1441218405574606903),(429,136905372664009),(431,1035929081647366312),(434,47834058006550),(435,1441218405574451217),(437,75264192600716640591208646),(438,7785431122),(439,12322933995829930942478),(440,8523422700980246069390),(442,12027736550504451858438),(449,15503319175),(450,8560329705974331482318),(451,1049465170840576134),(453,47834259308566),(457,11807033205447031865392),(460,34155438284886500071055374),(461,4464621021529241034800),(462,4462655056206179551408873255616652),(464,1121528813870252208),(465,1080983221607956624),(466,1080992017700995275),(467,9187564043226314358990),(468,75264524642109967228846253),(469,11585483106684724953138),(471,108208048306936699987476518),(473,1486230763086635018),(474,1486246156249423882),(476,1085481323408703627),(478,972895729294188615),(484,413),(485,277331515939638287204440408098),(486,16617155269953007911884985071055224838),(488,1035943925054095494),(490,995410430440046736),(491,1121528813870227632),(493,8486466157489234174016),(496,12886179901),(498,508963937866752047),(499,91282754682830183748460558),(500,1504246261309063182),(501,1504246261309030414),(502,1504245711217672206),(503,8892357580805170086086),(505,1080950782457413659),(517,136904768684233),(519,8855405529915917942896),(522,105563586011200),(523,1540278906014392339),(526,1085492868750647441),(527,11585420055184255893551),(528,9187523502031762817175),(529,74962256293718157952106630),(530,4169450592853186543663),(533,972895730904850567),(534,14020966784803711713345),(536,58827899027503),(541,2028471242300489109506482273075206),(543,208914457788445),(544,62129588461610),(545,4026982426),(547,396360749754302478),(550,9187559539076595622088),(551,1121523864993980569),(552,131951059542076),(553,1932092624492707862),(554,75264524642109967430238414),(556,1121523315976560841),(559,1540279456911474758),(560,12617969311018801217558),(561,1540279456911474710),(562,1540279456911376406),(563,1540278906820018198),(566,157232243384334),(569,4362485802),(584,2434136767347830231678982132613144),(586,1026940026482163865),(588,3481903),(590,7600923336362504347663),(596,1121528813870399670),(598,1080980472493310064),(601,55011437963724442934190134),(602,932332544376094855),(610,125359158263965),(612,9150233644881339097135),(613,544986136809275423),(614,126456051818550),(615,7932816104309470052406),(616,9187577558973267247304),(617,1012721393541574235948121702410),(618,131951999426590),(619,136904768725208),(620,827030392408698227366784393233),(621,94912114091320857795633199),(622,23623073880),(623,23623073872),(624,23623041104),(626,1630427866859126826),(628,227),(629,1288077325875011610),(637,960678044181140015910979174434),(638,2398346971400487780369),(640,8412692696942356586638),(642,8120885328),(648,1080969474155085885),(652,13208413754460539248678),(653,264949393987779687757891518495),(654,8486322008206566809616),(656,127008761258150),(657,32342455320773887464325151),(658,7600878292668978028559),(659,13282160193960348811304),(663,544997683224911928),(666,136905372786870),(667,75264524628593670587252920),(669,136905372786881),(670,1117020816129196200),(671,16108069036),(672,8855473083357954695207),(673,136353267228750),(674,3758546966),(675,896368333309055514351317385270),(678,58830449360938),(686,93697617778333783217717263),(687,193521630511121),(688,15200662114419358572592),(689,1085497266461483153),(690,132506722214096),(692,1080969474155085872),(693,43433863667738),(694,8412661167346179874955),(695,1116979579207753758),(696,13577668391508072071215),(697,59380809392170),(701,2080555022),(706,864778550032515136),(708,303),(713,4362469405),(718,1035913680900112412),(719,131955220938833),(721,208915330334773),(722,111230030553349177867632670),(723,753752),(724,13356478624148677320734),(726,1288077325875011598),(728,126456051818547),(733,157232243384342),(734,968374535870177414),(736,66528238829624),(740,1121523865061097589),(741,432),(743,420),(744,416),(745,428),(748,960756330244685100812065013794),(749,424),(750,14351864145614343323654),(751,8486466158039661658246),(752,14499438098204019736582),(753,14647012050793696149510),(754,14315123789751604543522),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,1116978479696125980),(759,8296332496021207130562548075782162),(760,5030574912670027676660826580869258),(761,3514655),(762,3547451),(763,1035933479626244160),(764,108207347222574408523055151),(765,2203913),(766,130872972157190267312922638),(767,3350797),(768,1040449725315334291),(770,3514641),(771,3547409),(772,2080587798),(773,3318039),(774,1504253408134668358),(775,3547417),(776,127005875232903),(777,3318043),(778,702645112874147868),(779,9187564043776405471408),(780,7932924197847889428614),(781,3383583),(782,11142315362309238030383),(783,827009236169709322316370542671),(785,1121530462063755417),(787,2028399433919380983149711151349784),(788,720976),(789,14499591248083033849922),(790,62129588469840),(791,7785300018),(792,138851822372180542020913183647253517320198),(795,3350823),(796,1040450275608092807),(797,2398346971951317467150),(798,7932924197847889485967),(799,62265546468405657786728582),(800,13208332681419566997542),(802,1932087675817869326),(804,58830784872486),(805,753744),(806,58827563458586),(807,1035928531555762310),(808,8121057372),(809,8120926268),(810,3547447),(812,4026941466),(814,3383611),(815,569510452340436140816687562799),(816,62129588420650),(817,46),(818,62129588273200),(819,193521630543951),(820,80273610948675),(822,7583834159),(823,3088705),(826,3547457),(828,11142090152090762821673),(829,231453774987314),(831,80273610948709),(832,711649014735487006),(833,15052993570294320398402),(834,1035908187906162790),(836,2069018727022511956627962493747206),(840,3383631),(841,3481935),(842,3514703),(847,3383639),(848,3449175),(849,3514711),(851,12415672380),(852,1080944184179867760),(854,4362567728),(856,247607957162466750291968802847),(857,58830784905258),(858,702641815480746012),(860,991261),(862,98416425255046),(863,1630362445917470767),(864,3449191),(865,9150404802557900193822),(867,927847086958313494),(868,297137347494770285183347638311),(869,1080977172481056822),(872,4026875930),(873,3416427),(874,1117024664621293736),(875,3481963),(876,136349643120727),(877,1085494518957662409),(878,2398346971400487747601),(879,1116972981198831736),(881,136353804386393),(882,43432789852177),(883,828762940776898586),(884,8855364983772758269967),(885,1657386792527913033),(887,353),(888,3416435),(889,3449203),(890,12987624833859011608668),(891,80273610948714),(893,91819892498566),(894,66526359593016),(895,396364600662482975),(896,1072082975572320985181528924174),(897,1121515066753458342),(898,343),(899,62126769537071),(901,1734183115005848895502),(902,720925),(904,35737886384145),(907,3383667),(908,7584022607),(909,48384350666774),(910,2454431560583041301546289728946210),(911,126457998663827),(917,126454307012669),(918,69823436008529866393845783),(921,101167352152230),(923,69521130482871455388450832),(925,1414266630489735218),(932,747790745615228557737144483887),(933,1288055334031769617),(934,1040449725382910157),(937,4464634540573453680695),(939,15052993573043099418649),(948,4169450593402942357552),(954,175929444278332),(963,8117531279314249793682),(970,292760366138761230),(976,972895731307700371),(978,819735405792378934),(980,126456722907200),(983,927821796849270862),(985,972895730905047175),(987,12322785372643577421855),(988,15906472125),(990,8855148803294063091727),(996,963857191877664907),(999,279807395206457740615961870370),(1000,864774699459747904),(1001,1753174),(1003,2089335797133173826439968242941962),(1004,1612347497450889254),(1005,4169360520859430936598),(1006,8782530966338704686193726175043598),(1007,297137347494716231541116469282),(1011,1360184397399375886),(1026,411078048925822023393198867443441444667426),(1027,287),(1034,508955141706661902),(1039,11142342353119804121105),(1040,14315123807345938333762),(1044,1860035030454779926),(1046,9150620994039631102016),(1052,1288055334031802385),(1059,9596821526),(1060,1080969473349263407),(1062,114363102126219),(1063,5839126553),(1064,125359158403281),(1065,113813011112078),(1066,1035933475196633138),(1067,369),(1068,62129386946608),(1069,1035946125621125267),(1071,1117019161626460249),(1073,12618036865563303231567),(1074,62126769504303),(1075,335),(1076,3449209),(1077,1085497266461343889),(1078,3383599),(1080,396360199998488593),(1082,63779258589244),(1083,3088695),(1084,8523422699330978586766),(1085,193521630511183),(1086,544999332492271641),(1088,936862535235395729),(1090,1080950781651853342),(1091,3481959),(1092,15052993573043837698114),(1094,100615380738099),(1095,508965587939614780),(1096,655389),(1098,62126769537041),(1099,9150666051479267508390),(1100,463919145969901590),(1101,8120926237),(1102,1026937277300465809),(1103,8412670174545636294795),(1104,3547423),(1105,128102769434758),(1106,11142297321521979711530),(1107,101167352037523),(1108,10133692430),(1109,684626314170916880),(1110,8855148759859864133662),(1111,193522167414871),(1112,515043206896254627164032450700),(1113,8855473096552094556231),(1114,1360145914559586318),(1115,113812742193240),(1116,35737282256913),(1117,1080977173152145472),(1118,7637848342013284106256),(1119,968374535870169230),(1120,15054128486197316149314),(1121,9150296712868308394014),(1122,74961333740315296645193758),(1123,824246153319178382),(1125,58827899002906),(1126,1288059732078305294),(1127,1072128616654514500039738646542),(1128,5906227217),(1132,911196411547415061556288290863),(1134,3514721),(1136,3449143),(1138,3416379),(1139,864771402066083904),(1140,594245071879327059109264850984),(1141,1040449725382910154),(1143,2398346971951317434382),(1144,1396217593001721878),(1145,136904768684244),(1146,16443400372),(1150,1012654900665982928595003260938),(1152,3088727),(1155,3547439),(1156,170427993604118),(1157,1117010367546597430),(1158,2892119),(1159,3416445),(1160,614054529363309102598229131288),(1165,1040449725315760270),(1169,9150301218122102784120),(1177,8855148803289835233310),(1178,1040455772025569414),(1179,86868331618334),(1180,170428060852262),(1192,1040445877024710791),(1193,131955691233424),(1194,1040455773166289031),(1198,1441187618644942865),(1200,208915330203708),(1202,864792845160382608),(1204,1040455773166624934),(1206,8523413693780991590534),(1207,1035928529676681350),(1209,8486430115490425069607),(1212,100059182391339),(1214,1085495067438088337),(1215,136350046003230),(1217,132506990542897),(1218,1360145914492403726),(1219,3367548648892260790728930442054176270729756678),(1223,136901546647641),(1225,11142869348493644128270),(1227,203417771982898),(1229,170428060852246),(1230,35737886449686),(1233,1824012830908153922),(1234,1085473625417785500),(1236,1441218405574606873),(1237,1837523629790265410),(1240,1085492868750647503),(1243,13872496542762075299913),(1246,1121528813870399686),(1247,8412584596254762442891),(1251,1666391792087965746),(1252,114363102445583),(1255,203416228479031),(1260,14351864145615215878150),(1262,134704537428114),(1266,35738154893343),(1268,4362534960),(1272,30790016974870),(1273,122406174417886809864421391),(1274,1711429987989159996),(1276,108207753123015370616922210),(1282,117570471175457090184601610),(1283,1085481322602963049),(1284,819734300642762767),(1287,11437526291494759424041),(1289,6288294709540321106910483858055195),(1293,1360184397399408654),(1297,4362567736),(1299,132505110650929),(1301,1040449725517127830),(1303,532536),(1304,1657386792527921231),(1310,66498853124626031253307535),(1312,16616688747293212372292601788047179791),(1313,1121521666105204940),(1314,9187577554574280941721),(1315,114363102478471),(1318,8486475169637500305608),(1322,1035929081647349928),(1323,532528),(1326,1121523315976364201),(1329,1121530463808970968),(1333,11437373169657520209951),(1334,116009685147786),(1337,1040450275608510671),(1342,15503769766),(1348,864795044183605392),(1352,203426093613138),(1355,1085485721589465289),(1360,864774697312247872),(1367,14462706768234112671750),(1368,8412683685340961161351),(1370,931039717331005828323848421448),(1372,1630361895557636173),(1379,1085495067505336465),(1381,15089733908563597942790),(1385,13652112894997371207764),(1386,1044962122311327951),(1387,11585672257869074858031),(1390,203417436438547),(1393,96723215973965195295293487),(1394,21475369008),(1396,828762946549137542),(1397,1121523315238314134),(1398,15052993575241854238749),(1400,175929981149237),(1404,117269494144196338226946082),(1406,206716307021912),(1407,175926222954521),(1409,21475369016),(1410,122105197422654854925770786),(1412,9187523510829668040857),(1413,1121528813870317752),(1414,16643981355),(1418,13208350699117684908079),(1421,136347495292971),(1426,131948911910955),(1439,136349911810141),(1440,113260167405646),(1441,131951865233501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394391 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f24098870508c5 0x34421380e702c6 0x24042dc41638f22 0x1e74461851708c6) (w 0x49c098802700fa 0x34421380e70f92 0x58c3c880390f16 0xff40f180ae8263)) (q (w 0x173c350846706c6 0x34421380e70776 0x42609881090f22 0x227c1f74131885e) (w 0x1a020b1c0130686 0x34423587b30776 0x2bc1fe41b38212 0x2be084846f0366))) (q (q (w 0x6de04b889d07ed 0x1a0409881b3015e 0x42423587b308de 0x22a4057c01301a2) (w 0x1fc2bd410980ee 0x42608483fc8263 0x42409883bb0029 0x344057846b0f66)) (q (w 0x103a0d9c66301ce 0xfec20d866310ca 0x1ecc01c88e70582 0x39c42380d108d6) (w 0x4241dd81b3015e 0x4261dd81088367 0x11ac3d981b315d2 0x1b8c23141b381a2)))) (q (q (q (w 0x9c3e985cf0d42 0x34421380e7024e 0x84452241278366 0x106c20c82f10892) (w 0x541fd8463113a 0x173c15f80770d42 0x6a401e84270af6 0x6ac33481950cfe)) (q (w 0xb620cac013035a 0x198c0ca857b088a 0x39c09381110662 0x4c0d980af01a2) (w 0x6da057ca6d14fa 0x42405741118026 0x39c1c587d2815f 0x2bc2378363084e))) (q (q (w 0xcc25783fc815f 0x2bc06881290056 0x1cf458a873e8067 0x141440141098e5e) (w 0x4a64a98436824f 0x1c9c3cd84110511 0x139c4e741958f32 0xac37b87a50d0a)) (q (w 0x3720d6c0d1084e 0x6b41fe40dd8a2e 0x29b44b485cf0de6 0xcc23784e9015e) (w 0x71c06e879c835b 0x1e5c14b885909ce 0x1c9c3cd88851266 0x1d0a06ec7890f32))))) (q (q (q (q (w 0x146428b836d0b92 0x35439f810909ce 0x3560e385cf0d82 0x3520d9c7bd02e1) (w 0x172c32a81c711e2 0x4c6098873c81ab 0x4c406a8a090af5 0x1b842f980dd0366)) (q (w 0x198c4b683c90ba6 0xfbc0d680090222 0x11ac057842701ce 0xcc274842f08de) (w 0x19ea019c4af0026 0x1a1427385cf04fa 0x1f4a057c7a50dee 0x59206ac0330242))) (q (q (w 0x4340be812107fe 0x48406881290066 0x213c05240dd8066 0x1182088c0d50066) (w 0x2132094c4e1121a 0x162098c03301ba 0xfe401480b902fa 0x104400a809d07f6)) (q (w 0x6a4354826f0222 0x34406e81310356 0xcc08e810d0072 0x16616082b68053) (w 0x540af817d05dd 0x137419c895d0266 0x1a7c33a860f0d56 0x39c1b184610d4a)))) (q (q (q (w 0x3542418663084e 0x48401e86bd00b2 0xcc08e8a6d014a 0x1c4400a40dd81a2) (w 0x16433180dd1102 0x29b4090803d0d7a 0x3760688033023a 0x5435b867512b9)) (q (w 0x3741ff841b09c2 0x1af4331848300b2 0x34453680a5007a 0x3540198121023a) (w 0xaec27040598052 0x213437780a907fe 0x138441486aa814b 0x109c1ff841b1156))) (q (q (w 0x35408680e7109a 0xa601980590052 0x16408680a50cc5 0xa601480330242) (w 0xff41ff83630251 0x1d4424183bb07f2 0x39c02c809f0052 0xcc0868039084e)) (q (w 0xac49a402981aa 0xe2a02cc02907fa 0x109c073805906c6 0x12bc014810f09d2) (w 0x16408f896c80b3 0x16627480290066 0xd8c2378467021d 0x2ba052c42701ce)))))) (q (q (q (q (q (w 0x2941fe802b013e 0x109c02c85d30d46 0x12bc014803301a2 0xae00989be8053) (w 0xce2a0822f103d 0x125202cc01306c1 0x4c00840a58026 0x2be0098a428023)) (q (w 0x1312068c01310a1 0x4c55840d58026 0x446009837081bb 0x26c208fc0130a01) (w 0x4c1f741298026 0x4ce009841c8263 0x22720afc0130a6d 0x4c0d041a98026))) (q (q (w 0x6ae00988788343 0xc2082c0130209 0x4c00640318026 0x4e009856c801b) (w 0x10c42ee831d0641 0x193413e81430282 0x19a0a0c1bf038a 0x17cc055816f02b6)) (q (w 0x17fc2e980678c0a 0x13cc2aa85530d06 0x93c1cc843d0aea 0x2fc15180188287) (w 0x5bc05681970042 0x181c380823902e2 0x50c37689071142 0x1bbc127855f09be)))) (q (q (q (w 0x190c30280aa8287 0x8240b6881f0092 0x17ec01d4049849e 0x87c0f6812d00ce) (w 0x157c26f85750aee 0x1b8405580ad02e2 0x21b430285f311ba 0x19a01dc24f0c86)) (q (w 0x137c09680190bf6 0x17cc46e81710abe 0x8042e98605015a 0xd3401d8239103e) (w 0x93c0a1834f0006 0x27a2001c0770092 0x81c2a64019854a 0xee1a583470cc6))) (q (q (w 0x1265398029044d 0xc6c581820d15c9 0x12406888ea80cf 0xee01d880a8157) (w 0x2b601d80e911f9 0x1a22096c7a90a99 0x2fc011839100a6 0x88c3ed8815088e)) (q (w 0x8e01d8405011e 0x169a04cc09902f1 0x1bfc0874143891e 0x18020adc36306fa) (w 0x5f431f411b8236 0x45c0a5800f0016 0x643f487dc82db 0x5dc0478239032e))))) (q (q (q (q (w 0xec2ed84990b96 0x140c1c785b28033 0xd0425b41ad8a3e 0x13c427785028367) (w 0x67432087ba836f 0x120c27041b9832e 0x2aba0e1c4070383 0xfa41f685e10806)) (q (w 0x174c2bd869501fa 0x25c1d141c58076 0x78e1fe83f508e2 0x7b6024849b00d5) (w 0x288a100c8670f6d 0x11b2104c8010a22 0x15a436885f30462 0x14443bf879b0ba6))) (q (q (w 0x79c026846c8417 0x15a42f98279042a 0x182432c86d10412 0x1e6c41987c30ba6) (w 0x13601d85110efe 0x55409e80bb0072 0xc9432c420d82a2 0x5443bf813d04fa)) (q (w 0x18a2106c20d0fe2 0x1372108c71b07c6 0xfcc026421780de 0x261452081f4809b) (w 0x87e01d85db0932 0x87c03b88c70f35 0x20cc3e180bb130a 0x8342ed84991082)))) (q (q (q (w 0xe4400847304f2 0x6f40e982b68447 0x200423982730446 0x19ac3318b250072) (w 0x146c3cd41d38792 0x88e01d88330f86 0x89e239817f1001 0x1dfc0a0855d1309)) (q (w 0x1fc413e8223044e 0x173c24c88e103a6 0x1f0c3318b250bb6 0xec10688411066) (w 0xb2c077899c8283 0x8361f9860883a7 0x1a111c03b0bc5 0xec2f340078076))) (q (q (w 0x8e601d85e8844f 0x2082127c03b09a5 0xec341426f8076 0xa8e01d862a852f) (w 0x1782152c03b0bb9 0xec2f742bb8076 0xb9601d87ce85b3 0x1f5a177c03b1595)) (q (w 0xec38e42f18076 0x5d601d8174863b 0x261a190c03b1345 0xec4d543318076) (w 0x11e01d80468687 0x1ac2133c03b04cd 0xec4f943478076 0xd3601d8a048697))))))) (q (q (q (q (q (q (w 0x2bb21a7c03b13b1 0xec3ee43618076 0xdce01d875686e3 0xcf2109c03b0425) (w 0xec248433d8076 0xe6601d88888723 0x2f2049c03b0125 0xec46040bd8076)) (q (w 0x86e01d821a8747 0x94a15fc03b057d 0xec06242538076 0x56601d8158818b) (w 0x9521e7c03b0a45 0xec1e642558076 0xee01d851a879b 0x68a19fc039067d))) (q (q (w 0x31c0ee41a38072 0x232c0b58984818f 0x21040de831b0cc6 0x1e6c01c88010526) (w 0x233a0eec5db0932 0xff43318077012e 0xeec0ee871b06c6 0x172c3cd81410072)) (q (w 0x26c46743d3904e 0x2cc331803700ee 0x75c1c0807d004e 0x50401c83d30d52) (w 0x13201bc5cb0f36 0xd8c20b806f030e 0x1d2c3a0809707fa 0x1e43cd803703ba)))) (q (q (q (w 0x22842e786a10072 0x5041dd88270b96 0x214c009820c806f 0x1e6c3a58741012e) (w 0x39c2e588a10776 0x1d82026c0370052 0x213408683ff0382 0xf243558037009a)) (q (w 0x201c2364037904e 0xc1c11b404d8ede 0x241c0b7807d8676 0x174c2e585f30cea) (w 0x11ec14e822a8167 0x192c2708105082a 0x174c46e822d024e 0xffc3e985cb0cea))) (q (q (w 0xeec42983f91236 0x168c31341dd8072 0x16cc2da854f090a 0xfc428b85990b02) (w 0x145428788030fa6 0x65c14787f912d2 0x92c1208247037a 0x1dc11b8985047a)) (q (w 0x81c01c82a103ba 0x1be42e589070cc6 0x2c2a0eec3c90e12 0x120406d884305ee) (w 0x19cc46e84e108f6 0x246c1ff87d3045a 0x83601c87ff07f2 0x954184845b0b29))))) (q (q (q (q (w 0xa4c0dd81bd0466 0x3fc127834f0d76 0x13f441787bf0fa6 0xc6c36e80e70496) (w 0x19ac38b886d0c36 0x8ae01c87ff045a 0xdf4515842f02c5 0x1e6436e80e70456)) (q (w 0xc6c1068077013e 0x11400781dd0ffe 0x13a433184ff0072 0x109c1c541638776) (w 0x9401087d30026 0x89c4b485210e4a 0x1c9c58281bd027e 0x1dc04f88b5130a))) (q (q (w 0x4dc39c8729008a 0xc82012c5cb120e 0x192c3148b0508fe 0xfe445e83ff0676) (w 0x9e4140802507fa 0xf2421888cb0cd6 0x1ca439c873f0636 0x4dc01c81630e62)) (q (w 0xeec274866309fe 0x58e1ff864a804b 0xe7c2b241dd87ea 0x12e40ee83f10712) (w 0x177c4b78029096e 0x3c004845700c2 0x92c0f940618776 0x776331878b0e4e)))) (q (q (q (w 0x7740b880e7041d 0x174c2e585f3120e 0xe40078077013e 0x1382106c025026e) (w 0xb04067422b88f6 0x105459f833905ea 0xe4004804f0c96 0x237411585cb0cea)) (q (w 0x4c01c83e10ba6 0xfe41ff8129085e 0x9403087d3152e 0x1e2a012c20d0776) (w 0x1c1c1054061915a 0x198c0ab813d004a 0x1ffa067c03907c2 0x198c06780391196))) (q (q (w 0x33e09e803907c2 0x132030c3e100c1 0x1dfa026c0390e0e 0x18402688010f2a) (w 0x25c04f86631092 0xe41f0802500ee 0xfe41ff8664809b 0x212438380618ffe)) (q (w 0x1082105c03907c2 0x2002106c0d905d6 0xeec331820b08a2 0x13401c83e1004a) (w 0x1c1c20a864a8417 0x246c1fc803707fe 0x198c01c83e10776 0x177a115c04d004a)))))) (q (q (q (q (q (w 0xba2119c3bb0012 0x6a421784b7089a 0x8ac119885307f2 0x33c02680250776) (w 0xddc0f1404d8416 0x33e1dd801306ae 0x24067802907a1 0x39c0b881f2819f)) (q (w 0x83c2f989071092 0x172c03b8097013e 0x3c06782330ba6 0x1432067c6630072) (w 0xde422c83f50daa 0x1dc04b82ae83c7 0x7d41cd8b0c8417 0xffc331884900c2))) (q (q (w 0x1840c386d880c3 0xd8c285845f0b7e 0x6f410583fd07f2 0x10dc4ee8341088a) (w 0x78c00984270052 0x174c2e586a3120e 0x1f4c27480a7006e 0x198c01c83bb001e)) (q (w 0xde012804d019e 0x27c27481ed0321 0x33c01b891b012e 0x9401c83bb009a) (w 0xde25c864a804b 0x12cc3f0404d896e 0x1e1a030c7f10fde 0xfe400789530486)))) (q (q (q (w 0x34606882b2819f 0x115c067c3bb019d 0x3243a4839283c7 0x12dc030811f0cbe) (w 0xfe412183ff12a6 0x172c33a890710a6 0xeec0f1810f1236 0x1863318849004a)) (q (w 0x1e40148243096d 0xda030c3bb00c2 0xeec01bc3f907fe 0x1ffc0f7884283c7) (w 0xc4c3a141ed8fde 0xf2409386f90e22 0x228c0c8813b0582 0x8cc287829d0a2e))) (q (q (w 0x112c2178079021e 0x13a40f184b70052 0xffc09480d1018e 0xeec004806107f2) (w 0x2112030c663004a 0x4ee4bf8599103e 0x4ee09d85990e85 0x4ec2c785b10c5d)) (q (w 0x241c379806303fa 0x172c2e780c907b2 0x10bc08f812900b2 0x214c1fc86631236) (w 0x18e21380250776 0xb0413e8313031d 0x117c020890b0312 0xe2c35186f90162))))) (q (q (q (q (w 0x43c21385d30792 0x143c14e85170896 0x8cc0e580c701a2 0xa403180cf086e) (w 0xfe4030800f0012 0x214c1fe836309d2 0xffc02680250776 0x132020c3bb07f2)) (q (w 0xffc02080790052 0x12da020c3bb07f2 0x1e40148037806e 0xeec01b40618776) (w 0x145c17e8570806f 0x2d0c59f8b090b86 0x13a4331864b0a0a 0x2c40c383c90dc2))) (q (q (w 0x1a8c087823308ce 0x174c0688449085e 0xfe41b183ff0352 0x4dc01283bb07fa) (w 0xdc21380610082 0x3c21b8012806f 0x71c2a5883a8083 0x8e434785470766)) (q (w 0x1860cb822f0042 0x1844c285071075 0x16a42bd816f017e 0x173c36085d30be6) (w 0x241c4c985d10da6 0xcc28e40618b96 0x27c04b820b1266 0x145c1df80608067)))) (q (q (q (w 0x160c1b180590a9e 0x4a40988a970b02 0x241c4c9823d0066 0x10bc274896d0b96) (w 0x94022800907be 0xdc04f80770cc6 0x153c2d440618776 0xfc4073858102e2)) (q (w 0xcc132847108ea 0x241c3698993047a 0x174c2e585d10be6 0xeec03084b70156) (w 0x27c03b8663004a 0xfc40484061806e 0x135c3288ad680c7 0x27c25b80130972))) (q (q (w 0x4c406880df0bea 0x18c1fa85790a9e 0xcc1dd8009047a 0x172c48380771326) (w 0x94331803700c2 0x59c2828ad680f3 0x2774255844b0b7e 0x3c2bc87b900f2)) (q (w 0xee42fa809f00ae 0xfd41ff813101a2 0x264c11e803300c6 0x9408785cb120e) (w 0xdc030866300ee 0x269203cc3bb0012 0xbf40b24091835e 0x246048853d02be)))))))) (q (q (q (q (q (q (q (w 0x2c417f86d908c5 0x112c04881670312 0x1a8c21389dd0956 0x137a048c10f0ba6) (w 0x17e404884b70972 0x15fc28b81090496 0xee406883ff00f2 0x18c09880df07ea)) (q (w 0x1b044c9823d0066 0x172c2e788dd120e 0xeec00780090ba6 0x15c04b80770cc6) (w 0x940308037013e 0x17cc2d683448067 0x382031c5d303e6 0x4613080110056))) (q (q (w 0x112c0088a8902cd 0x25c06a80130082 0x46030803700ae 0x8f4008858900c5) (w 0x25c03b81d90b02 0xde4030810f013e 0x24019893507e2 0x4601b84e9004a)) (q (w 0x1fc43f784110005 0x145c0ca85ad0e5e 0x241c10581bd0a1e 0x198c2e985cb0be6) (w 0xe04f809700ee 0x93c2a580c50ca1 0x1fa43f789790fe6 0x23742f985ad0f46)))) (q (q (q (w 0x4e2e886d30ba6 0x25fc3ce84810b65 0x153c1e486f90026 0x12a428780110a2e) (w 0x13a40198003018e 0x1dc33180450012 0x1840878037013e 0x22443b24003804a)) (q (w 0x2824326873e8023 0x174c2f9816f1072 0x4f40fc40138cc6 0xc2e585f502a6) (w 0x1b2015c663004a 0xac326877d04fa 0x54c09e85cb0bea 0x1e62015c0030cc6))) (q (q (w 0x9401587890c9a 0xc0ab813d0cc6 0x1db419286d08007 0x7a2012c66312f2) (w 0x27a420182910432 0x14142e0827513ca 0xce152826e8057 0x8da01bc27f07d5)) (q (w 0x114a020c24b0106 0x21f44f885d30b16 0x10ea030c2d301ea 0x7c031c38d078e) (w 0x13ac0e085a70096 0x17cc1e486ab119a 0x174c35180f508c6 0x16dc2c582a880db))))) (q (q (q (q (w 0x8442bd4079859a 0xce415a830c8123 0x27e09180dc812f 0xc32055c3b104c5) (w 0x1ffa028c30b00a2 0xa942f240b1840e 0x1dc0de823a817f 0x31633183fd0a2a)) (q (w 0x31e1b486450ba5 0x21ec14583970fbd 0x19ac355833b066e 0xf5c0578a628193) (w 0x3462968616819f 0x10041f483c30c95 0x41a06ec5d30d2a 0x75c4aa40df8576))) (q (q (w 0x41e1b885ca81c3 0x1512084c59910f9 0x7ec3bf411f85a6 0x4c61bd80588247) (w 0x4de21a8151096d 0x200a09dc47b0091 0x1aa20afc76f1136 0x17ac14b418f8282)) (q (w 0x22ec01b87188323 0xde2e986950fea 0x38c05c805b02cd 0x3e004800f0086) (w 0xed202dc24d020d 0x1df2071c2230d1a 0x20bc3df80470312 0x1fbc13e81830f32)))) (q (q (q (w 0xe3427040478072 0x12fc1a1839908ca 0x10d408c8474820f 0x59e04682ee8233) (w 0x5ce314817304e9 0x5ca036c06d0dfd 0x13a40d0417385a6 0x65601c80490926)) (q (w 0x11c41608363075d 0x68607380290556 0x11dc21a837f0ded 0x6820d4c00308ea) (w 0x172c2e786550d82 0x4dc37b41a18352 0xffc3be84b9148e 0xedc314870d0b4e))) (q (q (w 0x71c0d0847b015e 0x1fbc33181951076 0x1df209bc0030072 0x1b43cc870d02fe) (w 0x1d7c3f7882f0f7e 0x4dc06d8039104a 0x14ec420406d808e 0x3d444c87191076)) (q (w 0xe43f7882501b6 0x1b440c80470ebe 0x4bc11c83a281b7 0x24e415680f301d6) (w 0x20ec0e3808904fa 0xe43f7882f0f7e 0x1aac40c80470ebe 0x1b42e586550792)))))) (q (q (q (q (q (w 0xb9451840898cc6 0xb3c16285c70a2e 0x187c073899b0582 0x46431c86f702ae) (w 0x101423d8489091a 0x22429d884110f6 0x1a5432a82fb0f32 0x172c35586e10be6)) (q (w 0x1fbc3df83c90ba6 0x2064023875f0072 0x1b606d866300da 0x210c01c811f0fdd) (w 0x226023875f00da 0x224077817f0f31 0x1d7c01c87ef0efa 0x123c3864089808e))) (q (q (w 0x1d7c044806d1086 0x79c33c4047808e 0x3e422e82d88113 0x3ae18b880481b7) (w 0x1bf2079c3170675 0x1e423140f585be 0x1e643488e10d42 0x18a440987ad00c5)) (q (w 0x12c00f80910b4e 0x1a8c23186090af6 0x1a8c232801f8ba6 0xa7c38d40638ba6) (w 0x14c063406380c6 0x218c066808702de 0x1a84349860d0806 0x169c31480ff1142)))) (q (q (q (w 0x22642e585cf0bb6 0x89c31a411f86d2 0x94209bc1cf025f 0x89c15281a7062e) (w 0x22841b3817101fe 0x5140a386b70cea 0x1cbc203887109c2 0x1f943d187e90a4a)) (q (w 0x16e443b8938832b 0x40448441a18a2e 0x1e8c08f87e48353 0x18c08087e90202) (w 0xf24335806680c7 0x19b4033c5d111ca 0x6640cb823a835f 0x75e48582868397))) (q (q (w 0x1f8448581950fe5 0x7c37f41958fa6 0x4042d680810902 0x1f4c2e985f3032a) (w 0x65618d86c2803f 0x2bc43f980810b59 0x19d42e985f3003e 0x7e0ca87d30b96)) (q (w 0x1fd43988407024d 0xe6200fc7d3003e 0x8e435d408181b6 0x7665788af8832b) (w 0x4d20f1cafd106d 0x121c14b41f385be 0xc543a981d083f3 0x2be431985270b36))))) (q (q (q (q (w 0xa9415d86cf052e 0x7ee12280210472 0x1f9209dc13b0fa5 0x7f63fa881d03de) (w 0x2612105c19f12d1 0x14541fd81bd00ee 0x2b9433785b28423 0x16042be823d0a2e)) (q (w 0x289c2d942238b32 0x1c3c33a886915ca 0x88c2a785d50e26 0x682111c5990636) (w 0x25a456a847b037a 0x15ac33141a18092 0x96420885608457 0x120402487d2845f))) (q (q (w 0x3242bb423388f6 0x242c29740c9880a 0x100425f84de8477 0x17ac1b983a28483) (w 0x23ba121c24105aa 0xb6c16a81d1160a 0x9461e683a2848f 0x2c0c33988dd0482)) (q (w 0xaec1138633048e 0x2b618d80ed015a 0x1eb41a781d914ad 0x766047808b1026) (w 0x2bc432983cb0ba9 0x91411f831b0b32 0x19d40ec81cb00fa 0xf2438485cb120e)))) (q (q (q (w 0x1a5423d84d880fb 0x172c2e986291142 0x101c0b4801f044f 0x1f603e856a803f) (w 0x2b72064c6e10191 0xa5c30480c10b36 0x17942f5834f054a 0x22c04283170de2)) (q (w 0xb5c16e8409081a 0x1ec02d87070ba2 0xd3c27d407b90ca 0x241c0f181cb0056) (w 0x3fc122823f0df2 0x15ac05983c90b96 0xae240808f0122 0x1aac17782410731))) (q (q (w 0x2441e48609011a 0x1c6401540c18af6 0x3cc064402b8902 0x40403c40c98cd6) (w 0x3ce01080de80f3 0x2c0a123c46f0681 0x95633586ab0486 0x5dc4c280ad01e5)) (q (w 0x51c0a28663011e 0x1f1c40e88430456 0x241c15084ff106e 0x742079c4570b96) (w 0x4be0ef8021025e 0x51c0a288b50396 0x8ac0478177130a 0x241c15084ff00fa))))))) (q (q (q (q (q (q (w 0x842bd407d8b96 0x7641a7821f03bf 0x11cc3688af90502 0x81c18d8a5715e2) (w 0x1f440987ad1032 0x1f633183c90cd6 0xe8a079c56701e6 0x5ac12781d98732)) (q (w 0x8ac0608241028e 0x1aac41b87c7103a 0x1f42e985f30792 0x1f62b380f30fa6) (w 0x80c12d80a9003d 0x10c423981e70586 0x9f419e831b1606 0x159c41b87c70fe6))) (q (q (w 0xf2433581ed03fa 0x101c113401f80fa 0x1e8c16e825a8153 0x2c0c57882b10fd2) (w 0x2b4a079c59903de 0x1a6c27a84ef06a6 0x51c0a2800703f6 0x15ac0e580dd0042)) (q (w 0x3cc0478177130a 0x1aac33580e50152 0x173c37983c90e12 0x295c22b85cb120e) (w 0x13fc0fe81ed003e 0x1f41e4866b0ace 0x141420380f2800f 0xf24384866b0056)))) (q (q (q (w 0x7f40f6801f14ae 0xf2433580070fa6 0x1e27f856700fa 0x934064886d046d) (w 0x20744228b0d011e 0x261200fc6630f8e 0x934419884103f6 0x72c06e8147028a)) (q (w 0x8ac0bb80e50166 0x172c48384ff011e 0x206a010c3c90d56 0x8440987ad00f6) (w 0x1c27f8663003e 0x1fcc00d8844800f 0x13c42798a308037 0x8610e8174803f))) (q (q (w 0x51445a812f1309 0x8ac24e8177028e 0x13fc0b482a1064e 0x172c48387f50f4e) (w 0x35435c876e8057 0x12e445787d30db6 0xa5c24383a280f7 0xa9a03ec24101ca)) (q (w 0xb1c2da893903ca 0xac401d807d0c6e 0xac3f0827d0b32 0x1be438485cf11c2) (w 0x1ffc3fa83c90d56 0x13fc3d387f91006 0x3c44884007800e 0x198c218823f04f2))))) (q (q (q (q (w 0xc6c52b8b0303ce 0xf242e9866b0d46 0x1b7c05d811b0fa6 0xc27482a100aa) (w 0x14c401840f19086 0x80c185403195aa 0x741648213062e 0x13ac2d68a6b028e)) (q (w 0x17d401887d30352 0x172c13e85f311c2 0x3c43f985d30b9e 0x13a441b87c71086) (w 0xcc431a81d08063 0x67a078c08b0696 0x15400189690236 0x2cc07886ac81e7))) (q (q (w 0x17541ca802081e3 0x166452b84bb0b66 0xf2438486f90636 0x18c410f4021878e) (w 0x81c16e82d701e2 0x3c40cd847281e3 0x105c38d80ff1606 0x198c108820706c6)) (q (w 0x22bc0f183ff0042 0x159c27f84810a0a 0x1aac2e589070cea 0x174c35183c90df2) (w 0x3cc3e980310542 0x682010c4e9000e 0x3c6024810b059a 0x1e42cc89b705c5)))) (q (q (q (w 0x13fc28288af0902 0x1be435585cf0ace 0x13a407887d30792 0x8600380310042) (w 0x63c018c66d0cc5 0x1c010800300aa 0x2f457240f189d2 0x78c33581ab0872)) (q (w 0x14141e486f90902 0x1dc02d86628237 0x8bc16b872f0236 0x1e43d187f10476) (w 0x1be42e7848103c6 0x1f4c078801b0792 0x1c274802100d6 0x54419785b28037))) (q (q (w 0x117c21384150b32 0x169c03d821106c6 0x1aac37c86a307fe 0x174c2828481120e) (w 0x239c3e985cb0792 0x13a4193805501e6 0x1d32010c7ff0006 0xa3431480a507fe)) (q (w 0x15602481a108f6 0x16b41ff815b1391 0x1543e981270902 0x1c27485cb1142) (w 0x8400d87e11006 0x8600d8803000e 0x334042814702dd 0xd8c232845f01fe)))))) (q (q (q (q (q (w 0xffc20684090422 0x12043fc87a7024e 0xc9c2e986a31006 0x1e6219828280ab) (w 0x228448384e900a9 0x1563ff88010b96 0x56c0d481bd14f9 0x120432a80550fc2)) (q (w 0x8403587d30b96 0x13a4003801b1006 0x6e07e8170800f 0x860cb82350f85) (w 0x1562bd81670c11 0x15407e80f70471 0x16e047805a80ab 0x1ba2035c34f15f1))) (q (q (w 0x1ffa03dc1690cda 0x19b40c7402b8056 0x29604f804e810b 0xbc2066c08702dd) (w 0x7dc2ea40f18502 0x49e1a785e48237 0x4be10185590a91 0x51413c82f1043d)) (q (w 0x2c344658431028e 0x210c3e388370cc6 0x139c2e886d3025e 0x1c18d883f1086) (w 0xb5c16e811a82cf 0x132c5118709097e 0x1efc18d83c914ae 0x5140cd80be8237)))) (q (q (q (w 0x198c4658431028e 0x1754279821d0236 0x288c38482d705ba 0x13c00b83c914ae) (w 0x6420bac31b0ace 0x1fb43f487a3035a 0xb5c16e82b1099a 0x1b0425f84bb059a)) (q (w 0x288c08d86f90e12 0xc6c1e485cf0996 0x59c2cc81750b32 0xd0a08dc0070ace) (w 0x59e0e685510dd6 0x20fc421884513ea 0x1c2437088370f8e 0x1efc0ac41758792))) (q (q (w 0x139c0d641599082 0x564002883d11d2 0x175425f84bb043a 0x5d42cc8af10996) (w 0xc6c52b8b0303ce 0x19ac37c87090d82 0x1c08d83c90b9e 0x1f841de8506800b)) (q (w 0x1d440d382c703c2 0x123c3e983210686 0x16cc23d84810916 0x12ec191831d0b6a) (w 0x19442ea85a3097e 0x1be42cc87f90f4e 0x173c36083c90e12 0x56614082388237))))) (q (q (q (q (w 0x51c182843b0ca5 0x16cc25d831c82eb 0x1824073833f09ba 0x13c2ab801702ea) (w 0x1ff43fc87a70236 0x166415886f90d56 0x109c13c83c90e12 0x1be40d687ff0bee)) (q (w 0xdb43fe85cf0d82 0xf242cc88550f52 0x1600380051006 0x1e51182c10dcd) (w 0xfb41e0805301c5 0x13cc2ea4053816e 0x86c0b740b789ea 0xe844b28b0a81c7))) (q (q (w 0x14b41c283a908aa 0x5d618d88ee8237 0x66e48381cb06e1 0xcda00fc857003d) (w 0x6a0d0c2c904ae 0x514178401b811a 0x145c17c41a7828e 0xc6c31688751606)) (q (w 0x228417681708357 0x5c635586910d6e 0x33c05788f508e9 0xb0406840cf87ae) (w 0x19ac5728b03047a 0x6b600280d18792 0xfcc071c0e30efd 0x1f0c0b484b901aa)))) (q (q (q (w 0x2d0c07141d19066 0x20cc3e1816907e6 0x386070818e81c7 0x14fc11481b5001d) (w 0x12dc21784ad07ba 0x1a40a980b900be 0x1452007c0090086 0x3a40564043848e)) (q (w 0x10c0de870b00bf 0x1d8400783a5096e 0x3840228153022a 0x8f442481d101c6) (w 0x20cc592831b0c76 0x297427f82a10f86 0x23c002853309d2 0xf92007c1ad0cc6))) (q (q (w 0x145c331800f080a 0x17430d8254801f 0x18ec02f8245047e 0x3843b0831b008a) (w 0xa843e18833164a 0x10e04784e909fe 0x21ec1b1847b06d5 0x66c34b86b70f6e)) (q (w 0x101412683e509e2 0x198c227808f0086 0x6b4002800f09d2 0x3fc17781d8801f) (w 0x1f0c41980c10482 0x10c18d87748087 0x8ac1e486ab0cd6 0x3e0d6800f0fa6))))))))) (q (q (q (q (q (q (q (q (w 0x6b400780311035 0x10bc2498a4c801f 0x11624b835a8087 0x37c4c2882f04a5) (w 0x25bc1498017037a 0x39c122823f0396 0x19ac4838147028a 0x172c2b581770166)) (q (w 0x216c331808f0792 0x17e00782a108ae 0x19ac2d3847b0859 0x762034c3c90e12) (w 0x6f40d940ad9056 0x31c0298649075a 0x1a425c80ad06d2 0x3e407f813d05de))) (q (q (w 0x3742bd816f01ce 0x1a542f983c90d56 0x173c36081b90ba6 0x3040b5800680a7) (w 0x1b040dc882b0636 0xe6408f40078b9e 0x105c11c81b7015b 0x1a400383690c1a)) (q (w 0x1a54029808d010e 0x1b040dc85d30d46 0x1402f87d30b9e 0xdbc2bd4007801e) (w 0x69a029c5d30d2a 0x2064218898504f2 0x2cc0b7823f0636 0x172c48385d30be6)))) (q (q (q (w 0x17e40988170cc6 0x11cc368827900d5 0x22c18d8a570462 0x1eb4409866300be) (w 0x1cfa003c00f000e 0x19a007c51d130a 0xbc458405f905e 0x11dc0388539070e)) (q (w 0xbe085876d11e6 0x99c18d84bb0bb1 0x11ca033c83b105e 0xd340338069840e) (w 0x4cc017827d00aa 0x51c07381cb001e 0x5dc047823d027e 0x2a433180190ad6))) (q (q (w 0x1a541e487090cd6 0xefc2e589070ba6 0x3e022804300b2 0x1d5416085970c45) (w 0x9f40e98b030b22 0x206440b87e509ce 0x1bcc1e4866b001e 0x2dc060400f8b9e)) (q (w 0xf2438481010636 0xbbc06682388033 0x3041cc841701fe 0x1fa403183690482) (w 0x5a40dc80190fda 0x1a8c2f983c90d56 0xbe2e786c10ba6 0x1f940d489730cc5))))) (q (q (q (q (w 0x238400787d3005e 0x1c00281ad0b9e 0xcf40648832801f 0x109c548402f8792) (w 0x1b22021ca4d09a2 0x156c33383970976 0x10940b8802311de 0x115c04783e5049a)) (q (w 0x1fc436586630636 0x16ac3f287a30216 0x1400384ff001e 0x8540a280be8047) (w 0x110c02882c90586 0xbc18d8b0308e6 0xf2433587c31066 0x17cc00d85cb0bea))) (q (q (w 0x17a017c27d0ba6 0xf24335805b0356 0x1efa02ac01f080a 0x16e0cc819d0cc2) (w 0x1c6402d847b00a9 0x13fc2d5802f00ab 0xbe002800f0046 0xb0c24d80bd0355)) (q (w 0x295c58184bb0eaa 0x206c0e981af005a 0x19ac01788130f5a 0x1400780230792) (w 0x30412080808047 0x1fa43d182870d96 0x1a541e486ab0fca 0x65c00c402f8ba6)))) (q (q (q (w 0x662e788e10352 0xc6c44a801d0125 0x206c0d4807b028a 0x13ac02580190f5a) (w 0x17cc470802f0b5a 0x8c3e985d30b9e 0x1fba00cc00f000e 0x42c3f886cb0356)) (q (w 0x49a011c3c90cd6 0x110c16482c3042a 0xcf418d8b0308e6 0xf2433587c31066) (w 0x9f42e985f30036 0x59a00dc02300aa 0x6bc0168a570342 0x205c40987ad1036))) (q (q (w 0x1b8433580230036 0x1400780190792 0x65c09b400f800e 0x6343a7401983c2) (w 0x14b4563872e8037 0x1f941ff86cb080e 0x7c1e740238072 0x22d40df821904ba)) (q (w 0x7141da8431130a 0xd3c0a3868f0c8e 0x72c2b580dd05de 0x2a44838663011e) (w 0x13fc199827d0b96 0x1f4c07e80f70202 0x10bc098401f8202 0x198a016c47508ee)))))) (q (q (q (q (q (w 0xeaa00fc01f02ee 0x172c2fa827d0312 0x6ec1028194805f 0x150c01d83470b22) (w 0x1bcc13e87ad1026 0xbc3aa40558b9e 0xbe00f816901de 0xaec3198055039d)) (q (w 0x12c0a282d1003a 0x15ec30489f1055a 0x9f42e788e1005e 0x13fc00f881d0f5a) (w 0x188c0b08474805f 0xab202ac2fd0936 0x9f44cd81450032 0x1f4c02a87548033))) (q (q (w 0x9f4073810101de 0x640c5813880ab 0xab40258277003a 0x9f402a857b0c12) (w 0x173c47086f3003e 0x6601784ff02d2 0xe435c818b0ed9 0x1fcc3f280a90e5e)) (q (w 0x159c171401d8072 0x1f4c0eb890b115e 0x39437c84ff003a 0x1fcc3f283c90d56) (w 0x1fba00ec0190072 0x1a4437088f303d6 0xd741b186630f6e 0x1f9427f802d08ee)))) (q (q (q (w 0xa5a00fc0230072 0x11fc22e80db0c1a 0x192c314869508fa 0x39c00f87d30ba6) (w 0x42c3d187e90fca 0x6401c801d0046 0xdd400b8124805b 0xe4421a86870256)) (q (w 0xe3c1e184710546 0x10f43db83e906c6 0x188426f84e10d26 0x198c03a805d02e2) (w 0x13fc0b48457003e 0x16ac08587e90fca 0x6401c801d0046 0x6c397401d805a))) (q (q (w 0x1f4c04886e50906 0x643f2802d003a 0x69410540198072 0x44400186010706) (w 0x6407381010fa6 0x15ec03b88b68037 0x12423d837d003b 0x56c00e401f8032)) (q (w 0xa2c32d82e68047 0x1f1c21880890696 0x9f44cd8145040e 0x8c3e984810906) (w 0x18244708907008e 0xccc2e785cb0af6 0x6c00f80190072 0x124c124401f8cc6))))) (q (q (q (q (w 0xb9a016c4ff0092 0x78414582a50cae 0x5140d48431032e 0x198c045827d1336) (w 0x1f4c03680230906 0x12c2748459005a 0x6c2bd860900ee 0x7c2d585cf11c2)) (q (w 0x6e00c80390666 0x7638d83630039 0xe43b6813f0049 0x640b4872d0312) (w 0x7e01c801b0216 0x6243a784830039 0x17cc00f85bb0eda 0x42c02487d30ba6))) (q (q (w 0x6600c80390036 0x1fbc3f889790cc1 0x20ac01d401b899a 0x19345098197038e) (w 0x81c00d801d84fa 0x172c48385cf11c2 0x198c01c8019008e 0x7e1d686b28037)) (q (w 0x173c47082070039 0x198c00c85cb120e 0x9e418f8430803b 0x1d45038a088047) (w 0x5a401c89850fb2 0xf3406f40258cc6 0xecc0bb83a3015a 0x51c0a282ef0d1e)))) (q (q (q (w 0xf2435587a30fd2 0x81c3f68573078a 0x1f92016c0190072 0xb42b580130ac6) (w 0x1b0448380250392 0x173c2e5854d0a9e 0x198c10384cd0ae6 0xe400c801d0fda)) (q (w 0x271a009c01b008e 0x663cb85a909ce 0x23742d388af0275 0xd4435a401b8ba6) (w 0x10c200ec6a90f5e 0x173c379827d0032 0x217a00cc5d10da6 0x10fa012c47b0092))) (q (q (w 0x24cc331402d8986 0xb43b2818b0b4a 0xf24370870909aa 0x1544016402f8026) (w 0x46421586b50093 0x6c42d3404b8006 0x1c24025847b0c52 0x11ec215404b8792)) (q (w 0x5043bf86a90e1a 0x1c32025c0030096 0x594065804900de 0x11c1e487090096) (w 0xbc0bf81850306 0x1561a881228097 0x139c28b840b0085 0x1bcc448877b0c5a))))))) (q (q (q (q (q (q (w 0x1540b2847b0b9e 0x192c5a086291686 0x171c28b862c8087 0x187c073899b0582) (w 0x10c31c801d02ae 0x2d045a180550232 0x192c314847b02ca 0x6142cf817f0306)) (q (w 0x174c34a8047005e 0x7602585cb0caa 0xc94386898f0bad 0xbe1e487090986) (w 0x1d1c3ce856f0211 0x11c00c86628087 0x271c2b940198026 0x81c2e786f309ce))) (q (q (w 0x10c4395827d0862 0x5fc023827d0cc6 0x101c00840198032 0x460c681890e4e) (w 0x1c942f688d10ee5 0x12c26186f48097 0x1d1c2b781728097 0x1b8a02ac26b031a)) (q (w 0x6240214025804a 0x1e7400d84c30eca 0x6429d80130032 0x23443934043803a) (w 0x14ec3ce80550ade 0x4c021878f0022 0x1d12008c01d0032 0x10c43e9815d00c2)))) (q (q (q (w 0x9f4331896d0c9a 0x2cfc1ff895109d2 0xe401285a70c52 0x60c00c84ff008e) (w 0x7429d801102fe 0x237402540258032 0x74012853b0ba6 0x5fc0c281830032)) (q (w 0x69421140118022 0x46421584ce8033 0x1c3423d8483021e 0x1d3c0bf876d0006) (w 0x4400987890306 0x22443b6401d8072 0x743f2840702fe 0x4c3c481850e5e))) (q (q (w 0xcc2008c0390022 0xab407d81990206 0x4e18181c7114a 0x7627a84ef0b21) (w 0x141c31785170b91 0x11dc23a8363084e 0x172c32a82ad01ce 0x1e6a012c5cf0d82)) (q (w 0x126c01240398cda 0xa2c1648012804b 0x241c35689e9114a 0xcda009c5cb0caa) (w 0x19d432a85f509b6 0x4400740438636 0x19ac1ac873a808f 0x9f42e585f50792))))) (q (q (q (q (w 0x187419a893880ab 0x16e13e8431038e 0x1e0202ec27d00d1 0xe5c1a1405f82f6) (w 0x1ffc1e7878a80c3 0x198c00887a70ff2 0xee01d884080c7 0xea010c1990041)) (q (w 0x9f401c801d0cda 0x172c48380630042 0x8633185cf0de6 0x2004398841111b1) (w 0xf24370817d0073 0x172c2fa841f0042 0x198c00887ff04fa 0x740d788408043))) (q (q (w 0x1a42e786f304fa 0x86331827d0042 0x4c152833500a1 0x94087810301f6) (w 0xab43df875f03fe 0x241c15081c700b6 0x742e585f50caa 0xb042e786f304fa)) (q (w 0x166442a40138596 0xc6c02a40259006 0x4413e80250077 0x10c42e686be80a3) (w 0x1b4c3ff88550f52 0x10a02ac27d0ba2 0x15402e883b0026 0x442e580510cc6)))) (q (q (q (w 0x16cc1ca8ab48027 0x1f43fa82330c52 0x283c15885eb0d9e 0x842b3827d0b32) (w 0x1be4355801309fe 0x1e9c32a83c90e12 0x17d410380650ff2 0x7b440180110b96)) (q (w 0xa8400883c90cd6 0x14d201dc03b0cc6 0xec00980210542 0x8603c81288027) (w 0x11405787a100b1 0x193c069896e8077 0x1fc2021c121117e 0x4400987e10cda))) (q (q (w 0x14617480458cc6 0xf9a02ac0110161 0x291a02cc077013a 0x1f4c28283ff003e) (w 0x1e743cb804f014a 0x1e6410380130f12 0x7e00880050cc6 0x7c03b809b03b9)) (q (w 0x1e742e58907009e 0x4400280130f12 0x1cbc1468710803f 0x443f0817d02f6) (w 0x6043a7405b8026 0x1db418c81f315c6 0x1fcc00887e100b6 0x198c1e4866b0026)))))) (q (q (q (q (q (w 0x44416405b803e 0x132445a405d80b6 0x1b7c4638077013a 0x13c42180031246) (w 0x8da031c5cb120e 0x19658d87430496 0x17402d8063003d 0x164c02f405d8cc6)) (q (w 0x7043a187630496 0x23741ff841b0a0a 0xc6c04b405f8ba6 0x1f4c02f83fb006a) (w 0x12d409e85cb0bea 0x47433183c90cd6 0x7c050809f007a 0x2c004805b00a2))) (q (q (w 0xc54075400980ba 0x172c3838865120e 0xeb4272401f849a 0x81c1be88eb0422) (w 0x41c000814880b7 0x30c2f5860b0c26 0x232c11f8245160a 0x3d4239870d15e2)) (q (w 0x16c3e9831b14ae 0x19ac48386d307fe 0x6c31486a311ba 0x174c1e485cb0ba2) (w 0x1e6410387930f06 0x8cc00986630f16 0x44002879d0012 0x6e1ff82228003)))) (q (q (q (w 0x13fc00f86290fe2 0x1fa43d180110fc2 0x4c3f980090466 0x198c00989790cc6) (w 0x1dc04e82ae803f 0x6f437d88c7120e 0x198c44b80190b96 0x427480a70c22)) (q (w 0x22d200cc0030012 0x1dc483839503d2 0x1be438482b10b66 0x8c46385cb0c52) (w 0x161447383c90b32 0x198c00887a70ffe 0x8cc001861109fe 0x400f80190ace))) (q (q (w 0x6c314405b8012 0x24119801900b6 0x241c0324019803e 0x231c2e58077013a) (w 0x6440189230dbe 0x184433180110006 0x600f80010012 0x1cbc52b823d10d5)) (q (w 0x1e8c2b9854f057e 0x443f087ed0fd2 0x4c3f7866312f2 0x1e2402280010a6a) (w 0x15422040098026 0x198c00887fd0ffe 0x240008027031e 0x9c0c780310006))))) (q (q (q (q (w 0x6600180090002 0x35c22f82b91541 0x12dc1b184270052 0xeb406a8151018a) (w 0x1544024854b0ede 0x3cc00187d3007a 0x6400484e908b2 0x1b4c02a87ff1002)) (q (w 0x1a8c00885d1121e 0x198c2e589070ba6 0xc04240198002 0x640008663004e) (w 0x76c45340198012 0x2c0c39f82c104d2 0x20bc3df86f7057e 0x2401380110ffe))) (q (q (w 0xf2433580030032 0x177a00dc0010cc6 0x106c20980a30076 0x1dc50d401f804e) (w 0x153c00f89f90b02 0x4b44738573075a 0xc01387fd0f52 0x173c36085cb120e)) (q (w 0x5611680148053 0xeb4359822d0e79 0x9c20d8015003e 0x153c435401f840e) (w 0x5452b8573047a 0x81c1e4866b0d0a 0x160411e80b2802b 0x15cc4fc854f00ee)))) (q (q (q (w 0x81c2e786c109ce 0xd2c0ef834e807b 0x2c1410f8af91196 0x20ac0118a570636) (w 0x5405d803d0f76 0x6c1038029003e 0x9c00883c90cd6 0x198c00080190012)) (q (w 0x25f4398401b8006 0x26140fa807f047a 0x198c00887ff00aa 0x6f406885cb120e) (w 0x429684e903e2 0x295a00dc0190036 0x19ac001801f1306 0x242b9854f0792))) (q (q (w 0x443c580010032 0x198c3cc82070f2e 0x3443c540098036 0x4008801b0012) (w 0xeb405a40098032 0x662b986b30a9e 0x12401c817d0edd 0x198c00888010ffe)) (q (w 0x44c463401b8012 0x21942fe82c100ee 0xc00882f2803f 0x198c0008045004e) (w 0x45c00f85ca8053 0x1c2400d401f849a 0xf84187401b8dc2 0x164463813d0296)))))))) (q (q (q (q (q (w 0x15400d886d0cba 0x2433180110ffe 0xa40a08663003e 0x1db200dc009008a) (w 0x21ac2a7817d005a 0x1c2411e824b0e5e 0x443f083c914ae 0x6c00486630026)) (q (w 0x28f42638192803f 0x18641e8809d0076 0x48408a80430b7a 0x400480270022) (w 0xffc02640298006 0x4b400c871f075a 0x1543fe858511ce 0xc01380110ffe))) (q (q (w 0x400480290cc6 0x1bda00cc01b003e 0x198c0018027002a 0x5600d801f0002) (w 0x17f4125832d0e7d 0x231c1398077013a 0x5408b81550c9e 0x198c2e585f50032)) (q (w 0x4004801f004e 0xa3c112826c802b 0x4144638021013a 0x26f422c86fb033e) (w 0xc00a81f114ba 0x7c013801109d2 0x600080090036 0x443f0800f0f11)))) (q (q (q (w 0x1f4a001c0010026 0x39c23d836308ee 0x1b1c38c820100a6 0x4424e87f50f16) (w 0x200445d83270002 0x2600080030022 0x1c6414481cd00c1 0x95c20287930f06)) (q (w 0xc6c44787690f36 0x1e3c202879909aa 0x400480070f36 0x2262001c0030022) (w 0x1e073810d00de 0x1dc23d82e1117d 0x4843fa80370e32 0x400880450006))) (q (q (w 0x440a783e08013 0x1c1c2fe8077117e 0x198c2e58009049a 0x2600180450242) (w 0x120c3a8817b0829 0x1fd445d87190c96 0x1f4c00180010022 0x17f2004c0310012)) (q (w 0x48403b863d1092 0x3c2de88be801f 0x200402280510c22 0x172c00181410022) (w 0x1d82007c6630012 0x5f40c085111352 0x1f4c282859f1002 0x21141e4866b001e))))) (q (q (w 0x2400080030022 0x12f411f88e8801f 0x14443bf84030d5a 0x53c31485a7077e) (w 0x2bfc23b847b015e 0xd445f866b0602 0x25bc10783c90ec2 0x4440086630692)) (w 0x48414980011036 0x11400780090282 0xf8006 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,207),(1,1966238),(2,16644571167),(3,4868308198527438036594844811059279),(4,1966193),(6,9187564043223227007144),(7,16108011735),(8,193),(9,55),(14,24831107122),(17,7181082671),(18,1117019164310503474),(21,8523323609142448881695),(23,16711614493),(25,247613398103517339262421909510),(31,9150512881256066572303),(32,11142189240628413808657),(34,1966262),(35,13824958495),(37,12987624833859280109712),(39,126456119214201),(42,4295352363),(50,91283049614549384029397006),(55,1080981568514555993),(57,113260167823448),(62,1837662170134642767),(76,716157013214765191),(85,1630361895557521419),(103,75264524642103917632946326),(104,136905372786753),(108,1121523862846480534),(110,5302231054),(114,193522167308361),(120,255045873156969795446852870154),(122,66526359592985),(133,14564114486),(138,136903627563161),(140,118761685508243),(141,616566985868164851538708660368),(143,31133529600256044425297951),(151,199018786078765),(154,175926222979101),(156,927828394320977935),(160,16107331696),(161,8120926233),(172,1842000287422824454),(175,1116998271173886016),(177,1712220),(182,927842139223859347),(186,292760367212576782),(200,247613398103517349159771635746),(209,9150409306712719835270),(220,1612415116274950179),(224,193519885615129),(225,1585314902892027921),(248,1121528813870399654),(249,1441218405574352921),(252,15053088154683460649032),(260,1080969474155085880),(262,9187523502031762809013),(263,1035928529676681359),(267,12987588809460038893660),(272,1121528813870096557),(274,1121528813870252205),(278,175926222905361),(289,7139655792371928336132291420241945),(296,555399310875222686532854350217757702832134),(303,12987624833859280044119),(312,12322888959833657188366),(317,1612345298024603689),(322,4362461201),(329,100616455241874),(330,117112015798416),(333,827016490278240978391219429393),(335,8486430102296889712670),(375,1841990941372801030),(378,1121528812863414441),(384,35737282355225),(392,58827227914266),(400,222657816272968),(404,7932924202246808387719),(405,716157013214765195),(415,945856537129066585),(426,544971292194054161),(431,1035929081647366312),(432,1837523629790265373),(434,47834058006550),(462,4462655056206179551408873255616652),(467,9187564043226314358990),(484,413),(490,995410430440046736),(493,8486466157489234174016),(496,12886179901),(522,105563586011200),(536,58827899027503),(590,7600923336362504347663),(628,227),(642,8120885328),(648,1080969474155085885),(693,43433863667738),(718,1035913680900112412),(723,753752),(734,968374535870177414),(741,432),(743,420),(744,416),(745,428),(749,424),(757,15089887040847405711394),(760,5030574912670027676660826580869258),(762,3547451),(766,130872972157190267312922638),(776,127005875232903),(778,702645112874147868),(780,7932924197847889428614),(788,720976),(798,7932924197847889485967),(804,58830784872486),(805,753744),(812,4026941466),(817,46),(841,3481935),(842,3514703),(849,3514711),(851,12415672380),(852,1080944184179867760),(854,4362567728),(860,991261),(864,3449191),(867,927847086958313494),(873,3416427),(875,3481963),(881,136353804386393),(889,3449203),(893,91819892498566),(897,1121515066753458342),(902,720925),(904,35737886384145),(921,101167352152230),(923,69521130482871455388450832),(980,126456722907200),(1000,864774699459747904),(1001,1753174),(1011,1360184397399375886),(1060,1080969473349263407),(1069,1035946125621125267),(1073,12618036865563303231567),(1091,3481959),(1094,100615380738099),(1100,463919145969901590),(1109,684626314170916880),(1113,8855473096552094556231),(1116,35737282256913),(1119,968374535870169230),(1121,9150296712868308394014),(1122,74961333740315296645193758),(1125,58827899002906),(1134,3514721),(1140,594245071879327059109264850984),(1155,3547439),(1179,86868331618334),(1200,208915330203708),(1207,1035928529676681350),(1218,1360145914492403726),(1227,203417771982898),(1246,1121528813870399686),(1297,4362567736),(1303,532536),(1322,1035929081647349928),(1323,532528),(1372,1630361895557636173),(1397,1121523315238314134),(1400,175929981149237),(1409,21475369016),(1410,122105197422654854925770786),(1413,1121528813870317752),(1426,131948911910955),(1439,136349911810141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394391 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1dc31e884902e9 0x4440085bd117e 0x6f400786110282 0x50433181210526) (w 0x3e02280090006 0x4f4431858d0cb1 0x264284806f0a22 0x25bc0de818102fa)) (q (w 0xa6c3a080070526 0x206c0a0883d1166 0x442e986a30d2a 0x43e985cf0d82) (w 0x130425e88e8800f 0x85c1b2823f04f2 0x39c356843103ce 0x14443bf82090302))) (q (q (w 0x1d0404a817d02f2 0x55c4208b250082 0x1aac40d80111002 0x1f4c2e589070792) (w 0x1c30886a90002 0x5040228663001e 0xcaa001c0090006 0xc84582400782ae)) (q (w 0x295c578831b12c2 0x1e2c4618a2e8013 0x3e0088005030e 0xc5c24584870321) (w 0x1ab431482d705ba 0x1e0c3ce871101ba 0x1e3c203824b0f26 0x1e2c00087270272)))) (q (q (q (w 0x3c3318011000a 0x169c20081f8801f 0x17ac07283610c96 0x237416b82dd047e) (w 0x1e742e98a230d5a 0x1e2c18c87930f06 0x400880050f1e 0x198c00880050eca)) (q (w 0x1c0c3994005801e 0x171c28b8507037a 0x176c443811f08f6 0xbdc08a87d307b6) (w 0x1fe43fa87e10ffa 0x400980110f4e 0x560008046801f 0x942007c005001e))) (q (q (w 0x2374076814705de 0x174c363856b01ba 0x12743fa87f90f4e 0x3c00887510002) (w 0x90a007c663002a 0x24dc581812f04f6 0x19ac3c987830f32 0x176c44383c90d56)) (q (w 0x443c585d10da6 0x1d1c3cb80010f1e 0x140098789022a 0x8fc1214019801e) (w 0x3c200dca571606 0x8c21886490156 0x295c11f8799126e 0x1b4c3c587930636))))) (q (q (q (q (w 0xa7c33180110ba2 0x1f4c3cb80010f1e 0x1f82007c00f0032 0x4400080130056) (w 0xa00ac015001e 0x1e2c002800f01a2 0x22002c0150022 0x19ac355870901ca)) (q (w 0x1fa43f287f30792 0x4c00887e10f46 0xc0400d40098002 0x1f1c40e8763001f) (w 0xca00ac8371006 0x2ac55c84bd0502 0x1ffc18880e50286 0x1fd43a887a90ede))) (q (q (w 0x174c46e87a70ff2 0x42ed86d70022 0x1df40f9875e8033 0xf8409e80191196) (w 0x5c08e817d0132 0xf243358011009e 0x174c46e8181002a 0x41e4866b0022)) (q (w 0x1cfc45c877c802b 0x1cd445c87728033 0x4d4446830a8037 0x6c02087250632) (w 0xf243358019040e 0x42e585f5120e 0x200c01f80648033 0x56200dc0010022)))) (q (q (q (w 0x943ff807d0156 0x1e9c3fc87f50f52 0x176c36b80010022 0x53c1078178803f) (w 0x47400f80190043 0x6c027800b002e 0x172c46e8907002a 0x1433180090ba6)) (q (w 0x1d541aa87348017 0x260048662802b 0x5e008841502bd 0x6635c86151445) (w 0x1c0d185f10231 0x60400081210b7a 0x6459f4007800a 0x60400386e30b4e))) (q (q (w 0x18440be83e1002e 0x2c00280110012 0x1f84142872e800f 0x18a2004c0130022) (w 0x5c203817b0fa2 0x443fa88030e62 0x9cc4cb400b8002 0xcfc51188c5084e)) (q (w 0x97c03983e10fa6 0x4008810d02f6 0x1bcc1e486ab02d2 0x92c39f40178b9e) (w 0x1dc0de85fd130a 0x241c09088bf0526 0x101c07a87228033 0x643e986e30a0a)))))) (q (q (q (q (q (w 0x54025814f02da 0xf242e586ab002e 0x2600580090002 0x2c00482850e85) (w 0x1e3318007000a 0x25bc10783290525 0x70c39840098242 0x400887f50ea2)) (q (w 0x1c8c138875c8017 0x5ec00240158eaa 0x5c007874e802f 0x1f841e4866b0d56) (w 0x1f943f487a30022 0x3e33180130002 0x88414a83d50739 0x36402b800d044a))) (q (q (w 0x14b457581d502f2 0x18644b78293029a 0x5b4001817d0242 0x8b439a400d8002) (w 0xf24355800b0cd6 0x1cda005c7d30002 0x70400a40179156 0x2c00b8083080e)) (q (w 0x1a4c1e486ab02fa 0x39c3e980010bb6 0x34000816d12de 0x5f4274811a8017) (w 0x440bd800d0016 0x400780070006 0x82005c663000a 0x5b40058611023a)))) (q (q (q (w 0x2e0028001001e 0xc6451182c1005d 0x1f84003800b0eda 0xd7a006c0130022) (w 0xbd42e18a550532 0x216c004400f8006 0x58a00ac0010013 0x140c28b857d082a)) (q (w 0x15242a7801507b6 0x1ff402a87a90ffe 0x1b5c44380030022 0x3200ac0010bb6) (w 0x2600080050012 0x90a00bc70d0ee5 0x9cc44c875d003a 0xaf415b80e7021a))) (q (q (w 0xda42ce40198582 0x640de870d0ef6 0x3c23d80170372 0x288c122823f0582) (w 0x243e983e10d5a 0x221c1e486ab0022 0x42e786f30bb6 0x2c331800d002a)) (q (w 0x2c2a004c005000e 0x42c3b683190d4e 0xc00980110fc2 0x33c03b87e6801b) (w 0x8340908907117e 0xe9c2e581bd0df6 0x427481f1137a 0x1c308852d0cc6))))) (w 0x3400180050012 0x3800b0012 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h31 h48 h55 h57 h59 h61 h62 h80 h87 h95 h97 h109 h111 h112 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have good : Claims4 f s2394391 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4075,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1027,(R u48 Z2013 48),Z3384⟩,⟨Z309,(R u57 (R u29 Z1254 29) 57),(R u48 Z2229 48),Z3639⟩,⟨Z531,Z1446,Z2597,Z3863⟩,⟨(R u80 Z808 80),Z1791,(R (R Z2909 u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4117,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1113 82),(R Z2058 u112 112),Z3464⟩,⟨Z344,Z1341,(R Z2270 u112 112),Z3719⟩,⟨Z557,(R u29 Z1508 29),Z2656,Z3886⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),(R u62 (R u57 Z2972 57) 62),(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4158 u117 117),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1185,(R u34 Z2134 34),Z3540⟩,⟨(R u1 Z421 1),Z1394,(R u48 Z2344 48),Z3787⟩,⟨(R u29 Z624 29),(R u80 Z1649 80),Z2706,Z3914⟩,⟨Z924,(R u34 Z1906 34),(R (R Z3119 u123 123) u128 128),(R Z4008 u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1223,Z2192,Z3593⟩,⟨Z504,Z1414,(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3826⟩,⟨(R Z694 u16 16),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2795,Z3936⟩,⟨(R u18 Z972 18),Z1959,Z3319,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4088,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1039,(R u48 Z2025 48),Z3424⟩,⟨Z316,(R u18 Z1293 18),(R u48 Z2236 48),Z3651⟩,⟨Z541,(R u29 Z1464 29),(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨(R u80 Z815 80),(R Z1796 u97 97),(R u57 Z2921 57),Z3964⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4122,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1120 82),(R u57 Z2067 57),Z3489⟩,⟨Z353,(R (R Z1364 u31 31) u59 59),(R Z2275 u112 112),Z3756⟩,⟨Z564,(R u62 Z1515 62),Z2671,Z3898⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),(R (R Z3016 u121 121) u126 126),Z3988⟩⟩,⟨⟨(R u1 Z199 1),Z1189,(R u98 Z2151 98),Z3546⟩,⟨(R u65 Z434 65),Z1399,(R (R Z2381 u112 112) u126 126),Z3793⟩,⟨(R Z640 u45 45),(R u34 (R u1 Z1668 1) 34),(R (R Z2722 u55 55) u61 61),Z3920⟩,⟨Z936,(R u34 Z1918 34),(R Z3123 u128 128),Z4014⟩⟩,⟨⟨Z275,Z1227,Z2198,Z3613⟩,⟨Z513,Z1421,Z2511,Z3830⟩,⟨Z724,Z1763,Z2871,Z3942⟩,⟨(R u18 Z983 18),(R Z1982 u55 55),Z3327,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4103,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R Z1075 u87 87) u93 93) u117 117),(R u48 Z2031 48),Z3446⟩,⟨Z322,(R u18 Z1306 18),Z2247,Z3680⟩,⟨Z546,(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2644 u123 123),Z3878⟩,⟨(R (R u80 Z828 80) u112 112),(R u34 Z1802 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3970⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4144 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1132,Z2094,Z3498⟩,⟨(R u80 Z387 80),Z1375,(R u109 Z2320 109),Z3761⟩,⟨Z585,(R (R Z1551 u93 93) u126 126),Z2680,Z3903⟩,⟨(R u82 Z907 82),Z1868,Z3091,Z3995⟩⟩,⟨⟨(R u1 Z211 1),Z1196,(R u98 Z2160 98),Z3577⟩,⟨(R u65 Z447 65),Z1403,(R u63 Z2399 63),Z3801⟩,⟨(R u109 Z651 109),(R u34 Z1719 34),(R u62 Z2755 62),Z3925⟩,⟨Z941,(R u98 Z1937 98),(R u62 Z3197 62),(R Z4022 u87 87)⟩⟩,⟨⟨Z288,(R Z1231 u87 87),(R (R Z2217 u111 111) u123 123),Z3617⟩,⟨Z519,Z1427,(R u34 (R u18 Z2557 18) 34),Z3835⟩,⟨(R (R Z749 u16 16) u31 31),Z1768,(R (R Z2880 u55 55) u64 64),Z3947⟩,⟨(R u82 Z998 82),Z1991,Z3335,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4109 u117 117),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1087 18),Z2044,Z3458⟩,⟨Z331,(R u82 Z1323 82),Z2258,Z3697⟩,⟨Z551,(R u29 Z1503 29),Z2652,Z3882⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1814 34),(R u62 (R u57 Z2966 57) 62),(R Z3976 u117 117)⟩⟩,⟨⟨⟨Z158,Z4150,Z158,Z158⟩,(R (R Z1154 u31 31) u55 55),Z2117,Z3521⟩,⟨Z402,(R (R Z1390 u95 95) u123 123),Z2329,Z3773⟩,⟨(R u80 Z610 80),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2691,Z3910⟩,⟨(R u82 Z914 82),Z1882,(R (R Z3096 u59 59) u64 64),Z4004⟩⟩,⟨⟨(R u65 Z227 65),Z1202,Z2172,Z3582⟩,⟨Z455,Z1410,(R u48 Z2446 48),Z3809⟩,⟨Z671,(R u98 Z1736 98),(R u62 Z2762 62),Z3932⟩,⟨(R Z964 u87 87),(R u98 Z1944 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4028 u87 87)⟩⟩,⟨⟨Z303,(R u57 (R u29 Z1242 29) 57),(R (R Z2222 u111 111) u123 123),Z3632⟩,⟨Z525,Z1433,(R u98 (R u82 Z2583 82) 98),Z3858⟩,⟨(R (R Z776 u95 95) u111 111),Z1778,Z2897,Z3954⟩,⟨(R u82 Z1011 82),(R (R Z2008 u111 111) u119 119),Z3352,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4077,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u29 Z1032 29),(R u48 Z2016 48),Z3385⟩,⟨Z310,Z1264,(R u48 Z2230 48),Z3641⟩,⟨Z532,(R u29 Z1452 29),(R (R Z2615 u55 55) u59 59),Z3864⟩,⟨(R u80 Z809 80),Z1792,(R (R Z2910 u119 119) u128 128),Z3961⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4118,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1114 82),(R Z2059 u112 112),Z3465⟩,⟨(R Z347 u87 87),Z1344,(R Z2271 u112 112),Z3722⟩,⟨Z558,(R u62 (R u29 Z1509 29) 62),Z2664,Z3895⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),(R u62 Z2978 62),Z3983⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4160 u117 117),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1186,(R u34 Z2137 34),Z3542⟩,⟨(R u1 Z423 1),Z1395,(R u62 (R u48 Z2345 48) 62),Z3789⟩,⟨(R u29 Z626 29),(R (R Z1654 u95 95) u128 128),Z2707,Z3916⟩,⟨Z926,(R u34 Z1910 34),(R (R Z3120 u123 123) u128 128),Z4009⟩⟩,⟨⟨Z244,Z1224,(R Z2193 u59 59),Z3594⟩,⟨(R Z509 u66 66),Z1415,(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3827⟩,⟨(R Z695 u16 16),Z1746,(R (R Z2801 u117 117) u126 126),Z3938⟩,⟨(R u18 Z973 18),Z1965,Z3321,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4093 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u29 Z1043 29),(R u48 Z2026 48),Z3428⟩,⟨Z317,(R u18 Z1299 18),(R u48 Z2240 48),Z3661⟩,⟨Z542,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2630,Z3874⟩,⟨(R u80 Z817 80),Z1799,(R u57 Z2922 57),Z3966⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4141,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1121 82),(R u57 Z2080 57),Z3491⟩,⟨(R Z377 u16 16),(R (R Z1366 u31 31) u59 59),(R u125 (R u109 Z2308 109) 125),Z3758⟩,⟨Z565,(R u62 Z1516 62),Z2673,Z3899⟩,⟨(R u82 Z902 82),Z1850,Z3071,Z3991⟩⟩,⟨⟨(R u1 Z205 1),Z1190,(R u98 Z2152 98),Z3572⟩,⟨(R u65 Z440 65),Z1400,(R u63 (R u48 Z2388 48) 63),Z3794⟩,⟨Z645,(R u34 (R u1 Z1669 1) 34),(R (R Z2724 u55 55) u61 61),Z3921⟩,⟨Z937,(R u34 Z1922 34),(R u62 Z3194 62),(R Z4017 u87 87)⟩⟩,⟨⟨Z276,Z1228,Z2200,Z3614⟩,⟨Z515,Z1424,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3831⟩,⟨Z735,Z1764,Z2872,(R Z3943 u87 87)⟩,⟨(R u18 Z985 18),(R Z1983 u55 55),Z3328,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4106,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,Z2040,Z3447⟩,⟨Z323,(R u82 Z1316 82),Z2252,Z3684⟩,⟨Z547,Z1500,(R (R Z2645 u119 119) u123 123),Z3879⟩,⟨(R (R u80 Z829 80) u112 112),(R u34 Z1810 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3973⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4145,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1150 u31 31),(R u109 Z2097 109),Z3500⟩,⟨(R u80 Z388 80),Z1381,(R u125 (R u109 Z2321 109) 125),Z3762⟩,⟨(R Z588 u16 16),Z1606,Z2681,Z3904⟩,⟨(R u82 Z909 82),(R Z1874 u45 45),(R (R Z3092 u59 59) u64 64),Z3996⟩⟩,⟨⟨(R u1 Z212 1),Z1197,(R u98 Z2163 98),Z3578⟩,⟨(R u65 Z449 65),Z1404,(R u63 Z2401 63),Z3803⟩,⟨(R u109 Z653 109),(R u34 Z1726 34),Z2756,Z3926⟩,⟨Z951,(R u98 Z1938 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z4023 u87 87)⟩⟩,⟨⟨(R Z294 u66 66),Z1235,(R Z2218 u111 111),Z3618⟩,⟨Z520,Z1428,(R u34 (R u18 Z2560 18) 34),Z3837⟩,⟨(R u80 Z751 80),Z1769,(R (R Z2881 u55 55) u64 64),Z3949⟩,⟨(R u82 Z1000 82),Z1997,Z3337,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4110,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1088 18),Z2047,Z3460⟩,⟨Z333,(R u82 Z1325 82),Z2259,Z3703⟩,⟨Z554,(R u62 (R u29 Z1504 29) 62),Z2653,Z3883⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),(R u57 Z2968 57),Z3977⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4153 u117 117),(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2122 34),Z3536⟩,⟨Z406,(R Z1391 u123 123),(R u62 (R u48 Z2341 48) 62),Z3774⟩,⟨Z615,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2696,Z3911⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z1893 109),Z3111,Z4005⟩⟩,⟨⟨(R u65 Z231 65),Z1205,Z2174,Z3586⟩,⟨Z459,Z1411,(R (R u48 Z2456 48) u64 64),Z3813⟩,⟨Z680,(R u98 Z1737 98),(R u62 Z2767 62),Z3933⟩,⟨(R Z966 u87 87),(R u98 Z1948 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R (R Z4029 u87 87) u117 117)⟩⟩,⟨⟨Z306,(R u29 Z1247 29),Z2223,Z3633⟩,⟨Z528,Z1438,(R u98 (R u82 Z2586 82) 98),Z3859⟩,⟨(R u80 Z804 80),Z1780,Z2904,Z3955⟩,⟨(R u82 Z1012 82),(R (R Z2009 u111 111) u119 119),Z3353,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4079,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u29 Z1037 29),(R u48 Z2019 48),Z3397⟩,⟨Z314,(R (R Z1286 u93 93) u121 121),Z2233,Z3642⟩,⟨Z533,(R u29 Z1453 29),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨(R u80 Z811 80),(R Z1794 u97 97),(R Z2911 u128 128),Z3962⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4119 u117 117),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1115 82),(R Z2063 u112 112),Z3467⟩,⟨(R Z349 u87 87),Z1349,(R Z2272 u112 112),Z3724⟩,⟨Z559,(R u62 (R u29 Z1510 29) 62),Z2665,Z3896⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),Z3007,Z3984⟩⟩,⟨⟨⟨Z194,Z4163,Z194,Z194⟩,Z1187,(R u98 Z2145 98),Z3543⟩,⟨(R u1 Z424 1),Z1397,(R u109 Z2362 109),Z3791⟩,⟨(R u29 Z630 29),(R u34 (R u1 Z1663 1) 34),Z2719,Z3918⟩,⟨Z934,(R u34 Z1911 34),(R Z3121 u123 123),Z4010⟩⟩,⟨⟨Z247,Z1225,(R Z2195 u59 59),Z3595⟩,⟨(R Z510 u66 66),Z1418,Z2488,Z3828⟩,⟨(R u80 Z712 80),Z1751,(R (R Z2804 u117 117) u126 126),Z3940⟩,⟨(R u18 Z974 18),Z1971,Z3323,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4095,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1046,(R u48 Z2028 48),Z3434⟩,⟨Z318,(R u18 Z1302 18),(R u48 Z2241 48),Z3665⟩,⟨Z544,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3875⟩,⟨(R u80 Z820 80),(R u34 Z1800 34),(R u57 Z2932 57),Z3967⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1126,(R Z2086 u45 45),Z3495⟩,⟨(R Z378 u16 16),(R (R Z1367 u31 31) u59 59),(R u125 (R u109 Z2310 109) 125),Z3759⟩,⟨Z574,Z1538,Z2678,(R Z3900 u87 87)⟩,⟨(R u82 Z903 82),Z1852,Z3085,Z3993⟩⟩,⟨⟨(R u1 Z206 1),Z1191,(R u98 Z2154 98),Z3574⟩,⟨(R u65 Z443 65),Z1401,(R u63 (R u48 Z2390 48) 63),Z3799⟩,⟨Z646,(R u34 Z1714 34),(R (R Z2726 u55 55) u61 61),(R Z3922 u87 87)⟩,⟨Z938,(R u34 Z1923 34),(R u62 Z3195 62),(R Z4019 u87 87)⟩⟩,⟨⟨Z277,(R Z1229 u87 87),Z2205,Z3615⟩,⟨Z517,Z1425,Z2541,Z3832⟩,⟨(R (R Z747 u16 16) u31 31),Z1765,Z2875,Z3944⟩,⟨(R u18 Z986 18),(R Z1984 u55 55),Z3331,Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4107,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1077 18),Z2041,Z3452⟩,⟨Z328,(R u82 Z1319 82),Z2253,Z3686⟩,⟨Z548,(R u29 Z1501 29),(R (R Z2646 u119 119) u123 123),Z3880⟩,⟨Z830,(R u34 Z1811 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3974⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1151 u31 31) u55 55),(R u109 Z2103 109),Z3505⟩,⟨(R u80 Z394 80),(R Z1388 u95 95),(R u125 (R u109 Z2322 109) 125),Z3763⟩,⟨(R Z590 u16 16),Z1617,Z2682,Z3906⟩,⟨(R u82 Z910 82),(R Z1877 u45 45),(R (R Z3093 u59 59) u64 64),Z4002⟩⟩,⟨⟨(R u1 Z213 1),Z1199,Z2166,Z3579⟩,⟨(R u65 Z450 65),Z1406,(R u63 Z2402 63),Z3805⟩,⟨(R u109 Z657 109),(R u34 (R Z1729 u2 2) 34),Z2757,Z3928⟩,⟨Z952,(R u98 Z1942 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R Z4026 u87 87)⟩⟩,⟨⟨(R Z298 u66 66),(R u29 Z1236 29),(R (R Z2219 u111 111) u123 123),Z3619⟩,⟨Z522,Z1429,(R u34 (R u18 Z2561 18) 34),Z3841⟩,⟨(R u80 Z752 80),Z1770,(R (R Z2883 u55 55) u64 64),Z3950⟩,⟨(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),Z3339,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4112,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1089 18),Z2053,Z3462⟩,⟨Z335,(R u82 Z1329 82),Z2265,Z3706⟩,⟨Z555,(R u29 Z1506 29),Z2654,Z3884⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),(R u57 Z2969 57),Z3979⟩⟩,⟨⟨⟨Z172,Z4154,Z172,Z172⟩,Z1182,(R u34 Z2128 34),Z3538⟩,⟨(R u1 Z408 1),(R (R Z1392 u95 95) u123 123),(R u48 Z2342 48),Z3784⟩,⟨Z618,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2697,Z3912⟩,⟨Z917,(R (R Z1901 u97 97) u117 117),Z3117,Z4006⟩⟩,⟨⟨(R u65 Z232 65),Z1208,Z2179,Z3589⟩,⟨Z478,Z1412,(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3816⟩,⟨Z681,(R u98 Z1739 98),(R u62 Z2768 62),Z3934⟩,⟨(R Z969 u87 87),Z1955,Z3317,(R Z4030 u87 87)⟩⟩,⟨⟨Z307,(R u57 (R u29 Z1248 29) 57),(R u48 Z2224 48),Z3635⟩,⟨Z529,Z1439,(R u98 (R u82 Z2587 82) 98),Z3860⟩,⟨(R u80 Z805 80),Z1789,(R (R Z2906 u119 119) u128 128),(R Z3956 u117 117)⟩,⟨Z1023,(R (R Z2010 u111 111) u119 119),Z3375,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4081,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u29 Z1038 29),(R u48 Z2020 48),Z3399⟩,⟨Z315,(R u18 Z1290 18),(R u48 Z2235 48),Z3644⟩,⟨Z536,(R u29 Z1455 29),(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨(R u80 Z814 80),(R Z1795 u97 97),(R u57 Z2920 57),(R Z3963 u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4120,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1119 82),Z2064,Z3488⟩,⟨(R Z352 u87 87),(R (R Z1363 u31 31) u59 59),(R Z2274 u112 112),Z3726⟩,⟨Z560,(R u62 Z1513 62),Z2670,Z3897⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),(R (R Z3013 u121 121) u126 126),Z3987⟩⟩,⟨⟨(R u1 Z195 1),Z1188,(R u98 Z2148 98),Z3545⟩,⟨(R u1 Z426 1),Z1398,(R u109 Z2364 109),Z3792⟩,⟨(R u29 Z632 29),(R u34 (R u1 Z1666 1) 34),(R (R Z2721 u55 55) u61 61),Z3919⟩,⟨Z935,(R u34 Z1916 34),(R (R Z3122 u123 123) u128 128),Z4013⟩⟩,⟨⟨(R Z272 u2 2),Z1226,(R Z2196 u59 59),Z3596⟩,⟨Z512,Z1420,(R u57 Z2499 57),Z3829⟩,⟨Z722,Z1752,Z2859,Z3941⟩,⟨(R u18 Z981 18),(R Z1979 u55 55),Z3325,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4099,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1071 u87 87) u93 93) u117 117),(R u48 Z2029 48),Z3439⟩,⟨Z320,(R u18 Z1303 18),(R u48 Z2242 48),Z3670⟩,⟨Z545,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3876⟩,⟨(R (R u80 Z825 80) u112 112),(R u34 Z1801 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3969⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4143 u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1130,(R u109 Z2091 109),Z3496⟩,⟨(R Z379 u16 16),Z1370,(R u125 (R u109 Z2319 109) 125),Z3760⟩,⟨Z575,Z1540,Z2679,Z3901⟩,⟨(R u82 Z906 82),Z1855,Z3087,Z3994⟩⟩,⟨⟨(R u1 Z207 1),Z1192,(R u98 Z2157 98),Z3575⟩,⟨(R u65 Z446 65),Z1402,(R u63 (R u48 Z2392 48) 63),Z3800⟩,⟨(R u109 Z648 109),(R u34 Z1715 34),Z2753,Z3923⟩,⟨Z940,(R u98 Z1932 98),(R u62 Z3196 62),(R Z4020 u87 87)⟩⟩,⟨⟨Z281,(R Z1230 u87 87),Z2211,Z3616⟩,⟨Z518,Z1426,(R u34 (R u18 Z2551 18) 34),Z3833⟩,⟨(R (R Z748 u16 16) u31 31),Z1766,Z2878,Z3946⟩,⟨(R u82 Z997 82),Z1985,Z3333,(R Z4045 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4108,Z88,Z88⟩,(R u18 Z1081 18),Z2043,Z3456⟩,⟨Z330,(R u82 Z1322 82),Z2257,Z3688⟩,⟨Z550,(R u29 Z1502 29),Z2647,Z3881⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),Z2965,Z3975⟩⟩,⟨⟨⟨Z139,Z4149,Z139,Z139⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2114 u97 97) u121 121),Z3506⟩,⟨(R u80 Z399 80),(R (R Z1389 u95 95) u123 123),(R (R u109 Z2324 109) u111 111),Z3764⟩,⟨(R u80 Z598 80),(R (R Z1628 u31 31) u64 64),Z2690,Z3907⟩,⟨(R u82 Z912 82),(R u109 Z1880 109),(R (R Z3094 u59 59) u64 64),Z4003⟩⟩,⟨⟨(R u65 Z221 65),Z1200,Z2170,Z3581⟩,⟨(R u65 Z452 65),Z1407,(R u48 Z2440 48),Z3806⟩,⟨(R u109 Z659 109),(R u98 Z1735 98),(R u62 Z2761 62),Z3929⟩,⟨Z963,(R u98 Z1943 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z4027 u87 87)⟩⟩,⟨⟨Z300,(R u57 Z1239 57),(R (R Z2221 u111 111) u123 123),Z3620⟩,⟨Z524,Z1430,(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨(R u80 Z755 80),Z1777,(R (R Z2884 u55 55) u64 64),Z3953⟩,⟨(R u82 Z1009 82),(R Z2006 u111 111),Z3341,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4116,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1095 18),Z2056,Z3463⟩,⟨Z341,(R u82 Z1332 82),Z2269,Z3716⟩,⟨Z556,(R u62 (R u29 Z1507 29) 62),Z2655,Z3885⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),(R u62 (R u57 Z2971 57) 62),(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4156,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1184,(R u34 Z2132 34),Z3539⟩,⟨(R u1 Z417 1),(R (R Z1393 u95 95) u123 123),(R u62 (R u48 Z2343 48) 62),Z3786⟩,⟨(R u29 Z621 29),(R u80 Z1644 80),Z2699,(R Z3913 u117 117)⟩,⟨Z922,Z1905,(R (R Z3118 u123 123) u128 128),(R Z4007 u117 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1222,(R Z2191 u59 59),Z3591⟩,⟨Z492,Z1413,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3823⟩,⟨Z690,(R u98 Z1742 98),Z2776,(R Z3935 u117 117)⟩,⟨(R u18 Z971 18),Z1958,Z3318,(R Z4032 u87 87)⟩⟩,⟨⟨Z308,(R u57 Z1251 57),(R u48 Z2228 48),Z3637⟩,⟨Z530,Z1441,Z2594,Z3861⟩,⟨(R u80 Z806 80),Z1790,(R (R Z2907 u119 119) u128 128),Z3957⟩,⟨(R u29 Z1025 29),Z2011,Z3380,(R Z4074 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
