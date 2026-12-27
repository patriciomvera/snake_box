import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s1091260 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 103366643761306) (lf 130307900154029) (lf 15705071722)) (node (lf 47832447000599) (lf 129207314768011) (lf 139104597410012) (lf 47832447000599)) (node (lf 56628540203047) (lf 1540278906820018198) (lf 3408215) (lf 56628540203047)) (node (lf 132503030849709) (lf 1810641) (lf 119857237147676) (lf 132503030849709))) (node (node (lf 13355901063) (lf 466993) (lf 132507192074449) (lf 14630559834)) (node (lf 6107144219) (lf 15906480269) (lf 3383707) (lf 6107144219)) (node (lf 12416589993) (lf 16711885013) (lf 3506535) (lf 12416589993)) (node (lf 6863008549520194945170) (lf 56631493189671) (lf 15436374118) (lf 6863008549520194945170))) (node (node (lf 9887797121270329483274) (lf 1745101) (lf 134706483585203) (lf 2064613)) (node (lf 14832607389) (lf 1080978823225868432) (lf 3440943) (lf 14832607389)) (node (lf 129204361732267) (lf 122610245066955) (lf 3187075) (lf 129204361732267)) (node (lf 1396146674501828630) (lf 132506789404841) (lf 126455514972206) (lf 1396146674501828630))) (node (node (lf 3422724115) (lf 7047028807) (lf 9298276040563618513076) (lf 3422724115)) (node (lf 1400995) (lf 8929206034056162730178) (lf 3522875) (lf 1400995)) (node (lf 15906218125) (lf 14832803997) (lf 95667712540696) (lf 15906218125)) (node (lf 101717107875993) (lf 130307900334283) (lf 117660227125306) (lf 101717107875993)))) (node (node (node (lf 1597575) (lf 4094124061) (lf 139104127393965) (lf 2031811)) (node (lf 118209782161559) (lf 1679437) (lf 1139544861982818492) (lf 118209782161559)) (node (lf 127005875364007) (lf 999917878962176198) (lf 3539287) (lf 127005875364007)) (node (lf 132503030800529) (lf 63229100089443) (lf 16107405340) (lf 132503030800529))) (node (node (lf 756688309946753158) (lf 680003) (lf 1085498367919587536) (lf 16107913306)) (node (lf 102814874558611) (lf 183623811121166) (lf 3522845) (lf 102814874558611)) (node (lf 15637881001) (lf 14564270233) (lf 3457387) (lf 15637881001)) (node (lf 8929061901273685835922) (lf 1612345298024710182) (lf 16241279011) (lf 8929061901273685835922))) (node (node (lf 1171471) (lf 1630279) (lf 134156727763122) (lf 16644882534)) (node (lf 19193348118) (lf 63228026200147) (lf 3309875) (lf 19193348118)) (node (lf 6862972516324592599178) (lf 999919527894007962) (lf 10939924496) (lf 6862972516324592599178)) (node (lf 101717107859607) (lf 136905372803241) (lf 16644423726) (lf 101717107859607))) (node (node (lf 14161191059) (lf 13490512009) (lf 136905641238745) (lf 14161191059)) (node (lf 1384611) (lf 7852433491) (lf 3522881) (lf 1384611)) (node (lf 1360113478899417126) (lf 9298154428528259072156) (lf 126454038577176) (lf 1360113478899417126)) (node (lf 136901614182553) (lf 1071986469458690250) (lf 128655343566906) (lf 136901614182553)))) (node (node (node (lf 1335443) (lf 103916399599773) (lf 16175194343) (lf 14362124374)) (node (lf 963870386017198226) (lf 7315496973) (lf 3187075) (lf 963870386017198226)) (node (lf 8486285992611741450374) (lf 1777753) (lf 3490139) (lf 8486285992611741450374)) (node (lf 32439284424723) (lf 8929278099347788546210) (lf 11678277678) (lf 32439284424723))) (node (node (lf 11476770955) (lf 1859779) (lf 1085497268139327664) (lf 15436914790)) (node (lf 837755303000948874) (lf 1513254010118275088) (lf 3473695) (lf 837755303000948874)) (node (lf 58827026571307) (lf 1794139) (lf 3482023) (lf 58827026571307)) (node (lf 12685058227) (lf 8781695141208057757862) (lf 2064419) (lf 12685058227))) (node (node (lf 3154239499) (lf 98531217821732469624815622) (lf 136905641320661) (lf 16644915306)) (node (lf 10537345169) (lf 63228026183699) (lf 3473719) (lf 10537345169)) (node (lf 7315234859) (lf 14832853205) (lf 13087408144) (lf 7315234859)) (node (lf 101167352037526) (lf 9150634525732254580904) (lf 119858981978166) (lf 101167352037526))) (node (node (lf 14161240211) (lf 15638012041) (lf 136905574121656) (lf 14161240211)) (node (lf 1482925) (lf 14832836821) (lf 3293509) (lf 1482925)) (node (lf 1071953480082866342) (lf 14967087321) (lf 16644243480) (lf 1071953480082866342)) (node (lf 1414163272303001642) (lf 1071985919098699946) (lf 16912957498) (lf 1414163272303001642)))) (node (node (node (lf 2617368583) (lf 139100905906333) (lf 16040911023) (lf 16107880534)) (node (lf 14563877015) (lf 14832771277) (lf 3449251) (lf 14563877015)) (node (lf 7046832169) (lf 14564384969) (lf 3514795) (lf 7046832169)) (node (lf 133603213615283) (lf 1908965) (lf 1597603) (lf 133603213615283))) (node (node (lf 13624270987) (lf 1745091) (lf 1666395641519685682) (lf 16242221170)) (node (lf 10478164998020038606860) (lf 16174948553) (lf 3309861) (lf 10478164998020038606860)) (node (lf 58827026554891) (lf 1558295504352788506) (lf 3506547) (lf 58827026554891)) (node (lf 16443220149) (lf 1908841) (lf 13087653934) (lf 16443220149))) (node (node (lf 1187857) (lf 963880284776317062) (lf 139104933028053) (lf 2064624)) (node (lf 10470228112) (lf 133604958691475) (lf 3391803) (lf 10470228112)) (node (lf 12685025453) (lf 139103053766869) (lf 16107307024) (lf 12685025453)) (node (lf 3825655849) (lf 1630362445917274154) (lf 16107618358) (lf 3825655849))) (node (node (lf 954862087519248530) (lf 7181393995) (lf 139104664527069) (lf 954862087519248530)) (node (lf 1368103) (lf 48934106587207) (lf 3457359) (lf 1368103)) (node (lf 1450033) (lf 1827033) (lf 100066027552796) (lf 1450033)) (node (lf 103916399648923) (lf 132507057873101) (lf 14631329882) (lf 103916399648923))))) (node (node (node (node (lf 1138823) (lf 846779546229620890) (lf 139104396091597) (lf 1966147)) (node (lf 3691175955) (lf 981896882577490058) (lf 139104597409980) (lf 3691175955)) (node (lf 100617059377319) (lf 122610110882003) (lf 3424599) (lf 100617059377319)) (node (lf 132503030849705) (lf 1777873) (lf 15369207836) (lf 132503030849705))) (node (node (lf 13356032135) (lf 175925887434800) (lf 132507191877809) (lf 15369715802)) (node (lf 50031738724379) (lf 8707854109071898132620) (lf 3178765) (lf 50031738724379)) (node (lf 11879653513) (lf 14564368537) (lf 3309929) (lf 11879653513)) (node (lf 8929061901273753084066) (lf 1612345848116297798) (lf 15704809578) (lf 8929061901273753084066))) (node (node (lf 95118293049483) (lf 1876173) (lf 133605898215603) (lf 128658296356966)) (node (lf 8117414155484147122316) (lf 1728595) (lf 3457327) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 999920078253867210) (lf 3416479) (lf 129205167038635)) (node (lf 1396146674501730326) (lf 136904835915977) (lf 128654538260526) (lf 1396146674501730326))) (node (node (lf 3422773267) (lf 14027399367) (lf 9150688575524852891828) (lf 3422773267)) (node (lf 1466531) (lf 8043744303020015894674) (lf 3350935) (lf 1466531)) (node (lf 8707709976289488486540) (lf 16980353229) (lf 100065759117336) (lf 8707709976289488486540)) (node (lf 136901614297257) (lf 130307900334251) (lf 119859250413626) (lf 136901614297257)))) (node (node (node (lf 1204363) (lf 4094074909) (lf 8855504637150434525356) (lf 2064451)) (node (lf 118209782145171) (lf 5436448843) (lf 1958111) (lf 118209782145171)) (node (lf 127005875298439) (lf 999917878962176150) (lf 3391835) (lf 127005875298439)) (node (lf 1080961228892078224) (lf 133606435250403) (lf 133051376877596) (lf 1080961228892078224))) (node (node (lf 900812294115631238) (lf 1630403) (lf 1085498367919587504) (lf 133055537627226)) (node (lf 120407060603019) (lf 183623408467982) (lf 3359007) (lf 120407060603019)) (node (lf 15637749897) (lf 16711884953) (lf 3539307) (lf 15637749897)) (node (lf 4094074931) (lf 128108608643271) (lf 16241680498) (lf 4094074931))) (node (node (lf 3154255887) (lf 5839069255) (lf 133605831098546) (lf 16913317990)) (node (lf 19193348110) (lf 63228026216531) (lf 3359031) (lf 19193348110)) (node (lf 8633859947400709554314) (lf 1810525) (lf 95667175669776) (lf 8633859947400709554314)) (node (lf 101167352135846) (lf 132506789159081) (lf 16912859182) (lf 101167352135846))) (node (node (lf 12013723795) (lf 14564335817) (lf 136905641238713) (lf 12013723795)) (node (lf 1417385) (lf 14564368595) (lf 3547567) (lf 1417385)) (node (lf 1360113478899417102) (lf 1827035) (lf 128653061865496) (lf 1360113478899417102)) (node (lf 833265998702641304) (lf 1071986469458690218) (lf 16107651130) (lf 833265998702641304)))) (node (node (node (lf 1597587) (lf 139100906021037) (lf 16175194287) (lf 15369683030)) (node (lf 10330573028832560988180) (lf 14027432139) (lf 3293443) (lf 10330573028832560988180)) (node (lf 8486322021408760414342) (lf 48934106603545) (lf 3539291) (lf 8486322021408760414342)) (node (lf 63225878470707) (lf 860261) (lf 12215148598) (lf 63225878470707))) (node (node (lf 13624254603) (lf 11953940565911115726914) (lf 1990771) (lf 15705350250)) (node (lf 981870491076804746) (lf 16174948557) (lf 3490079) (lf 981870491076804746)) (node (lf 58827831877675) (lf 1558296054712647754) (lf 3391859) (lf 58827831877675)) (node (lf 16443154611) (lf 1044962122311188646) (lf 2064547) (lf 16443154611))) (node (node (lf 3154239495) (lf 127008023060679) (lf 136905641320629) (lf 16913350762)) (node (lf 1286297) (lf 120410953392339) (lf 3506487) (lf 1286297)) (node (lf 11879686315) (lf 14832853197) (lf 117657408552976) (lf 11879686315)) (node (lf 100617260679318) (lf 1925227) (lf 15369420854) (lf 100617260679318))) (node (node (lf 14161436819) (lf 8560262142083443769480) (lf 136905573990584) (lf 14161436819)) (node (lf 1876141) (lf 16443449557) (lf 3342663) (lf 1876141)) (node (lf 1071953480082866318) (lf 14967087313) (lf 16912678936) (lf 1071953480082866318)) (node (lf 1414163272303001626) (lf 1941613) (lf 14362001475) (lf 1414163272303001626)))) (node (node (node (lf 4764852231) (lf 851282596235411612) (lf 1080995317913796782) (lf 133055269191766)) (node (lf 7969822186296669536392) (lf 15906513101) (lf 3482023) (lf 7969822186296669536392)) (node (lf 11879653543) (lf 16711885015) (lf 3408231) (lf 11879653543)) (node (lf 133603213631667) (lf 1941733) (lf 14362001443) (lf 133603213631667))) (node (node (lf 11476885643) (lf 1679561) (lf 1666395090623021106) (lf 2031717)) (node (lf 12684861595) (lf 14027399313) (lf 3326245) (lf 12684861595)) (node (lf 58827831861259) (lf 122610379350227) (lf 3539315) (lf 58827831861259)) (node (lf 16443154581) (lf 1621353596925313064) (lf 117659421818926) (lf 16443154581))) (node (node (lf 11879456909) (lf 1035937878814244998) (lf 139104933028021) (lf 16644980850)) (node (lf 352291) (lf 133605361377491) (lf 3440955) (lf 352291)) (node (lf 11879686285) (lf 139103053766861) (lf 133050571571216) (lf 11879686285)) (node (lf 3825655833) (lf 1630361895557480490) (lf 16644489270) (lf 3825655833))) (node (node (lf 1237015) (lf 6107521035) (lf 139104664527037) (lf 1237015)) (node (lf 30239724216359) (lf 1540279456911474758) (lf 3490127) (lf 30239724216359)) (node (lf 3288719405) (lf 1827025) (lf 102265050841116) (lf 3288719405)) (node (lf 102816351084699) (lf 132507057873069) (lf 1597541) (lf 102816351084699))))) (node (node (node (node (lf 1204359) (lf 102816283967642) (lf 139104396091565) (lf 1966275)) (node (lf 5838921751) (lf 1053954476615417994) (lf 139104597278908) (lf 5838921751)) (node (lf 127005338443943) (lf 119311441748167) (lf 3473751) (lf 127005338443943)) (node (lf 132503030849681) (lf 122060556402896) (lf 126454307012636) (lf 132503030849681))) (node (node (lf 7305658333200028598407) (lf 581699) (lf 132507057856721) (lf 126458467762266)) (node (lf 6107127827) (lf 183623811153990) (lf 3424537) (lf 6107127827)) (node (lf 15637815465) (lf 136903762026649) (lf 3391851) (lf 15637815465)) (node (lf 8929043885775664726162) (lf 1612345848116297766) (lf 1966115) (lf 8929043885775664726162))) (node (node (lf 918828891648401546) (lf 1876181) (lf 134156727894226) (lf 16108011622)) (node (lf 1812127759) (lf 50033618231379) (lf 3506479) (lf 1812127759)) (node (lf 129205167055019) (lf 999920078253867162) (lf 3383707) (lf 129205167055019)) (node (lf 1396146124410372118) (lf 136904835915945) (lf 16107552814) (lf 1396146124410372118))) (node (node (lf 10403094675) (lf 14564270279) (lf 9298262528114529304756) (lf 10403094675)) (node (lf 1859747) (lf 8929188018558074372242) (lf 3375425) (lf 1859747)) (node (lf 1433647) (lf 14832738461) (lf 117657945423896) (lf 1433647)) (node (lf 136901614297241) (lf 131407411962027) (lf 15369453626) (lf 136901614297241)))) (node (node (node (lf 1335435) (lf 103916399665309) (lf 9298226494919463764140) (lf 2064579)) (node (lf 118209782145159) (lf 7315497035) (lf 1949918) (lf 118209782145159)) (node (lf 6715398561535624495238) (lf 999917878962077846) (lf 3440987) (lf 6715398561535624495238)) (node (lf 1466419) (lf 8634112179769926238370) (lf 16644276252) (lf 1466419))) (node (node (lf 1812062219) (lf 1663171) (lf 1085498367919390896) (lf 16644784218)) (node (lf 120409073885339) (lf 1712209) (lf 3408159) (lf 120409073885339)) (node (lf 1400875) (lf 136903761928345) (lf 3178861) (lf 1400875)) (node (lf 3557187605) (lf 1071984270166999238) (lf 2031651) (lf 3557187605))) (node (node (lf 139279) (lf 6912925767) (lf 2007157) (lf 16108044394)) (node (lf 19193315342) (lf 50033618214931) (lf 3408183) (lf 19193315342)) (node (lf 8633913990596238000266) (lf 51133398229021) (lf 100065222246416) (lf 8633913990596238000266)) (node (lf 101167352135830) (lf 136904835670185) (lf 13087719478) (lf 101167352135830))) (node (node (lf 14161207443) (lf 15638077641) (lf 136905641107641) (lf 14161207443)) (node (lf 1482921) (lf 14832804051) (lf 3178821) (lf 1482921)) (node (lf 1360113478899384334) (lf 1827031) (lf 16107372568) (lf 1360113478899384334)) (node (lf 1531963) (lf 1071986469458493610) (lf 133053390143546) (lf 1531963)))) (node (node (node (lf 873787397950750854) (lf 139100906021021) (lf 16040943847) (lf 126458199326806)) (node (lf 10330573028832560988168) (lf 14832738507) (lf 3326211) (lf 10330573028832560988168)) (node (lf 1384489) (lf 14564384981) (lf 3244381) (lf 1384489)) (node (lf 92487031301390908245950482) (lf 893029) (lf 12483584058) (lf 92487031301390908245950482))) (node (node (lf 10403045515) (lf 1646787) (lf 1666395641519816786) (lf 1966181)) (node (lf 1286173) (lf 14027432081) (lf 3522847) (lf 1286173)) (node (lf 32438747488267) (lf 1558296054712647706) (lf 3424627) (lf 32438747488267)) (node (lf 12685090997) (lf 1071984270166769830) (lf 100067235512366) (lf 12685090997))) (node (node (lf 122887) (lf 118210990497927) (lf 139104664576213) (lf 16242311282)) (node (lf 1286289) (lf 133605092925651) (lf 3522871) (lf 1286289)) (node (lf 12684992683) (lf 16980353243) (lf 15369109520) (lf 12684992683)) (node (lf 1515577) (lf 1630362445917470794) (lf 126456051843126) (lf 1515577))) (node (node (lf 29139004497941) (lf 1663051) (lf 136904768684216) (lf 29139004497941)) (node (lf 1876149) (lf 16443482325) (lf 3408207) (lf 1876149)) (node (lf 1071953480082833550) (lf 1827037) (lf 10940022812) (lf 1071953480082833550)) (node (lf 1414163272302936090) (lf 1639370194458083372) (lf 14362894422) (lf 1414163272302936090)))) (node (node (node (lf 11208351879) (lf 1135011022027194524) (lf 132507192107217) (lf 16644751446)) (node (lf 1269787) (lf 14027432077) (lf 3514795) (lf 1269787)) (node (lf 12416524455) (lf 14564384921) (lf 3424615) (lf 12416524455)) (node (lf 133602945163411) (lf 2007269) (lf 14362632278) (lf 133602945163411))) (node (node (lf 13624369291) (lf 1745097) (lf 134706483716307) (lf 2031845)) (node (lf 14832345243) (lf 132505178546321) (lf 3309867) (lf 14832345243)) (node (lf 90067113590792198824411146) (lf 121510733439179) (lf 3252619) (lf 90067113590792198824411146)) (node (lf 31339772698647) (lf 136905372803303) (lf 119858445107246) (lf 31339772698647))) (node (node (lf 7674638247921714299016) (lf 1035945575395639430) (lf 136905641074869) (lf 16913416306)) (node (lf 417827) (lf 120410953375891) (lf 3473723) (lf 417827)) (node (lf 15906250925) (lf 139103053766813) (lf 16644177936) (lf 15906250925)) (node (lf 3825639449) (lf 131407546245323) (lf 16912924726) (lf 3825639449))) (node (node (lf 3691192343) (lf 129207314784459) (lf 139104664395965) (lf 3691192343)) (node (lf 56628003282983) (lf 1540279456911474710) (lf 3539279) (lf 56628003282983)) (node (lf 3288719401) (lf 14832836817) (lf 13087506460) (lf 3288719401)) (node (lf 103366643826858) (lf 139104127639757) (lf 1876163) (lf 103366643826858))))) (node (node (node (node (lf 1335431) (lf 1548349) (lf 132507057627309) (lf 16241942642)) (node (lf 118207768879239) (lf 1053962173196812426) (lf 139104060407996) (lf 118207768879239)) (node (lf 127005875314855) (lf 119311441748119) (lf 3490135) (lf 127005875314855)) (node (lf 132503030833297) (lf 1859683) (lf 128653330300956) (lf 132503030833297))) (node (node (lf 13745036271623) (lf 614467) (lf 132507057856689) (lf 128657491050586)) (node (lf 6107389979) (lf 183623811153934) (lf 3522841) (lf 6107389979)) (node (lf 12416524425) (lf 16711885001) (lf 3441003) (lf 12416524425)) (node (lf 8929061900174174208146) (lf 1612345848116068390) (lf 1966243) (lf 8929061900174174208146))) (node (node (lf 918828892453707914) (lf 1026937276964864194) (lf 134156727894194) (lf 133056342933606)) (node (lf 157231907782670) (lf 63227757764691) (lf 3522863) (lf 157231907782670)) (node (lf 129205167022219) (lf 999920078253801626) (lf 85771570872336) (lf 129205167022219)) (node (lf 101717107957911) (lf 136905372803273) (lf 133052584837166) (lf 101717107957911))) (node (node (lf 12013707411) (lf 15638012103) (lf 9298276040562678857908) (lf 12013707411)) (node (lf 10773348927599370633250) (lf 8929206032956583854226) (lf 3473729) (lf 10773348927599370633250)) (node (lf 25841409253391) (lf 16980353181) (lf 15369175064) (lf 25841409253391)) (node (lf 136901614280857) (lf 131407411765419) (lf 126456320278586) (lf 136901614280857)))) (node (node (node (lf 1597579) (lf 139100906021045) (lf 16175194347) (lf 119861129461846)) (node (lf 819738705199775878) (lf 5436448781) (lf 3162371) (lf 819738705199775878)) (node (lf 8486322024707362447522) (lf 999917328870719638) (lf 3473755) (lf 8486322024707362447522)) (node (lf 32439284441139) (lf 8929260084949279064226) (lf 16912711708) (lf 32439284441139))) (node (node (lf 2885804043) (lf 1728707) (lf 1085498367650955440) (lf 16913219674)) (node (lf 120409073868939) (lf 5436448785) (lf 3440927) (lf 120409073868939)) (node (lf 32438747504683) (lf 9150562459341049888920) (lf 3342701) (lf 32438747504683)) (node (lf 12416622771) (lf 1071984270166999206) (lf 2031779) (lf 12416622771))) (node (node (lf 3154255887) (lf 5839052807) (lf 139104933028083) (lf 133056611369066)) (node (lf 157231907782670) (lf 63227757748243) (lf 3424567) (lf 157231907782670)) (node (lf 1417261) (lf 1567303803253391388) (lf 102264245534736) (lf 1417261)) (node (lf 828762948696850582) (lf 8855486620552901755048) (lf 117659958689846) (lf 828762948696850582))) (node (node (lf 12013756563) (lf 15638143177) (lf 136905574121688) (lf 12013756563)) (node (lf 1876137) (lf 16443416787) (lf 3227973) (lf 1876137)) (node (lf 792729753094504590) (lf 14967070935) (lf 133051108442136) (lf 792729753094504590)) (node (lf 32439015923739) (lf 1062978719843958954) (lf 16644522042) (lf 32439015923739)))) (node (node (node (lf 1543626759) (lf 139100905971869) (lf 16040943791) (lf 128657222615126)) (node (lf 12416393367) (lf 15906480331) (lf 3350935) (lf 12416393367)) (node (lf 7046766631) (lf 136903762043093) (lf 3318163) (lf 7046766631)) (node (lf 133602945179827) (lf 1876195) (lf 1597475) (lf 133602945179827))) (node (node (lf 11476787339) (lf 1679555) (lf 1666395641519816754) (lf 1966309)) (node (lf 10478164998020038606868) (lf 132505178579089) (lf 3178789) (lf 10478164998020038606868)) (node (lf 58827831894059) (lf 1558296054712582170) (lf 3473779) (lf 58827831894059)) (node (lf 16443187381) (lf 1071983720075411622) (lf 102266258800686) (lf 16443187381))) (node (node (lf 385039) (lf 1035945575462789314) (lf 139104664576181) (lf 2031856)) (node (lf 1253521) (lf 133605361361107) (lf 3359035) (lf 1253521)) (node (lf 15906218155) (lf 14832853149) (lf 126453501706256) (lf 15906218155)) (node (lf 3825655861) (lf 1630362445917470762) (lf 128655075131446) (lf 3825655861))) (node (node (lf 954862087250813074) (lf 6107537483) (lf 1121530463204868280) (lf 954862087250813074)) (node (lf 1026919682631073954) (lf 16443416725) (lf 3440975) (lf 1026919682631073954)) (node (lf 1071952929991475342) (lf 14967054545) (lf 95667980976156) (lf 1071952929991475342)) (node (lf 103916399648939) (lf 139104396091627) (lf 14630469699) (lf 103916399648939)))) (node (node (node (lf 11208417415) (lf 499769) (lf 132507192107185) (lf 16913186902)) (node (lf 3959660571) (lf 15906611405) (lf 3547567) (lf 3959660571)) (node (lf 15637749927) (lf 136903762043081) (lf 3457383) (lf 15637749927)) (node (lf 133603213598867) (lf 1892455) (lf 14631067738) (lf 133603213598867))) (node (node (lf 13624500363) (lf 1876169) (lf 134706483716275) (lf 2064485)) (node (lf 121508719730843) (lf 16174948497) (lf 3408175) (lf 121508719730843)) (node (lf 102816082665643) (lf 121510733439131) (lf 3449251) (lf 102816082665643)) (node (lf 1396146674501828646) (lf 132506789404873) (lf 15369355310) (lf 1396146674501828646))) (node (node (lf 1543675923) (lf 1646665) (lf 139104664330421) (lf 2064632)) (node (lf 1368227) (lf 133605092909203) (lf 3506491) (lf 1368227)) (node (lf 15906349229) (lf 16980353237) (lf 16912613392) (lf 15906349229)) (node (lf 136901614297269) (lf 131407546245291) (lf 13087752250) (lf 136901614297269))) (node (node (lf 5838675991) (lf 120410282221707) (lf 139104127525053) (lf 5838675991)) (node (lf 30239724199943) (lf 1540279456911376406) (lf 3244369) (lf 30239724199943)) (node (lf 3288719377) (lf 1810649) (lf 117658213859356) (lf 3288719377)) (node (lf 103366643826842) (lf 139104127639725) (lf 15436636262) (lf 103366643826842))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91a330c2db0611 0x1514255466384d6 0x199605380c88957 0xeb2274c49f09d1) (w 0x126c28f46678716 0x19ae08e81cc8cd3 0x19b6116823107d1 0x12d2331c2930cc5)) (q (w 0x66c0fe44b5893e 0x130c29884b08cdf 0x19ce05380ca8ce3 0x119a33ac13702d5) (w 0x9ac1864677836e 0xe41f6467984c6 0x5040c083fb02e6 0x19ee0d781a08073))) (q (q (w 0x10a2260c4c102d9 0x130c0b6467d87ee 0x334258867f8936 0x1a0e29e84ee8d03) (w 0x11ba342c40f0919 0x1a261238687878e 0x13ea345c53109f1 0x126426744fb8a32)) (q (w 0x133e24e84de8933 0x12b4346c54309b1 0x133e26785108d1f 0x167e2fc859f0029) (w 0x16562ef85950029 0x1a461b1835f048d 0x139a261c49b0985 0x86c24144e78cfe)))) (q (q (q (w 0x3cc07a839b073a 0x8b411783428cff 0x13942a284ca8d27 0xe6c1ce84808997) (w 0x1a5629f85028a8b 0x1a6617f8697895e 0x142234dc499095d 0x164c00a469d893e)) (q (w 0x127c26345938b9a 0x173634a84f6898f 0x12ca1adc35b048d 0x47c07b449d893a) (w 0x128426b81f28967 0x167407b44a189ca 0xe7424144d78c26 0x16cc07b459d8736))) (q (q (w 0x125c25d45b38c82 0xdac246449781ce 0x1a7e22784728977 0xdb424646a18656) (w 0xe7422984b28d47 0x12ce06f847308ea 0xc3a16ec2dd0615 0x1332352c22b045e)) (q (w 0x7140f986a78d1a 0x1aae22784468d53 0x142a356c38b07d5 0x1ac628086af8a86) (w 0x1a4412382b30709 0x11cc23a8459078e 0x192c1de86588d67 0x1ade20c848c8d6b))))) (q (q (q (q (w 0x12c235cc44f08dd 0x1af615486bb8d16 0x1afe30c83bd0c29 0x1a7626a869d05fd) (w 0x332360c6690a09 0x1b162dd86c38d32 0x163a363c53f09ed 0x8242f646c98412)) (q (w 0x16e400a46cb8b16 0xe7422246cd8b22 0x101c21446cf872e 0x44606f81108da3) (w 0x11c2369c11f085d 0x10ba36ac399073a 0xfb236bc26b04de 0x14d236cc15502be))) (q (q (w 0x1b7626d86db8a7e 0x1032087c11d021d 0x6d40ff46df8736 0x5540a546e1835e) (w 0x123a0a5c1ff040a 0x425b85418a82 0x4c409c84b781ce 0x4e62a185328263)) (q (w 0x123e248848f0001 0x12460f886a70389 0x136425fc543097d 0x14ce0ed857089b3) (w 0x1b8e2f781370b91 0xe3a24fc49f09c1 0x13421c7c0e5072e 0x113421b449b8936)))) (q (q (q (w 0x1b96226848089c3 0x1202353c6a7037d 0xd641ad46e787ee 0xd6e26581c086b3) (w 0x132e21a83f30dc9 0x14a2374c33f0401 0x1bb626e86eb8a62 0x1bbe24381b90901)) (q (w 0x1bc60aa815902e5 0x7ca24dc49b0a3d 0x4dc1ec451f8326 0xf6437681f48de7) (w 0x150c29246ed826e 0x149a37bc4cd0deb 0x10d41ea85350a7e 0x1be61df84288a6b))) (q (q (w 0x121a25fc4bf0a49 0x8bc1a4452585ea 0x3840a546fb845a 0x5fc2ac414b840a) (w 0xb6c1a446fd8b8a 0x1c0629f851c8dff 0xd1a335c66b0221 0xd4c123470386a6)) (q (w 0x1c1e1a983428e0b 0xd12384c2f1048d 0x4941e8470b852a 0x91a386c429085a) (w 0x91a387c3150632 0xe14186829304c6 0x1c4e19382468e23 0x119238ac2ed048d)))))) (q (q (q (q (q (w 0x1c5e2378475036e 0x13021a8c3510e09 0x130608083a50e02 0xf5238cc12103d5) (w 0x126c0e144cb8996 0x1134237449b874e 0x1c760d781ea8e37 0x11bc2398129079d)) (q (w 0x19ae33581d28e3f 0x8cc000854109d9 0x106420b838c89db 0x63c0c884b68a83) (w 0x11f40dc8466831f 0x3a607480148323 0x74a233c2b9048d 0x66c10244b78336))) (q (q (w 0x1c8e17984808e43 0x9621c6c3970719 0xbd4222472584ca 0x1ca61aa84848e4f) (w 0x1cae237812908e5 0xd22356c4150d59 0x1fc06443498e16 0x150e2a184ac8e17)) (q (w 0x1cb613b827b09d9 0xa12397c38b0889 0x1cc61a28343007a 0x1cce0e0869b0199) (w 0x8f41c280d50581 0xa7c20647358482 0xf6c0f7843a881b 0x1cde1de842e83df)))) (q (q (q (w 0x1994285c5430a15 0x13fa2a1c0a7066e 0x13b2341c2330d06 0x91a166c2cd058a) (w 0x1c4a191c3290646 0xacc23343298642 0x9e4050833688cf 0x10a40ae840c89db)) (q (w 0x14c42874713885e 0xf6c19985298a52 0x27c064473984f2 0x10d428c85388e77) (w 0x66c223473d8a22 0x32434d81c08e7f 0xbf434b80cc8d37 0x1a6634c80c88e83))) (q (q (w 0xeba3a1c1470e41 0x4423a2c1070782 0xab41c247478236 0x1d2e212846e8e93) (w 0x1352283c5190a0d 0x8418544d589d6 0x12bc06440218612 0x1c7a281c5030a7e)) (q (w 0x1d362dc85bf0652 0x1d3e010825b0611 0x4423a8c31b0709 0x1d4e0e581cd003e) (w 0x3223aac2ef0e3d 0xa6c1c24757810a 0xc6c1238759853e 0xca43aa475b85aa))))) (q (q (q (q (w 0x1d2c1c24755848e 0x17141fb85ca8ebb 0xebc08e84748ebf 0x10542464761878a) (w 0x13be27782328ec7 0xeb41d7802304b1 0x1d961de846e8047 0x12023b3c2ef08dd)) (q (w 0xc6c3a74769889e 0x1c1e13e87068ed7 0x152a3b6c11f079d 0x13c4119476f809a) (w 0xea408b83ba8467 0x1a142e241178746 0x10a41e480f689e3 0xa5414c81b10db2))) (q (q (w 0x113c3b484490906 0x1d7c2c885cb081e 0x17142df85b9048e 0x1dc4233870c8ee3) (w 0x103c2df85b90ebe 0x12c406547718b8a 0xaa427cc4f90a62 0x1dce04e8531809a)) (q (w 0x1da2288c5190a21 0x1dc43af85cb06be 0x1dc6207870c8a33 0xa0a3bac3150e9d) (w 0x1dde1f583e9007e 0x120228ec6c70a39 0x1de622a86c786be 0x120228cc5190b91)))) (q (q (q (w 0x934152477b8d22 0x7dc0aa81488efb 0x16e425d82828293 0x10a23bfc241007e) (w 0x121c2e54781877a 0x16fc3bf8247052a 0x112c01f81490b72 0x105435683e90b22)) (q (w 0x5263af85190716 0x171228cc04d0195 0x8c41c74591881e 0xe36072838c871f) (w 0x4320d3c0e3034d 0x8bc171410d81be 0x118e1ce846285c7 0xe42232c39d08c9))) (q (q (w 0x8ac12e439181ca 0x95e115825684bb 0x69212cc22b04b1 0x8bc17341a581c6) (w 0x536070814c85cf 0xb82141c22d0505 0x8bc17242e1845e 0x44e06f811285cb)) (q (w 0x96a0d4c0e30351 0xe74230425b8456 0x68e07181a288c3 0x19da0d0c0e30341) (w 0xe6c2054677873a 0xa1611682848817 0x198a143c22d050d 0xe641e74663845a))))))) (q (q (q (q (q (q (w 0xf461cc83d0879f 0x1bfa33dc0e30cf5 0x37c08746ff86de 0x15060728540821f) (w 0x642392c22b0e49 0xdb43a8419185ea 0x94611282508ea3 0x6521c9c3930775)) (q (w 0xe541fa40dd81ba 0x4f606d813c832b 0x1cd201cc4130071 0x36c09843bb86c2) (w 0x89e113872c8263 0x1aca166c2290599 0x124c00043f58daa 0x624a80008927))) (q (q (w 0x1292073c4b901cd 0x13ac25344958a7e 0x129e27584a8894b 0x124a254c53d09dd) (w 0x145c11944938a2e 0x627180008467 0x5206fc0df0029 0x38400a40e581ca)) (q (w 0x38e071801481c3 0x5225cc5a10029 0x169c00a44e38b56 0x13be2ba801489d7) (w 0x5228bc5af0029 0x152400a453d8b46 0x1e00380f6802b 0x3da006c00d01ed)))) (q (q (q (w 0x166407b40118022 0x14fe118838c81ef 0x15021c8c3970721 0xe740c84541872e) (w 0x39611880e48323 0x12e207bc5fd01ed 0x181c27144b98bfe 0x13ae30284ea89c7)) (q (w 0x145a277c57d09dd 0x180429e45178c12 0x562a880148a7b 0x172a2a4c6c10745) (w 0x91c17785518ef6 0x16fc2dc875f0292 0xc0406282aa8aeb 0x114c00840c58672))) (q (q (w 0xe1c1f5844702a6 0xc0428286690746 0x4440e985b5010a 0x1c3421483b9024a) (w 0x9342e282b3085a 0xb8c002806d00e6 0x16fc278836d0b76 0x17040a482c30ebe)) (q (w 0x12ec2c885750482 0x74e3b181118b22 0x6dc24381550021 0x4340e6846b0cee) (w 0x96422383b7023e 0xb8c002806d00e6 0x8c1418241052a 0xfc0e9836d06d6))))) (q (q (q (q (w 0xe2c356841507d2 0x16e43af81490222 0x9e43be41118b7e 0x74e22a85ca8293) (w 0x4442dc838d088a 0x1d54210846e89e3 0xbac17783850b92 0x16fc12384f105da)) (q (w 0x1abc27a44f18b72 0x15f634681f28aeb 0x38a278c4f10919 0x111a2c8c00d000e) (w 0x10b22ccc2e300e6 0x1d6c2a845a1853e 0x16fc2dc807305c6 0x111422385c90482))) (q (q (w 0x13c408885b9071a 0x14036866a8aa3 0x2c038814a8b47 0x169e22785ca8297) (w 0x142c06545ab8b92 0x15462d585508b5f 0xbf22fec24d05f5 0xacc2e2466b80fe)) (q (w 0x1ace2d384448cef 0x702360c04d0199 0x1dba396c08103b6 0x33439d857701aa) (w 0x16d40cd85b700fe 0x169c223818d0e5a 0x19ac28484b509aa 0x16ec2b086b30586)))) (q (q (q (w 0xe143a883110656 0x16e41c685c90cee 0x13c42a883530222 0x15462be84ac89e3) (w 0x1d5a2bbc5cd0555 0x100c386457d8142 0x173617687268b4f 0x19ae22382ef0895)) (q (w 0x172c36384050b21 0x1d343958473035e 0x111416c82eb0b92 0x16fc123866b03a6) (w 0xb6608885b9071a 0x1112359c4f90555 0x4442dc838d0b56 0x16ae3588338871b))) (q (q (w 0x16dc04280a70602 0x1cc2d1814b0b6a 0x9041c682c305c6 0x16f413c824d05b2) (w 0x13c41b6836b0b76 0xb6608885c30b82 0x17141c6c4110919 0x10bc0ae86de89e3)) (q (w 0x142c19c45a38852 0x12140af840a8b6b 0x1d92386c6c70b6f 0x1b4171472788a2) (w 0x4400386cc8e5b 0x13e415346cd801a 0x1cd6050870a89f3 0x72a362c07f0d89)))))) (q (q (q (q (q (w 0xd7c2e5473b8236 0x1d5619087268e9b 0x1d34088870d0b92 0x16fc12385cb03a6) (w 0xb62088c2d90b72 0x100c2e541d389e2 0x17242e283bd0852 0x19dc16c81d30916)) (q (w 0x1b6c27b41118222 0xb4411341d3886a 0xccc288852085a3 0x13c613c824d0746) (w 0xaaa27bc36d0ed5 0x64c34d46778d16 0x7600e80de8d37 0x10d23a6c2330a45))) (q (q (w 0x1bac282475b8272 0x9341c482fb07aa 0x1d9a3afc2cb04f2 0x16dc240476b8842) (w 0x116424045b788b2 0xb0c13a83428edf 0x1dfe12683a28efb 0x118a3c1c1b9090d)) (q (w 0x1b6c28647858372 0x1cf639e83328f0f 0x121a3c4c3b90851 0x1b323c2c4810f0a) (w 0x6c12846cd8b7e 0x94627484fc8037 0x1c8a24bc4970a5d 0x1c8e3c2852f85e2)))) (q (q (q (w 0x1e2e12482c30611 0xc34184806d05cd 0x1e360d981fe80db 0x1e3e13382630851) (w 0x1e46216826d0855 0x6e153801b0549 0xaaa333c4150ccd 0x1e4e12782ff002e)) (q (w 0x11123cac38b07d1 0xfa23cbc45505aa 0x19f23ccc3f904fa 0xa041a3467d881e) (w 0x99c1d74281815e 0x1e241d1479b876e 0x1e5414a87768f13 0x6c40d247958716))) (q (q (w 0x1e3e3c783088f3b 0x1e7e135826f0cf9 0x1e3e20783f70f1e 0x1e863bb843d0905) (w 0x1e8e1a3807105c9 0x9041a9827d0e0e 0x1cc0a5470786d6 0x98c036414b85ca)) (q (w 0x94c03647a5847a 0xefc2d147a7847a 0x1e123d4c23b0822 0xa141a347858806) (w 0x1cc4172800b00e2 0x1ddc1df838e850b 0x1eae1fb840f0cfa 0xc323d6c19b0395))))) (q (q (q (q (w 0x100c240425584aa 0xb0c13a84ca8f5f 0x91a265c345068e 0xc5c12347b1878e) (w 0x994011431f863e 0xc9412347b3875a 0xbd438b4325865a 0x8f41e38716865b)) (q (w 0x1ed638a874e8e2f 0xd0a3dbc3f90851 0x1b6424347a38f46 0x198c21446d987fe) (w 0xc7c18b83430806 0xeb43d9830506de 0x11c2182c411077a 0x121a18bc45b03be))) (q (q (w 0x1212331c3ff0426 0x6923dcc45b041e 0x6960fe820100de 0x11923ddc1df08e5) (w 0x86424344658372 0x78c23a47bd87fe 0x1f0609084748f7f 0xfdc20783c90856)) (q (w 0x54c22d86cc8f87 0xa4c14a842d0dce 0x1f0c1f4877707d6 0x1dde2dc83f7081e) (w 0xb423e2c4670cf9 0xb2c2fe42d18592 0x1ede23387b68bfb 0x7f23ddc4530f75)))) (q (q (q (w 0x12123e3c19b0286 0x1f406447c982be 0xa7c14b83428f97 0x1f3e0cd81fe8f9b) (w 0x14141c386690745 0x106e20d848c8fa3 0x1d4a2ccc5990889 0xe241d147d38336)) (q (w 0x8f422c871e8fab 0x16de2db82468faf 0x1f661ac876f048d 0x1c223edc0850199) (w 0xd7424247dd852a 0xb7c045830a8fbf 0x1e7c29782468fc3 0xa5438a452f87ee))) (q (q (w 0x14e628385388e2b 0x1e123f1c44d0871 0x101436647858482 0xf140f484748fcb) (w 0x1fa616582fc8fcf 0x1d0603f82cb0e81 0x1e8a267c4cf03e9 0xd4e194831b06a6)) (q (w 0x11ba3f5c18d0395 0x116c23b47ed88f2 0x1fc612685308fdf 0xd7c3f9c4250901) (w 0x16fc2dc846708b2 0x16e4233845908de 0x1d6c28047f58b7e 0x12042fe8389089a)))))))) (q (q (q (q (q (q (q (w 0x103c20185c10b86 0x171c16585c50822 0xc6c1bf81110b76 0x16fc2dc83270652) (w 0x12342e483110b96 0x25c06c475b8b7a 0xb2c0c385bb0616 0x48439e86cd0586)) (q (w 0x11e42e384310712 0x9e4226844f08b6 0xf1c2e085c308de 0x1714208840f07ea) (w 0x16e42df86910696 0x172c3ad838506ce 0x13b239ec5bd091a 0x1342d7c0a10b5e))) (q (q (w 0x1cf639e85c88eb7 0x172c1c187f50b89 0x120239ec5c90e7a 0x100c21487f588d2) (w 0x16ec02686c48fef 0x93436681890a96 0xc1421885c102b2 0x120422d84690b8a)) (q (w 0x15841c88297090e 0x4442dd87070f46 0xca418d832b0642 0xc442df85b9064e) (w 0x172439e85cb06aa 0xc8414987a2860b 0x4442e483290636 0x172c1aa830504d6)))) (q (q (q (w 0xc1639e85bf0b72 0x1cf41c283550b95 0x1d2c3ec454b860a 0x158615982b908b2) (w 0x16e42e585c508ce 0x152c182873d0b7e 0x152e1bc83058b92 0x13ec28385110189)) (q (w 0x9e41c483a30a42 0x171c3bb82cb0b86 0x170416c838f049a 0x16ec1dc83bd078e) (w 0x172c1b585bd06da 0x316182854b0b8a 0x10bc21481210fc9 0x11d422c845b08ce))) (q (q (w 0x17142e580c508de 0xc1424585bf0b72 0xc32062c5c90a96 0xec0704305863a) (w 0xd941b082468a23 0x5ec0be80e68a97 0x44006859282f7 0x11120bec0070ba6)) (q (w 0x1c122c9c2f305d6 0x1c41a145b985e2 0x1fc36145bd868e 0xc843db83288b7f) (w 0x170e175872c8b83 0x15de12685770bf9 0x16ae16585ab0bf9 0x7fa0bec5d302f9))))) (q (q (q (q (w 0x9bc123419f833e 0x66422984468b8b 0x80403781fc8333 0x172e0ac842c8b93) (w 0x1e22362c0a10195 0xd641a246cd8cd2 0xcb6196846e86b3 0x112c22281b30341)) (q (w 0x1cb616d844a8e0b 0x43239ec4130919 0x4361d683b7023e 0x7ca1dbc4d903e9) (w 0x12fc1ec46a78d4e 0x1dde0c98438897f 0xc3236ac6d50c79 0x14fa3c4c26f04ce))) (q (q (w 0x1ede1c6848d081e 0x11cc39581b503d5 0x119623e84648fb3 0x9f41a3829f07dd) (w 0x7c407c87ea88fb 0x1f96263849f02d2 0x1b1e22786c70b31 0x10a23f5c44f0e7d)) (q (w 0x171423847f9878e 0x17160d0867b01ea 0x6c41f781f70341 0xff42408483052a) (w 0xcf40fb83ee8ff7 0x1ba23fec4810906 0x122c1a346e988fe 0xd0424647ff87e2)))) (q (q (q (w 0x7e43ff43dd87ba 0x1212374c6e9090a 0xf7c0fb848d0676 0x19ec3fe83dd0dd2) (w 0xc7c137859908e2 0x1cc3fd822f048e 0x164c2278447088a 0x166418e81ea83ef)) (q (w 0xe6c36a81a10ffa 0x164c0fb80f501de 0x113c223844500e6 0xffc109848283ef) (w 0x19ec0d783990b22 0x7dc239872b08de 0x111c222822f00e6 0xa5c1f841f7889e))) (q (q (w 0xc0c2cc431f87d6 0x11141f3827d091a 0xdac2cc433b8b26 0x164c24683df8606) (w 0x93415443e7888a 0xc6c38185988dab 0x8bc2c9826f048e 0x92374c399088a)) (q (w 0xcac18d809104ae 0xf9c24586e8804b 0x164c12381fb0676 0x3b40d08399045e) (w 0x1114039826f079e 0xc6c2cc4091888e 0xc7c245847d04af 0x8bc2c9826f048e)))))) (q (q (q (q (q (w 0x95a19dc399088a 0x9342df43e78b26 0x124322856d0c32 0x38c1958025804a) (w 0xf9c16d833f0502 0x3b40d08311045e 0x122c223844500e6 0xcec095876d063e)) (q (w 0x9bc1238091079e 0xe64222822f0b26 0xdac13e87028123 0x20434e81c48677) (w 0x159c3098101049a 0x920e2c5d30c62 0xfbc2008007024e 0xcec14081fb01c6))) (q (q (w 0x71419485b904fa 0x123420b810f05b2 0x634193836b0656 0x19ec0d78311045e) (w 0x111c039809108e2 0x164c12b844505b6 0x11141ef8762804b 0x11c2012c0250b26)) (q (w 0xf3436b80918242 0x50c1cd8591048e 0x17141f483f10332 0xc0c2cc87990682) (w 0x164c0128685081e 0x111c2228073045e 0x103c1fd83ea804b 0x80401e828281c7)))) (q (q (q (w 0xfac0af83f1021f 0x50c18f824705ae 0x19ec39581af0b22 0x8bc223807308e6) (w 0x1114012846f0732 0x6660428732824f 0x71622283dd0b31 0x8f40e282db021d)) (q (w 0xfc41f5815f024e 0x164433d8143063e 0xe643958473035e 0x8bc039802508de) (w 0xda2093c447088a 0x8040e2c385017a 0x1d420fdc67b02be 0x7ec0b1821106d2))) (q (q (w 0x9b411e823b03ee 0x38c20a871f05b6 0x6bc2c8867b0286 0x8bc039872b08e6) (w 0x11bc1cc8447088a 0x58e093848b004a 0x5740ac810f07dd 0xcc141410f8286)) (q (w 0x43c0b1816107de 0x105438f823b05b6 0x19ec0a180e3024e 0x1cac23981af0b22) (w 0x111c222822f00e6 0xce012846f0732 0x43e322824d0555 0xe120b1c33d0709))))) (q (q (q (q (w 0xfbc0af8201067e 0x9b4019859902c6 0x122c20a871f047a 0x16440a180e3024e) (w 0x11bc33d81af0732 0x8bc01284730e56 0x96223844500e6 0xce09e84930979)) (q (w 0x18e4006800709c5 0x340038594824f 0x1064089413d8bca 0xa9a089c17302de) (w 0x37c0b841638aea 0x3dc006800701c2 0x5c401a801c83f7 0x4409e401d82e6))) (q (q (w 0x762e4801c827b 0x8020fdc01103f5 0x104c0b8401d803a 0x10bc14d86de8423) (w 0x84c0d242578856 0x9f62928462834b 0x802140c7c90901 0x123214dc13f0de2)) (q (w 0x9f423042d9882e 0xc0e2a0844684fb 0xa9219dc467085d 0x19dc287433d84f2) (w 0xed219fc3330492 0x104429f4341882a 0x113c24143dd881e 0x9ec13b82cc87bf)))) (q (q (q (w 0x8ec11e836884f7 0xdac1b682e287cf 0xc2c010808e87e3 0xad415d82468043) (w 0x38e0a080e28803 0x122c0ab815d02e1 0x8d423387a88283 0xdb41824461847a)) (q (w 0xfdc3c186e6860b 0x12f620886f888fb 0x138e1de84110855 0x149622d820f0905) (w 0x7a42b3c21501b1 0xafc22c8477090a 0x165623383848aeb 0x17162ca848b0675))) (q (q (w 0xcda2e4c45b0901 0xaf412345d384f2 0x147628e83a2857b 0xb9c036800504b5) (w 0x19ee09b83d68cef 0x199e13782650ccd 0x6cc2208073034d 0x8f412082c08d3b)) (q (w 0x1b7e13c86528daf 0x1ba618482670e9d 0x69a01bc03702e1 0x1ae0e881cb00d6) (w 0x11201bc03702e9 0x14e421d40458542 0x7ea0d3c2cb0fd2 0x1bc61cb853f020a))))))) (q (q (q (q (q (q (w 0x15021c8c2310721 0xc1c2e145418462 0xbd617a8464860f 0x1982206c39b0819) (w 0x10443c0446586de 0x8b611687dc8b87 0x1642330c22f0e29 0x9ac3d245918022)) (q (w 0x1c0e11f87168df3 0x1f5a38ac6930e61 0x103c2e04717848a 0xce06d80328b83) (w 0xa1206dc2350f55 0xc841a942858d26 0x1c46352871086a7 0xfa41f5803f0505))) (q (q (w 0x164607b8590807f 0x36a398c4150f29 0xdac1a940db8476 0x1c461b6871086a7) (w 0x4f23b6c22f0f41 0x14058413d8bca 0x61419d40b18006 0xdc0ab814c8f03)) (q (w 0xe6c01f403782e2 0x5c61cb8243029b 0x12323c1c24d0c95 0xdd4242479586f6) (w 0x4428b4799891a 0x1e8631e8007001a 0x11a3d2c27907b5 0x101424340478542)))) (q (q (q (w 0x1ea616584348543 0x1eb23d5c15703f9 0x3923e4c7d30236 0xe5c003800d0022) (w 0x1f5e35b853e8fa7 0xeb23eec4410041 0x2b41a347fb8832 0x104c0c28172815b)) (q (w 0x1a9413287088ffb 0x11d2132c30b061e 0x10da135c26d04d6 0xb2c278430f8272) (w 0x1c260c981c08d4b 0x1ffe0ef81e30fa5 0x4400680070a79 0x1c07048018c66))) (q (q (w 0x27c2c048038022 0x201e1c486a4900b 0x12fe09b84bf0ce9 0x2012404c44f08e1) (w 0xdf42404805814e 0x1164233437d88de 0xdf6218837d073a 0x40433d86f7037d)) (q (w 0x1bde13c85428cf7 0x19ee0c983890cf5 0xe4c14682e90e99 0x10ec21b82610232) (w 0x5a41d283a907b6 0x130c1c481370cf6 0x4e426886eb0cd2 0x4040c981bf099a))))) (q (q (q (q (w 0x21403e85648233 0x986080849a837f 0x6fc2b1807f0b9d 0x5ac3388672851b) (w 0x4400384b885d3 0x49a1c9c631001a 0x64c32d41278022 0x176c0808648874b)) (q (w 0x126e20883ae8877 0x158e133826f08c9 0x173423283ab0dd1 0x1bfc2b18247045a) (w 0xdbc1a283490df6 0x15c155422d85b6 0x27c3e542db849a 0xeae02b868086df))) (q (q (w 0x124a232c0570199 0xb2c3bb405180a2 0x183c3ef857e8ac7 0xe64237467b8c3e) (w 0x9e43214681873a 0x1bee15482a7049a 0x19d42eb81010c85 0x66c22446ff82da)) (q (w 0x133e26783368e9b 0x1a6e2e7828d0d35 0x183a0a0c1090281 0xe2406e477784f2) (w 0xa440df801b07aa 0x154c02080d7051e 0x128c26484f30a32 0x17c24784930002)))) (q (q (q (w 0x2e40f98017035a 0x1a2c3758673016e 0x143c25a84a7093e 0x1ddc19b85430a26) (w 0x183c053859b0be6 0x97c30b813b0266 0x1ddc30b40018696 0x6e06a857e802f)) (q (w 0x11c2020c0a70c1d 0xcac239405f877a 0x2e6069857e816f 0x60426b40dd813e) (w 0x35c2a941338306 0x112c33582e2835b 0x4b407c8490837f 0x33a0b9c17302ea))) (q (q (w 0x135a067c1f50d1e 0x2147c2170432 0x120c394869107ee 0x60426b8457090a) (w 0x15fc10485f50c26 0x109c404861c8003 0x1232148c4570902 0x62a148c29106ea)) (q (w 0x6d4181829101ae 0x56410d80ed08ae 0x5c267418b8bea 0x1ca41a583f70c1e) (w 0x135c22b84850906 0x8240c081830002 0x62c30c857f013e 0x62f080d30c3e)))))) (q (q (q (q (q (w 0x187200bc50b09d9 0x86c19181b50966 0x1b9c0af8403006e 0x187c2fa86130902) (w 0x119c216418b8826 0x104c0c5845508f6 0x62e30985f50c3e 0x62c23f83810859)) (q (w 0x430c861f0826 0x113c3cc400181a6 0x186430f84130c3a 0x60c30c40018002) (w 0x113c30e418b851e 0xd9c0c58291890a 0x12ac3e5418b8c3e 0x82404f822309ca))) (q (q (w 0x76c0bc818b0afe 0x1bc401b418b8b9e 0x1aac3b484130dce 0x86430e8619089e) (w 0x17842b2818b042e 0xd9c148861f06ce 0x842148c0010c3e 0x70c30c812d01f2)) (q (w 0x12bc346849903ea 0x27c3e581db095a 0x62c148857f0412 0x17840008565051a) (w 0xd1c30740018b9e 0xca20c5c09d014e 0xc9423a42118806 0xa460f484030792)))) (q (q (q (w 0x184c148840509ad 0x14640d642918bea 0x27c0f984df093a 0x34c2bf8209035b) (w 0x173c000861b0326 0x6b42bf42e38bc2 0xb8c0c685e101a6 0x12240688044835b)) (q (w 0x19c07881b30186 0x6a40d1800b00de 0x1160b080448347 0x1bc03380c301a2) (w 0x10fc34e87050016 0x15fc0d18485090e 0xb8c0d682070412 0x186a068c61f0bc2))) (q (q (w 0x17840c681930002 0xd6c11141a38b9e 0x15940ed828d02f2 0x104c0b941a98b9e) (w 0x6a439986190092 0x15942e7828d03b6 0x27c2a8836e82e7 0x30c06a80448353)) (q (w 0x1c14005806f00ce 0x1214243843f0d3a 0x15fc103861f0002 0x68c06881730412) (w 0xdac1a240018bc2 0x10e4161869b013a 0x19943078485089a 0x134c266849d0272))))) (q (q (q (q (w 0x81c000861b0e12 0x159414681db02e6 0x187c2e785e101a2 0x27c25040018346) (w 0xf1c3f784d6808b 0x1a4419581810306 0x88c0ea861d0c32 0x19e2fa861302f2)) (q (w 0x104c037c3c70675 0x187430c869106be 0xd9c2bf804500ce 0x15fa022c5f50c26) (w 0x114104806786ce 0x15fc10481a8808b 0x4022856506ce 0x187c2e785e10346))) (q (q (w 0x754350861c8003 0x3462278484808b 0x63a0b9c29f048d 0x4bc09a80ff01f6) (w 0x3fe1a586e481f7 0x682028c05300a1 0x103c216405380e6 0x154c15f807387ee)) (q (w 0x4d60bc817f0c32 0xca20c7c38709c1 0x1da40c5872b052e 0x19ec1b3836b051e) (w 0x27c053857f0c1e 0x62e22785f50c26 0x81c104806701a1 0xa441e3877a80cf)))) (q (q (q (w 0xcac05b81e708de 0x2de22785f50c26 0x127407d84d30385 0x2dc14680c9019e) (w 0x18442f9861900ae 0x19c0c585cf0b36 0x76c0228564819f 0x2dc14640458b9e)) (q (w 0x136c24c81c10c32 0x19c02280cf03e6 0x1d92022c5cf0316 0x185435f849b031e) (w 0x136c07c81010db6 0xcac06e851f0d4e 0x154a033c6190326 0x1a6c025809f0036))) (q (q (w 0x173c0c9828d0e66 0x19c10480b88037 0x39a00dc5cf0036 0x20c0b48051025e) (w 0x127406480cb037a 0x147c26e84df0986 0x159406e821f0442 0x6c0ec81d703b6)) (q (w 0x18442f980450c36 0x16ec2e785e10b36 0x630e861f0002 0x135a00dc67102d5) (w 0xfb2022c1df03c6 0x1ec2028c15302ba 0x19e216842f080e 0x20e03382b70579))))))))) (q (q (q (q (q (q (q (q (w 0x135a04fc13703e1 0x120a05bc189030e 0x65205cc1b7036a 0x1bd41ed40cf892e) (w 0x6c40da81ca81bb 0x3ee1b5838c81cf 0x19ca020c36b0081 0xf2c123412f80ae)) (q (w 0xca402283f482d3 0x17d43098403080a 0x14fc15c84bc8317 0x184c22786c70ef6) (w 0x9e4379418f8bea 0x63c1e387c48343 0x184c227877b0ef2 0x11643d8418f8bea))) (q (q (w 0xca4022847308ea 0x17d43098403080a 0x68e081806a808b 0x120434883710d0d) (w 0x119c099842c8353 0x1140d4845908b6 0x42fa86130c32 0x4ce30e848d0c3e)) (q (w 0x11ac0b680f900d5 0x119c216842902f2 0x63c0d4845908b6 0x42fa86130c32) (w 0x130c30f861d06d6 0x16ec02b80cb0962 0x178424680410266 0x10402286188083)))) (q (q (q (w 0x10630f80010c3a 0x19d2022c4130c31 0xf6c29584c700ae 0x9e409b861b0712) (w 0x62c30a8617031e 0x122c0008411081e 0x1784307861f0082 0x187402285bb0c32)) (q (w 0xe2406e41338082 0x9e4097861b095a 0x62c09b8615031e 0x4d430c86170822) (w 0x4cc30e80450b76 0x122c00085e10c1e 0xf6a022c61f0082 0x11b413a87e50a56))) (q (q (w 0x11641c485950f46 0x120409b82070c36 0x185430b84870ed2 0x1044207818b0b76) (w 0x17842fa86130826 0x18641aa848b0002 0x1874022861f0082 0x1084234838481bb)) (q (w 0x17d40c5837d0902 0x3740bc86190916 0x402283550c3a 0x19d2000c61f0082) (w 0x872020c137076e 0x1160ff820502aa 0x3760af81570401 0x4ce11282290601))))) (q (q (q (q (w 0x9209ac1010189 0x138a0aac4410886 0xed20c5c15f02b2 0x15c062418f878a) (w 0x6b629985da8353 0x200a0d8c07f08c9 0x11ca0d9c0f7001a 0x16620dec45b03ce)) (q (w 0x1cac3e941d7889e 0x2ca0ecc44f0d56 0x1fa20f8c011001a 0x12c2ae41f38d2e) (w 0x61c0c48590843f 0x195c1fb8650844b 0xa3e10987aa8453 0xfaa093c639024d))) (q (q (w 0xa4624587d30366 0x72a15bc3c10045 0xaf6003800d01be 0x19603282f700f1) (w 0x1e62c480a10c51 0x1e32171c48f0a59 0x7c4102420d841a 0x1b4c0e841f18366)) (q (w 0x78624581e10312 0xbde28f86dd0ac5 0x1fd2150c2190541 0x16440ec43038806) (w 0xd6e15682a683b3 0xdbe30780850ba1 0xa3e0fe828f0365 0xdf6118822b0759)))) (q (q (q (w 0xede00180050165 0x122c06e814307d5 0x50e2c881f081bb 0x1aa0f8c3c908e9) (w 0xfae23a869f023e 0x194215ec5910579 0x13fc15843ed8dc6 0xcdc16883348887)) (q (w 0x7c60f481f085a3 0x11c600780130971 0x34003801109dd 0x86410b813c891f) (w 0x1c00884ea8923 0x14c2234493801a 0x100c2e14053888a 0x126602b86c4892f))) (q (q (w 0x126e2c88011037d 0xaf20dfc591037d 0x6fa15ec0f70022 0x167a0dfc0110fa6) (w 0x127e008800d000e 0x127a249c6370925 0x12642c7449f8c46 0x39e073806a8933)) (q (w 0x1286065850b0ba5 0x194a021c0430185 0x123a251c5f1026e 0x13c2ad448f8b06) (w 0x11e0b08046894f 0x8b2032c1bb00c9 0x10443a241bb8732 0x124610a8490845b)))))) (q (q (q (q (q (w 0x1c3211fc23f08c1 0x1504378446186be 0x1be11e806e8957 0xa3a1f5c1e307d5) (w 0xe54067428f8736 0x19e0798066819f 0x1182041c0f30105 0x8d4037439588aa)) (q (w 0xfae07683ea80df 0x6ca041c1870105 0x15c2df415782ae 0x12ce117844488c3) (w 0x18bc2c7804b0d89 0x934312404b8abe 0x17ca25cc2ff0fd2 0xb6406241338266))) (q (q (w 0x133639e80c48993 0x15cc3c1804d0b7d 0x68a26dc61f0abe 0x1cec3a941a381da) (w 0x137e23280c489bb 0x6ca097c68f025d 0x22c16e413f827e 0xb761ae83448117)) (q (w 0x1fa417f824d0c8d 0xd762d38246868b 0x4fa270c1b50435 0x4fe0ba81770242) (w 0x5d60ce82df0895 0x3405582190085 0xc5c3df80d900ee 0x8ac18440438016)))) (q (q (q (w 0xe6c2144077845e 0x72423a419d8732 0x9fc05783468393 0x8ae1778308815f) (w 0x34c04b869f07cd 0x9cc0918028845f 0x1d40494029885e 0x1cac38e844680eb)) (q (w 0xef43d9412388e6 0x1c9c16a84f684e7 0x1f64068427f8636 0x1e7410242d5889e) (w 0x18dc3028246862f 0x96220802489cb 0x10b2279c3f7007d 0x29c19a44ff806e))) (q (q (w 0x174a285c6650a16 0x29c13c804d02c6 0xafc31186330aaa 0x142a0b1c2ad08ce) (w 0xc24296c07b0586 0x152c13387890c5e 0xd2c0b1819d0e26 0x29c267416386c2)) (q (w 0x17341b4430984f2 0x14ce398838b053e 0x1b2426681370611 0x18bc1a5865306da) (w 0xba2184c36d0d0a 0x18bc251855f02fe 0x104c06280d500ae 0x58e1b681ed02c6))))) (q (q (q (q (w 0x58a0a6c3970299 0x58e184836d0d0a 0x127a0bfc279099d 0x1682174c189030e) (w 0xa7c3b843098532 0x14418442998532 0xf243df44a3852a 0x1e2429686e8899f)) (q (w 0x1506340871e8a5b 0x19622a1c0d50abd 0x1e020b1c37f02c6 0x8240bf45518826) (w 0x163432883ed0146 0x18b432b873d03da 0xdb40b1834b06ce 0x1a441df852c82ff))) (q (q (w 0x195c33f835f0f8a 0x5fc0b181ed0696 0xfb61b6816306ce 0xfb41b686850c51) (w 0x103c1ae417f82fe 0x956046825487db 0x8bc22381c70245 0x1a441e187890a7e)) (q (w 0x113c23786810d3e 0x14b60b1817f0247 0x1e2403d850b0c51 0x1a041a58691078e) (w 0x1ba4161844f08de 0x113c237852d0ec6 0x5fe1b6816302fe 0x432285c1370e71)))) (q (q (q (w 0x94c3cd830d003e 0x91a00fc4150716 0x103c0a6876d0f1e 0xc64348410d87ee) (w 0x5fc0f6867f04a7 0x58e0b1836702c6 0x5fe1b6837f00ed 0x1d6c2a7416382c6)) (q (w 0x126218cc5e90af6 0x5e2c78653002e 0xdb414c870f0f69 0x1dd20b8c40f02e2) (w 0xbb61b6829985da 0x12662c784ed0ca5 0x16342ed80a10f95 0x5c317452d8ae2))) (q (q (w 0xdb41a5873d0222 0x5c088454f87ce 0xdb41f3834b0d6e 0x72408945558c5e) (w 0x564075816f079e 0xec18681fd043a 0xedc059825b006a 0xc6c1b685f1008a)) (q (w 0x1104229836d0836 0x13dc16f831b0a82 0x197c1f381630aaa 0xdb434280358a9e) (w 0x51c05980448227 0x10f41f781630be2 0x44c2a084530882 0xb7c3308369053e))))))) (q (q (q (q (q (q (w 0xd429984f705da 0xf9c32f831b0d02 0xe040ce8246806b 0x10441b08365047e) (w 0xb0c19f4045806a 0x12da059c30b061a 0x382085c10b011a 0x19bc3e7803b0152)) (q (w 0x44e20986a28153 0x7fa0a3c1630be1 0x34c3e7819f0fba 0xf1c0e2846f0182) (w 0xc6c340854b08ce 0x197c0a3836d06ca 0x11429f85cd006a 0x1064082818e808b))) (q (q (w 0x1ffc08381ca820b 0x11432c41078336 0xf940128020808b 0x34c100819f03fe) (w 0x123418d80c1017a 0x11432f814706da 0x1d0c0704021806a 0x51c05480bf0e42)) (q (w 0x152c01087e104aa 0xd41b6831b0d02 0x128a010c65f008a 0xf1c2f54025881e) (w 0x1a442f7844f08de 0x58c01085e504a6 0x7e333801e806b 0x1634022c5af0ca1)))) (q (q (q (w 0x44c062862d00ae 0x91a054c6570696 0xd8c1cd86b7003e 0xe2c398879706da) (w 0xf2c3e9401f8042 0x53410782130f8a 0x103c0b8810d007e 0xd7c1b1836d07ee)) (q (w 0x7c01a86570042 0x2a601083670152 0x84054831b0245 0xedc10140bd86da) (w 0x1f641ef808f07c6 0x1e2416f8155045e 0xc6c348846f0dd2 0xe5c00f844f006a))) (q (q (w 0x8405480bd03ee 0x103c1e48428803f 0xd9c1b6801e811f 0x58c2f7401f8042) (w 0x19bc12a85108153 0x64434882530f9e 0x2f60ba873f073a 0x8405e83dd0cad)) (q (w 0x2a6054801f091a 0xee3e7803b0cdd 0x1f1a054c36d0151 0x41c3e940bd8426) (w 0x39401d820f0426 0x1d3416f87eb0216 0xc1c0e6403b889e 0x14fc05e87ff0d3e))))) (q (q (q (q (w 0x1fac0cd874d0076 0x7c0548035089e 0x19da00fc17f0042 0xd600f874f0532) (w 0x49a01dc7f70651 0x11bc23a845b0242 0x1bc3fc83c702ba 0x49a054c639064e)) (q (w 0x1cac2398485036a 0x100c202824708b2 0x49a05ec6070c72 0x12041e481590372) (w 0x2f4214842d090e 0x2fe31c86070d22 0x2fa060c07f0d31 0x18e405486910076))) (q (q (w 0xd4401a40a98c0e 0x2a6054865c817f 0x2f622c80bd0901 0x1202070c13f0189) (w 0xae434884590e96 0x181c31c84670642 0x102054c65d0152 0x162c2f686cb0146)) (q (w 0xabc06783d48083 0xa9c10583a101fa 0x1bac111816d0556 0x143c27484c70d16) (w 0x80404e85d30a26 0x61c2ad84a70082 0x484093814f02a6 0xbd423c843102f2)))) (q (q (q (w 0x11bc13c81d5036e 0xf1c315858b07ea 0xd541b3837f0702 0x122c2d4834b0d22) (w 0x1044323840f0c9e 0x2a432e84130b8e 0x16fa020c6390c0e 0x9340938189094e)) (q (w 0xcac30d81590ade 0x1d442e484870622 0x122c211841f070a 0x104c2e384110c8e) (w 0x28e02080a90cba 0x119c2e282110861 0x8f419080bc81cb 0x3941818328817b))) (q (q (w 0x10405180bd0b2a 0x181c054848b0cba 0x8c425940418c72 0x113c20182470147) (w 0x1c72054c5450ed2 0x17c21787ff0242 0x101c1fc853f077a 0x76c13040bd87ba)) (q (w 0x1e0c2ee864b0102 0x136a07ec61f0ae6 0xcac18d8311044a 0x136a083c3270152) (w 0x65c07e80c5030a 0xcac18d8311020e 0x10a41dc83270152 0xf7405e842d0b86)))))) (q (q (q (q (q (w 0x112422284670652 0x2f6051832b0d9e 0x1e0c325854905f5 0x17041dc861f01fb) (w 0xe1c18d83110a7e 0x3ec3174107872e 0x141437583d504f2 0x15cc2ee808105fa)) (q (w 0x101c3ff861f0ca6 0x170c02f838b07e6 0xe5c2338329020e 0xcac18d8311070e) (w 0xb0c05183270152 0x104413940fb817a 0x12ec2cc41078636 0x6c2085c31b01f6))) (q (q (w 0x44e284810d896a 0x187c2b9878305f6 0x41c08584130222 0x28c05e82c301f6) (w 0x2a4195831b0622 0xe5c23340bd864e 0x73c2ee40fb8462 0x1a5417f807b0102)) (q (w 0x10fc12483d70a4e 0xebc1da8137070e 0x16cc0c1811b0222 0x187c32985730be2) (w 0x114c195831b0622 0xc9c054825708da 0xe74233842907e6 0x41e20880bd08d2)))) (q (q (q (w 0x6ac01380610261 0x25404981c107ae 0x129426a86eb0446 0xbfc284850509d2) (w 0x9242ee808103b6 0xed43d6855f070e 0x46c0c48111075e 0x15cc2d981150306)) (q (w 0x187c305863f0ca6 0x41c208825702f2 0xc44233842907e6 0x114c1ce832b0636) (w 0x2a405e846908da 0xca43688411064e 0xe74208837d08ce 0x136a013c0bd08d2))) (q (q (w 0x10a420385b30312 0xc4423383290676 0x1232030c32b0636 0x18411b85a306ee) (w 0x19d426c809e80c3 0x2563c184608127 0x104c088861f0ae6 0xc6c188802700c2)) (q (w 0xe7419380a90656 0x9e05e846908a6 0x11a4013860d0b81 0xc9c05480bd073a) (w 0x1664229849a804f 0x27e054860c80c3 0x9c34082b908ce 0x27e11a809e817b))))) (q (q (q (q (w 0x2a622786870151 0x11d42298121037d 0x1fe41e3815d08de 0x182083c68100de) (w 0x10a409084070fa6 0x41c12385c508ea 0x1d441c2848b06d6 0x13042ee410b8d02)) (q (w 0x60406284dd00ae 0x1f4c21f806702f2 0x192c229848b070e 0x119435d82da8223) (w 0xfc438281d100f6 0xc00582010e8e 0xa8c13a8287007a 0x6040ad831f018a))) (q (q (w 0x101c033815302b2 0x11ac325811100c2 0x42c1dc83c9077a 0x91c054861f08a6) (w 0xe14245836b020e 0x1a0404f80bd0ea2 0x14741554003804e 0xb0c180400b849a)) (q (w 0x6bc0f38449051a 0x19e148803d8ffe 0x31413a80570015 0x141c033818100a2) (w 0x10b412683a30a42 0xee41c3853f07f2 0x1cac23985990c96 0x91c001876508de)))) (q (q (q (w 0xdac2458681020e 0x1d4430f809f070a 0xe01380a9017a 0x2c03380390351) (w 0x141c13a83e10506 0x9341c383a30a42 0xfec028842c804f 0xe401e87d28073)) (q (w 0xe8c2908507004e 0x93424583870a7e 0x17740f28572804f 0x13fa01cc08500fe) (w 0x3e40c0829b01c6 0xe9c024809d018a 0x19a406680c908ca 0xc042848505096a))) (q (q (w 0x6bc16185910072 0x9340138447088a 0xf6245861f0c96 0x34420281b503b1) (w 0xe141b5803d0ed2 0x1cac3aa8241048a 0x1144239846f0772 0x8f411c832104fe)) (q (w 0x10843ca403d8006 0xc84228803d08de 0x11ca001c0410006 0xda42e68451004e) (w 0x14fc0128066804f 0xa7c12084730b32 0x23c1f487d308a6 0x122c14f8295004a)))))))) (q (q (q (q (q (q (q (w 0x9c228872a804b 0x12c062402786d2 0x144c0418181096a 0x183429f849900c2) (w 0x9201ec62f0c82 0xf2401e83e90fa2 0xa7c14a83090852 0x19041a580270482)) (q (w 0x187c325824d0916 0x10a42288172804b 0xef4012402788de 0x41c2a580270772) (w 0xdb41b5837306e2 0x183400180410916 0x9e24680258c82 0x31201ec7190861))) (q (q (w 0x9c2078413002e 0x19042a5862f0696 0xaaa00bc0030c1a 0x15c258868b0dbe) (w 0x192c062824d0362 0x41c20784110826 0x5c1f380d30ae6 0x187c31780030082)) (q (w 0x1834010800306fe 0xc1c080410006 0xac431f8682802f 0xaa402c83130516) (w 0x36417f81330556 0x79434a868b0ae6 0x11942ee84af0962 0x187c01c824d0332)))) (q (q (q (w 0x7540c684410616 0x1a5c180402180ae 0xe41268465004f 0x112c39682c30c3e) (w 0x104c32580c50042 0x86246838d07ba 0x1fe4090815d0b65 0x12e15c864100de)) (q (w 0x3ac090840d0861 0x11d4010846e80c3 0x19e12683008043 0x112c39682c30c3e) (w 0x7ac25781c70d2a 0x8403d8097019a 0x11bc229847500ae 0x104c32580c500c2))) (q (q (w 0x12c20783dd0822 0xf1c237847508a6 0xd4412f83270572 0x1904012801706ae) (w 0x5e00180410c1a 0x3ec3488329020d 0xd542cc839707ba 0x113c051835f06c6)) (q (w 0x11bc1e386908043 0x8418d8681004b 0x1752010c44f0146 0x5a025c6150332) (w 0x8602080030042 0x90421087670e29 0x103c3408595070a 0x1b0a030c36b0d26))))) (q (q (q (q (w 0x64c0254083849a 0xfa047c5d50bce 0x10ac1c782b3084a 0x185a04fc42d09c6) (w 0xc02051c2790df6 0x12d436040a98f06 0x7ac090833a817b 0x125a071c1b708b2)) (q (w 0x6c06640fb8566 0x41e20887368037 0x1d92085c4050b95 0x574083411188b2) (w 0x1e1c19c41078b86 0xfc1b184868247 0x31a093c36b0916 0x122c04f40c7804e))) (q (q (w 0x15c070409f86d6 0x10ba070c48b0092 0x24624583c90122 0x11d2098c32503e1) (w 0xf243df846f01c6 0xdc41bb803a81c7 0x1f1201dc48b01c6 0x6d424240e382d2)) (q (w 0x4fe22d84730267 0x51e22d80b908e5 0x10e20a6c52907a9 0x34432a82cb0246) (w 0x195c314861904f2 0x16443de84050c9a 0x804147809d031a 0x1214226836b06da)))) (q (q (q (w 0xd9c243854502ae 0x17640a086448247 0x6842b18389018a 0x143437586db07aa) (w 0x9e416583390a1e 0x1ef4068864d0caa 0xfcc24986570bd6 0xd9c242844d090e)) (q (w 0x29c1b681230002 0x48c1b586290bd6 0x34c06a80288247 0x91c3cd83c704ba) (w 0x116419480df08ce 0x1e840088007001a 0x100c20280f70fa6 0x15141b6848b0246))) (q (q (w 0x1e1b38485090e 0x11c2006c1310075 0x9e429a837d0712 0x17d42fc86010596) (w 0xf24001800d0012 0x15141b5836d0916 0xe2415b86488023 0xe442318535047a)) (q (w 0x182422684330596 0x1922014c2790c3a 0x10fc359879b049a 0x37e10081fd013a) (w 0x21406f812d0035 0x12fc2f787ad0bb6 0x60c09080c500ae 0xf2c19d81790236)))))) (q (q (q (q (q (w 0xa432d8455048e 0x1874114862d04f2 0x100c1fb80110c12 0x15141b5836d0916) (w 0x1214226848707e6 0x19141e280228037 0x8ec13c85350712 0xfcc205864d0722)) (q (w 0x1954165860501d6 0x14e418040298c32 0xed41c38249086a 0x11d408e848b0ec2) (w 0x199407085ea81bf 0xc0428484b50fb6 0x21406f8645049a 0x1efc23a85d9023a))) (q (q (w 0xff419484e5079a 0x116432a82cb0052 0x18a4302861901a2 0x1134003801b0cae) (w 0xdb42458487090a 0x1e1b3854506d6 0x3142b680570e81 0xfac0d183110656)) (q (w 0x195417b85d903c6 0x17ac053844d089e 0x1912070c36b0c52 0x92412680c5020a) (w 0x193434c82790dda 0xfcc2b683fd00fe 0x1204188832b0652 0x17ac05380e10e56)))) (q (q (q (w 0x124c32b86290c0a 0xdb4000854506d6 0x2441bb872a81c3 0x31421381fa8123) (w 0xca413c86ed08de 0x122c04880f71002 0xe94354410587e6 0x12ac2ed8053010a)) (q (w 0x60c01b80f90206 0x8a413c86ed018a 0x122c05381050f42 0x177c006403787e6) (w 0x18b2029c13d0bde 0xdc2fc849f001a 0x1b9c3d7848100a6 0xdb4000854506d6))) (q (q (w 0xcac0f8400d81c2 0x17e424f80378076 0xddc3e0403b86d6 0x122c1e484290856) (w 0x5f423582bc80a7 0x29c23382f70852 0xec029849101ee 0x1514245800308b2)) (q (w 0x113410c820706ce 0x14c42ae400388f6 0x192415682bf049a 0x40e09283c1085a) (w 0x196c03582f70bb5 0x119c08d812108aa 0x29c08184290856 0x18243d0862d0bde))))) (q (q (q (q (w 0x34226847b0006 0x85410c800101c2 0xdb42458007040e 0xe1b3854506d6) (w 0x1fc18086970d81 0x34c06a85710aba 0x19241df83ad0492 0xb2c1c885350712)) (q (w 0x196c1e98279048e 0x8a432b862d0f0a 0x115c22f86090c3a 0xfcc242844d08b6) (w 0x151400186ef042e 0xdac1b6848b06ce 0x15c406b855c8007 0x144c25a87350a32))) (q (q (w 0x115c32d82cb0672 0x1e13c80a10c3a 0x7d419c813b0599 0x92c1a6868d0d5e) (w 0x1acc25084ad049e 0x9e4050804d0a32 0xe1c222865a801b 0xce41ea82c30596)) (q (w 0x12b4070c6af0dea 0x157406b85710e6a 0x81c10785ef001a 0x8a413c8007090a) (w 0x16b430e86ef07e6 0xdb41ba80a10c76 0x312003c36b0c5a 0xf2c02b842f0306)))) (q (q (q (w 0xd2c34883730942 0x101411487a10036 0x18b4304863d0916 0x144328401b86d6) (w 0x15c35984a104ea 0x6fc1268181018a 0x10a425e83cb0c92 0xd2c34883730f22)) (q (w 0x6c241848704fa 0x1874304863d0916 0x6e1b5862d06da 0x38c08581bf01b5) (w 0xd7c348836306e6 0x1461b5836d0916 0x10a421681250f41 0x1ea432d40e38216))) (q (q (w 0x113401f8455070e 0xdb430e80510902 0x119c159836b0c5a 0x18f4304848b01c6) (w 0xa9c13c865080a3 0x12c409c868b00a2 0x15740268519095a 0x122c07182ad057e)) (q (w 0x782028c36b0c5a 0x157403d85db057e 0x1464064857d0ae2 0x9e407084ad0e6a) (w 0x57c114847b0f42 0x1c00d805107e6 0x163430e862d0142 0x155a003c36b06da))))))) (q (q (q (q (q (w 0x1ff40bb854d0212 0xf541ec8389025a 0x15f419c850f0dd6 0x9e4024848b0596) (w 0x32c02b80c50a32 0x43dc84d68037 0x9e42da801a80a3 0xca409f401b8596)) (q (w 0xdac2fc849f01c3 0x1804070880081c7 0x24402880e30036 0x100c1fb847f08f6) (w 0xdb41cd83f302be 0x38600180070042 0x1bbc081c1430435 0x51c08141058a8a))) (q (q (w 0xdac08283710d02 0x180400680148207 0x165c2fd85f90bbe 0x4004800f0026) (w 0x27c2408459048e 0xdcc15f82b30572 0x3cc085821302b2 0xdb424580530206)) (q (w 0x1c010843306d6 0x38a006c2070006 0x11ec07080910142 0xe6c0af840308fe) (w 0x360018007001a 0x56048847b00a5 0xc4402f875f0b09 0x123c2c3813f036a)))) (q (q (q (w 0x57c1fb847f08f6 0x20143f8405387e6 0xafc2bd85850a8e 0x42c109818b055a) (w 0x15fc00a80530206 0xdb4245800d0b02 0xc003802106d6 0x561c484f0801b)) (q (w 0x49c23888070a79 0x3c00985f50bf2 0x1a441c783b90012 0xdcc3fc85c30852) (w 0xdb424584870696 0x14e2ce843306d6 0xf1c34880150c01 0xdc423c846f0772))) (q (q (w 0x5616583f70696 0x200400dc0a10035 0x113422d8011091e 0xfdc20183f3090a) (w 0x1c0108053080a 0x190c00d85848023 0xdc423c80150eca 0xfdc1f9859d0022)) (q (w 0x46003802100a6 0x50c028845b0049 0x17d400080370652 0x38a00ac36b06da) (w 0xdc194845b004a 0x5400885f90076 0x167402984050806 0xdac0038021001a))))) (q (q (q (q (w 0x1cac24940078006 0x111432a400d827e 0xf543f482c3070e 0x1abc37a86950672) (w 0x193425684af04f2 0x15b41fe807f0e6a 0x34188832b0652 0xdac314848502be)) (q (w 0xdb430c86050c6e 0xa4249400d87e6 0x19a008c3fd0812 0x37c25786450d2a) (w 0x1efc2ec80850eae 0x98c02e4015879a 0xeb4024855904d2 0x12d41e180cb0a32))) (q (q (w 0xce41c485130c8a 0x19341c882790a6a 0x124c1ff815d02c2 0x442728329002a) (w 0x116422786550596 0xdd4006844d08b6 0xdac314848b07e6 0xdb430c86050c6e)) (q (w 0x15b406b8558801b 0x1932008c7350a32 0x9d413c834b0db2 0x193200ac339066a) (w 0x9d413c838707d2 0x1abc09c8339086a 0x6c25680108037 0x113422786550596)))) (w 0x6c1ba84808037 0x195c3148619001a 0xc00380790b12 0xe1b5836d0916))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14362820694),(1,2072799),(5,3837386691975114735630),(8,10552618524106050215962),(10,856730980599082882731256463386),(11,138555177181298),(14,71938244450550581296488618),(15,133605495619799),(16,16712081522),(17,71939646596776410226426050),(18,626472924513770030604698190018),(19,1292580927314640918),(25,163425616307353245215308726278),(26,569519521608706322432867762370),(28,1135044007710875671),(30,596758434119136656263451410584),(31,8781713157805590659276),(32,136905439977586),(33,2821383227403813894025884721805609975042670731),(34,9150638953456384319502),(35,130302598029450),(37,69521130654015936266649614),(40,76473745560083579966652502),(48,9187564047623958257880),(50,134700644655253),(53,8929061902373466046630),(54,73148203422957272563351750),(55,9187564047074739167408),(57,1139543212648169648),(58,84628054252211733247762454),(59,122060287959235),(60,131956026343451),(65,463919145969434638),(69,8191340775807120760979),(71,569517102465632822895342714894),(72,1121530463808905385),(73,32340979549720044596748302),(74,9298194889448259706905),(81,827014676889547573699134709774),(84,12618707979973107007510),(86,8191345281055143190685),(87,8191345281055344517259),(88,102265051635847),(89,549710667369743574253500448782),(91,8892294512816187121750),(92,139104060121269),(94,29058318353),(95,569521335034342743322931036354),(96,396364600662245401),(98,1425454),(99,3210102802479558344718),(103,4021732510230617849890),(104,1139547611231649980),(109,76473487400253688167137481),(110,8670987650767372263578),(111,338959789750921277159122248108883120373782),(114,5132066196709777684608838895419568),(115,8929075414271926919334),(116,873791246241448070),(123,107214464712872),(125,1139547611097522381),(126,76170812606423787622817874),(127,139104059564125),(131,1121528813870252205),(133,9335137999663073304749),(134,238050106269721),(135,12323506031598225670158),(136,9335174030110903435477),(137,188572083019801),(139,108816532097999145540321350),(140,2332742054721878671294220227502127),(151,173179188764719),(152,75264524628587072376348825),(153,1139544860908789941),(154,95664424280103),(156,3416435),(164,12322906983029065572432),(165,73148646126798443791212718),(166,1562808451506913354),(189,14905419600110645796898),(197,1121528813870096557),(202,200118431744044),(210,76473487157030168680571050),(211,34760233285634986286137366),(214,136351656902713),(216,157236001628185),(217,1026919682631098536),(221,1094502817254269082),(222,1139547609419391129),(233,1508769654561849426),(235,76473745663672971553325268),(247,7505387856700126030729720984199195),(249,10588949062300115591190),(262,1103484725190959258),(271,136349105905679),(275,247615514018863101733507317766),(277,9039904513996642492614),(278,1085494518957400233),(281,14942313105852063088706),(296,2744641),(300,117661167575174),(306,68916963067816319242567830),(309,136903225057464),(317,247615514129579596624601300998),(320,139104597278893),(322,599233709365916789913845137612),(326,117659959230487),(336,1139543211641249949),(360,7017998479299053705291418459914246),(362,76473745663669672883962008),(364,15772401839),(366,9335052420824926757018),(368,1089990970954121427),(369,13466420430076284846086),(370,1089988771796639890),(371,1089990970819895442),(372,8892312527214696603738),(386,118210788794518),(391,1878064824006230066),(395,73146985798218124566413458),(396,70729023338891939555270714),(401,1026940025743884441),(404,1121521666105114818),(406,76171514204269013838307544),(414,1504261105521393734),(416,1058473471284658342),(418,103372086837060417840930838),(420,999919527894032538),(424,1026942225773822146),(425,75264561522083467676434626),(428,626466576841461225469494444186),(429,183632468197390),(430,42041866001038708603197611320584765634),(439,981902378725490711),(446,130857454854339),(454,16175128798),(455,16242229475),(456,16242262243),(457,1035926881885814886),(458,9335147007963584700620),(469,26391433494550),(477,1080985970856861853),(488,1117020816129196200),(502,42041866001037801908832900348703736002),(506,76473745654663573140947128),(512,1026937277300359313),(541,1117019163639275559),(545,1783469987760504848),(563,1085492868750647490),(568,126456924520550),(574,1139543212648267957),(583,810742502202245148),(584,1139514620849135674),(585,131953476337832),(586,3449113),(590,3514655),(591,981883686357368922),(592,481935743770640398),(596,14647165200672710262850),(602,3547423),(604,103371644061172647422779414),(609,3481903),(611,3547439),(612,15772401710),(613,61484137663793644405439341881795108962),(614,16175054894),(615,1121528812863414441),(621,9298194958721855127640),(622,8486331036855090684078),(623,19194560534),(624,851282596570955932),(626,131955624083656),(627,1445681871819423758),(628,3547457),(629,131951194357894),(630,1558304301117038621),(631,702641815480746012),(633,76473450493254742402875596),(635,9187514494833246404802),(636,43985431379982),(637,3514703),(641,23018553366),(643,3514711),(645,32342381650910976496066607),(651,136349240868998),(652,19193348113),(655,11585073225236054728730),(658,1139547610761617589),(662,10552654602935479763035),(663,76473450479740094625972418),(664,43985162944529),(666,35063092006408789468790858),(671,15705358563),(673,16912719888),(674,16980418780),(680,72846340947968885301567633),(688,5132066196709630070121653616648386),(691,1139514622124163216),(698,42041886283446498497149689204177330345),(699,34760417753075723381850126),(712,1026919683100868776),(713,133605831155925),(714,72846193346999097384140994),(725,34760417753075723381850138),(727,481935743770664974),(729,138550546104488),(730,1292583126337929242),(731,5132066196407620016681475903127746),(732,8412710713540291920066),(734,999920078253801619),(735,396364600662237198),(736,75264524660127665212825794),(737,1121528814205984976),(766,12618090917005437370455),(817,1139539913106481325),(820,3481959),(822,130857723322563),(825,157236270161934),(827,4908912643605202259445476209877192),(828,999917328803635350),(830,1139543212648366288),(832,16711983320),(836,616567892931473452283949842626),(837,3481935),(838,3416379),(840,1139536064882999490),(841,122060556427459),(842,3449175),(847,1139547611231617208),(850,284758551638698846532672381015),(854,1094504467595583658),(855,3416411),(856,2842967),(857,40686628061198),(858,138555177115750),(860,1139547611231748312),(861,2744607),(862,157785287868430),(864,19193315345),(865,396364600662212622),(866,157236269916174),(870,1052321879954918158025959948358),(874,1504258906229702670),(875,131955691233424),(876,9335124487215729164461),(877,3449203),(880,102816753819802),(883,1139544862318485724),(884,70428415494743934782554306),(885,3481963),(887,139104060407989),(890,3416427),(891,481935743770910742),(892,8929224050653896777929),(893,100953940049925980071526414),(894,131953073455153),(895,747786514375139103323181146126),(896,3449191),(897,9298280542513911234761),(899,1090000317138518221),(901,157236001456153),(903,1026940026482163906),(904,68916889258322026401718422),(906,8634076146574324023500),(907,9335174029561080512725),(909,136904768684149),(913,9335169527061367455961),(914,119311374540934),(916,139104597270716),(917,136905573990569),(918,1094498968963571890),(919,1099011915513651410),(920,73450951463264434129682626),(922,1288079527045734425),(926,16175055023),(928,4243161012903637884942),(932,122060556402769),(935,69521425955105635693035714),(940,130307027828941),(942,75264635367616453610799320),(943,34760602292582301121052759),(944,9187550532427432263849),(945,15772475614),(946,1121530463808970968),(948,1139547611231781084),(949,75264524678133266622603473),(951,1139547610761887957),(953,85217520435217),(956,139104530301141),(958,999920078252826699),(959,1612345848116297815),(961,138553900851271),(962,9335169527061703000269),(965,999917878961135687),(969,12619077197077225750535),(975,1139543212648243401),(976,136351522848936),(977,73148203431966121018425546),(978,1630361895557619754),(979,73148535482366097423524041),(980,13651113095330339184727),(982,1094477526137757862),(983,1139544862318362829),(985,71939646596776410427867330),(987,16175096030),(988,1139547609687875765),(989,1121529912375042229),(990,1139539913106366621),(991,1121523865061089449),(993,9335174030111171870889),(994,76473450479742294387491010),(996,73450729886136926427553966),(998,1067475172176052429),(1002,13208386729564038815814),(1003,128658095980719),(1005,157236001693710),(1009,1666466560019677234),(1011,1121523315305160857),(1014,9335174027911947329752),(1017,9335151512112900833489),(1019,626472924403076050965243756749),(1020,9187564047075276095689),(1021,1044962122311188655),(1024,1053941280395296874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1091260,get4 s1091260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1091260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1e1de85c10ec9 0xc04188803908e5 0x1c32587830bfa 0x5c16586410c1a) (w 0xdb430f865f0cb2 0x1e1b580030c5e 0x133c3b0828d0151 0x91c22e85b30262)) (q (w 0xfec1fc83290e06 0x113421a838707d2 0x9d413c8653000e 0x1abc09c86950672) (w 0x183424584ad095e 0x5c16584330c82 0xdb430f865f0cb2 0x1e1b580030c5e))) (q (q (w 0x14642b980d70abd 0x187c2c780070e6a 0xc1b5862f06da 0x1fc0698572800f) (w 0x36001836d0c3e 0x1e0c1c386b50759 0x31c21a8249049a 0x157c256804d0272)) (q (w 0x122c00680d50192 0x197c32c80170596 0xc317836d0c3e 0x6e226800706d6) (w 0x15cc03f81f30e15 0x150a014c3110656 0x343c180c7009a 0x1c00d80290eca)))) (q (q (q (w 0x197c32c80170596 0xc317836d0c3e 0x19a43ea400786d6 0xc0406e85050ca6) (w 0x1b843c1838f0b66 0x11cc3b283b90d6a 0x10cc32c809108de 0x18bc1b6861f0596)) (q (w 0x51426f401b86d6 0x6341c482050ca6 0x12d409c8439086a 0x1e0c18085090a02) (w 0xdec08340298c96 0xa41de80df0b66 0x3400d844d041a 0x197c32c80170596))) (q (q (w 0x163c04e836d0c3e 0x1c05385f10142 0xde4001836b0c5e 0x17041c887b28007) (w 0x136c1de8411000f 0x354195831b0622 0x197c30680170866 0x194a006c6590c82)) (q (w 0xee407e838907d2 0x10a4165864b071e 0x16e414f862f0b86 0xc9c18880170866) (w 0xca4159831b0c3e 0x1964320865f0c1a 0xa8c02d80d88037 0xca4159832b085a))))) (q (q (q (q (w 0x1964320865f0c1a 0x1d7c1a9862e8053 0xa41f983f90ca6 0xc4400b84330c96) (w 0x6c006831b0c3e 0x190432f860d0652 0xef4003401b8cb2 0x10cc320860d0036)) (q (w 0x197c18d8659002e 0x6e04a80c4800f 0x196400384130822 0x15cc18d861f0622) (w 0x6a003c65f0656 0xcac2b983110826 0xacc00382970b86 0x1964320860d0652))) (q (q (w 0x6e32f831b0c3e 0x54401782e30329 0x1bd43c983d507b6 0x148428d84fb0a0e) (w 0x3f41d1800b059e 0xe2400d84290772 0xa2418880170ca6 0x192c13a860b0b62)) (q (w 0x1c14b85c30f06 0x190430683290566 0x197c18d861f0cb2 0x18bc05085aa8017) (w 0x170c325800b0e0e 0x163c0038275052e 0xc4400b8433001a 0xca4159831b0c3e)))) (q (q (q (w 0x1964320865f0c1a 0x2e001848c800f 0x141c152877d0601 0x3626884d30d16) (w 0xab416581d30679 0x1841c2844d0c5e 0x1904001832d08de 0x187c12680070866)) (q (w 0x194c208864b0712 0x196400b800b081e 0x1a94317401b8cbe 0x10841c2834b06a2) (w 0x194c1c4801b0772 0x104420787030c96 0x1834001861f0016 0x196400b84330c82))) (q (q (w 0xe1200dc0070cbe 0x1d3c05f85950ed6 0x1af436040298822 0xa4246402f809a) (w 0x6c00b84330e06 0x1834001865f000e 0x18a2003c6590c82 0xe5200bc6190596)) (q (w 0xb0c16586550e5e 0x6d4249401b800e 0xa600386d9090a 0xc5a01bc3270cad) (w 0x101410787a1045a 0x195c0038481090a 0xfcc36685048073 0xe24126875f0bfa)))))) (q (q (q (q (q (w 0x180419486508077 0x106020865a80a7 0x16e32485ff0651 0x2400780130a2d) (w 0xef4208837c80bf 0xc3db859280c3 0xec4002825880cf 0xf04217811b0072)) (q (w 0x1e8402d812d0822 0x1014107875f07b2 0x17bc391848507e6 0x1abc19c809d014e) (w 0xc4428285010dd6 0x9e41c182f3047a 0x104165839100a6 0x18b418a861d00ce))) (q (q (w 0x91411c852f0e2a 0x1c178824105d6 0x16a01cc3210006 0xe42fe8091871a) (w 0x10418883150c3a 0x14bc38a862d00ce 0x1c17882eb0472 0x90412283210006)) (q (w 0x1c3c13787b28073 0xd541424067848e 0x1c8c1a58332812b 0xb2c28083f30d5e) (w 0x18b413c85fd0ebe 0x1c3c02d861d012a 0x17c18880070006 0x3cc3d0405b8ca2)))) (q (q (q (w 0x1e1204fc0f501de 0x104403340a986c6 0x2a4297805b0722 0xe4003805f013e) (w 0x59c3d2405b8082 0x19a437580c50752 0x9341c485050826 0x9e42fe85770076)) (q (w 0x17d403085f908e2 0xc4419480530012 0x16c18d80410706 0xccc35885fc8077) (w 0xd2c13c82cb0c62 0x184c31986230b86 0x25401d839b0a8a 0xe0c18880070006))) (q (q (w 0x16c18d80410072 0x14e0ed82228077 0x175a033c5690baa 0x19c1c4856b00a6) (w 0x10d421c818d09ba 0x142428084e90272 0x7442ea405382f2 0xe4c2b4811b0102)) (q (w 0x14c1a2807b0bfa 0x88a029c4130596 0x19e0ed810109ce 0xf540ee8151019d) (w 0x131c375822302d6 0x10dc29d853709d2 0x19c2e784dd031a 0x9e408a8389009e))))) (q (q (q (q (w 0x2dc2a986170b36 0x14c02885650c2a 0x5e420980c5000e 0xe24187850080a7) (w 0xd2430786270972 0x7440a581f900f6 0x6342c8811b01ce 0x2560ac824309ba)) (q (w 0x1b0a054c567000d 0x2540628057051a 0xa24103815900a6 0x8dc23480e50656) (w 0x1ebc226846d0486 0x121c1c187f70826 0x3ec20183630dde 0x16c18d803b000e))) (q (q (w 0xc18880390082 0x2dc0544053849a 0x11a407280530002 0x100c37784870f5e) (w 0xec1b18243046e 0x16c18d832b000e 0x76c02540538072 0x1ac2f385d50326)) (q (w 0x46c2ab80a9009e 0x14c1c985690312 0x11b406280e502b2 0x1bbc243841308d2) (w 0xd8c20187f70f5e 0xec121823701f6 0x10401c8383000e 0xee02d832b0636)))) (q (q (q (w 0xe6423486910dcd 0xfdc33e840f0cda 0xc9c1c180070076 0x4bc0fa403b80b6) (w 0x81c2f780a7026e 0x10cc010852c8097 0x4a43d6849d0076 0x3140258215023e)) (q (w 0x17c01c835d0826 0x9bc1cf83d1013e 0xe0c21980210ca2 0x14e003803b090e) (w 0x134c0e1807d0ae1 0x6b42ed810100a6 0x121c328804b0f5a 0x3141e8811f0252))) (q (q (w 0xe0c1cf835d0826 0x9bc04f805f0072 0x1c01d84330042 0x7e405d821a8097) (w 0x12c316872d0376 0x121c3778039065e 0xf44075853f000e 0xec2198021073e)) (q (w 0x214041404b84de 0x187402b81d10bb6 0x314025831d0132 0xf442098129023e) (w 0xc44003839f06ba 0x8404f805f0072 0x9bc1c1803b0866 0xf0408587a08097))))))) (q (q (q (q (q (q (w 0xe0c02586490822 0x121c37784330042 0x17ba025c0070076 0x13743e4818d0126) (w 0x1872029c0c502f2 0x131418e849d0fb6 0x10ec033816d0ae2 0x48410f80530bb6)) (q (w 0x192406287a10312 0x1044209817902b2 0x81c02584290862 0xe0c00386ef090e) (w 0xec21980210ca2 0x16fc12680908097 0x1c3c30e83110006 0x17c04f83230ae2))) (q (q (w 0x15c01d84330042 0x314003804b0806 0x6ca025c0030e7a 0x11f41e0848702b2) (w 0xfdc33e80730d5a 0xe0c025879f07da 0x27c02f80070072 0xdfc01d84330042)) (q (w 0xc3eb81d68073 0xe432b83210636 0xee19883d3000e 0xca005c4190015) (w 0x7bc0a8801900c6 0xea401681a707b6 0x43c1c4824d0ebe 0x19a434586030c8a)))) (q (q (q (w 0xce409c85050dd6 0xb2c17e85010d5e 0x594188800b04f2 0xc6c30c803b0caa) (w 0x186403f80390cae 0x195c195856d0636 0x1fc2b6400b8072 0x195c18d86190656)) (q (w 0x44c17e40198072 0x186418882cb0032 0x195c195856d0636 0x6600580c50072) (w 0xe1c1ea810d0a55 0x19543b481d707e6 0x15b418d86190032 0xc8427283630656))) (q (q (w 0x1c01c80370cae 0x2c06282790662 0x27428182fc8017 0xa5c3e683470586) (w 0xe243fd86448033 0x4e40d88435018a 0x14242808725096a 0xb0c17282fd000a)) (q (w 0xf4c3b483910caa 0x642408469089a 0x1864195856d00fe 0x18a400183110636) (w 0xc8427283630016 0xe432b8007006e 0x88403a817a800b 0xb1c06283ab0466))))) (q (q (q (q (w 0xecc17e841901f2 0x191424a8695075a 0x924126824b095e 0x2ec06080c90b12) (w 0x11a40028349013a 0x120424386550722 0x18d403f80190ed2 0xc4400185a50c06)) (q (w 0xcac2b6831b0c32 0xc8427283630512 0x18a41e980370cae 0x1600380390016) (w 0x18a43a080570991 0xff43b486550e0e 0x186418880030c9a 0xd8c195856d0636))) (q (q (w 0xdc32b832109ca 0x1601c8005000e 0x1a2c17e827b054d 0x12c4127824b0d2a) (w 0x134066802f095e 0x14541a783348017 0x9dc11384a9014a 0x66357868b054e)) (q (w 0x1a7a014c4150051 0xb60368305012e 0x17ac24281930fc5 0xd0c16180ad0176) (w 0x74a019c0070006 0xde16581490712 0x10543f380150925 0x93c125864504f6)))) (q (q (q (w 0x19340168619049a 0x1abc34582a704f2 0x14c425684b10492 0x162403c804d0d8a) (w 0x34c0de85590dae 0x169432b800701ae 0x141c282ad0c6a 0x6200ac6290006)) (q (w 0x12b425882f90626 0x13405a86c10016 0x180c2d280d900fe 0x141c282ad0c6a) (w 0x542b686290006 0x2e2ac824b049e 0x9d413c80290c99 0x1cac25686af0672))) (q (q (w 0x116400d873508e6 0xad4200858900f2 0x934322800b01aa 0x18dc3028657000e) (w 0x18a40018005070a 0x1cd2005c0150ada 0x1c5c00d807f004e 0xad4200858908b2)) (q (w 0xe1432b800701aa 0xba00cc003000a 0x2c00c855900fe 0xe1415686370c0a) (w 0x15b43148003000a 0x8542f5400b802a 0x36429880c3014e 0x1da4173806900e2)))))) (q (q (q (q (q (w 0xc2c1608759053a 0xab432b80070cf2 0x2c30c80150c52 0xc1c286d70ab2) (w 0x1ec0174019800a 0xe1415685590032 0x124a00cc003000a 0x1c3dc84850426)) (q (w 0xffc249401b8cae 0x121424085b7036a 0x11cc3958657000e 0xaec15a840108b2) (w 0x18dc3028657000e 0x9e0018005070a 0x1eec0f1815f0925 0x1a7c3b480d105aa))) (q (q (w 0x1b5c00c824900da 0x540058619004e 0x141c28657000e 0x11ac021400b8006) (w 0x23424984eb0502 0x100432b800703be 0x25c30283850c6e 0x1ca200ac003000a)) (q (w 0xd1a00cc45b036a 0x9e38882490ee6 0xab40458015061a 0xe1431b84010ab2) (w 0x2c30280050006 0x25c0138304802b 0x1564156801503d6 0xc1c286370802)))) (q (q (q (w 0x2c00c8605000a 0x1b5200ac0070cae 0x1914027822304a2 0xb643b180c50dfa) (w 0x198c2c485eb0412 0x1e8c14982850f7a 0xa0422780150c32 0x195c0ea80190926)) (q (w 0x1564003800b055a 0xc1c286370802 0x176200ac605000a 0x26c34680890a3e) (w 0x2c428c802b095a 0x27403285eb01b2 0x1e8c10382190426 0x1d641498487068e))) (q (q (w 0x195422d82c10926 0x5434f847304d6 0x1564003800b0cae 0xc1c286370802) (w 0x3a200ac605000a 0x194057809b010e 0xd1c2de87a30436 0xb043ac8293090e)) (q (w 0x7a423a826b0256 0x3b4001838501a6 0x14395844f01d6 0x36400cc657000e) (w 0xc1c286370802 0x13f2013c605000a 0x1c44153807b017a 0x1762014c04d04ea))))) (q (q (q (q (w 0xc3409c808d0066 0x14640748249095a 0x16f404e80ab0a62 0xab40138029068e) (w 0x18dc20085590016 0x19543028003070a 0x1400a872b089e 0x4d2013c657000e)) (q (w 0x93400681c305b2 0x17641a080810c8a 0x9ac3df81d5023a 0x1394142826304da) (w 0x9c30c87a30526 0x1cac22780190ada 0x181432b8401002a 0x141c282ad0c6e))) (q (q (w 0x36003800b0006 0x11cc395801b09c1 0xeec22c87290502 0x140038003001a) (w 0x45a005c00b0cae 0x11142918645070e 0x8cc127844f0e5e 0xb1413d82770caa)) (q (w 0xcdc32682c3002e 0x1abc38084ed066a 0x1e400884ad095e 0x180c2d286570c32) (w 0x1a4412f834b0c6a 0xd5431486370c0a 0x1c00583670b12 0x12a422182a8801b)))) (q (q (q (w 0xcdc168827700aa 0x12c402c86af0d16 0x25c06480d9095a 0xb0c164826500f6) (w 0xd2c31a86030b4a 0x1954314825f06c6 0x1b413384750492 0x1a4400f800506be)) (q (w 0x18140018637001a 0xd9c1aa80790cae 0xfa008c0070016 0xe24062864d082e) (w 0x1b6c362843500ae 0xcd4289850d096a 0xd8c1a580790022 0x19541b385890c52))) (q (q (w 0x11343d3838f0c8a 0x1b4133846f08f2 0xc1af8355003e 0x3431b86050d22) (w 0x1c00580050cae 0x3623c803c8017 0x11ba008c0770be9 0x3200ac7650dd2)) (q (w 0xfd4233859508d6 0x116c00286810006 0x6ca006c00708b2 0x7fc23b8121035e) (w 0x11fc1e3806f0402 0x1c5200bc4050d22 0xb8200cc40307ee 0x14d200dc4590cee)))))))) (q (q (q (q (q (q (w 0x9e13c83890e36 0x9e41c4814d0665 0x2430085f908e2 0xe141a5869106aa) (w 0xfcc1cd83c7084a 0x103c336402987ee 0xe74233402b8c02 0xe0406d402d8b86)) (q (w 0x1b9a017c3550d22 0x9e4019c6510456 0x12c4124868b054e 0x18b405086c50a62) (w 0x27c2ca804d000e 0xc1c282ad00be 0x146201cc00b000a 0x9d404e82a70d76))) (q (q (w 0xe4169834306b2 0xe142ca82ad0572 0x157402680d30b1a 0x2c04f805f01ae) (w 0xe60018007000a 0x18b400f80db0089 0xd2c1aa86910702 0x15742c6804d0072)) (q (w 0x27c02f80d301ae 0x163201cc0070016 0x31402b84a10142 0x1b432882670aa2) (w 0x18b400f80d901b6 0xd7c1b386910702 0x27c02f834b06aa 0xc00380050016)))) (q (q (q (w 0x1074243401f8072 0xca01dc215091a 0xa9c15482790492 0x165433984b10d16) (w 0x36401d85ef055a 0xe1404f805f057e 0x2c01c801f000a 0x121a019c003000e)) (q (w 0xb4c16e80190176 0x157402680330c5a 0xe142ca82bf01b2 0x27c02f8039003e) (w 0xc00380050016 0x9d404e84f88033 0x192200fc34306b2 0x14c412680238046))) (q (q (w 0x157400c861d013a 0x1b9c16b8391057e 0xbbc2408425083a 0x119c15682b9003e) (w 0x1c04f805f0702 0x8a019c00b0006 0x1bd409c84cb0712 0xd1c13a82a709ea)) (q (w 0x194420e84250066 0x1b9c24080410722 0x6400f82ef05ae 0x1c1c082b9055a) (w 0x17c00584670006 0x34c2c6401f813e 0x334362807f0ae2 0xe1c3d480408047))))) (q (q (q (q (w 0x1b9c2798779089a 0x1924328841107ee 0x1a2c15386d504f2 0x8c25684b10272) (w 0xe04233801f0c5a 0x27c02f82ad0566 0x6430e80070016 0xe1c3bf8648803f)) (q (w 0x1f1427987310772 0xd7c1fb840f005e 0x8c257870106c6 0x7c1c283550c5a) (w 0x27c02f80190c3a 0xc00380050016 0x1944276858c8067 0x8c25686af0066))) (q (q (w 0xd2c1aa83670c5a 0x1c002801f070a 0x7e00c861d0006 0x17bc02380310039) (w 0x194431686f700ba 0x1a4403f827108fe 0x10b4039834b06aa 0x6141c28571085e)) (q (w 0x104c15f80d501ae 0x15c02680c50aba 0x6430e801f0092 0x1c001805f013e) (w 0x133200cc00b000a 0x76005800300ae 0x1a00fc7ed0861 0x15842ca402386aa)))) (q (q (q (w 0x8c3498545070a 0x2c00280070006 0x1a2c37d40238032 0xab422c84b10dce) (w 0x17541c285950fb6 0xc31285ff0c2a 0x133c0778023003a 0x640058007000a)) (q (w 0x28406985788063 0x1f6c065836f051a 0x133c011801d019a 0xce00c800b000a) (w 0x12c434587490da9 0x7400280030066 0x16542ba83848067 0x1c00180110002))) (q (q (w 0x2c1e480ef000a 0x1f0c1c840398032 0xf2435c84110ec2 0xe401980308077) (w 0x1400580190076 0x11642ca4031800e 0xc01880770e56 0x64002800b01de)) (q (w 0x48400f4031800e 0x1dc01a84750df2 0xce01d83c90d72 0xa9c05185f90019) (w 0xab406684b10d16 0x4840f48431051a 0x1f0c395847508f2 0xec26783c9003a)))))) (q (q (q (q (q (w 0x6401180310066 0xc00380050016 0xe24165850a801b 0x69404780010632) (w 0x25c0f281d50166 0x60406c80c508ea 0xd2c1b3818702a6 0xae42ca801f020e)) (q (w 0xc11a823d078e 0x84219801d000a 0x1c07980f10032 0xc613c83d30016) (w 0x3c00985af09dd 0x261b386910012 0x84c25080a70631 0xe1424382a1057e))) (q (q (w 0x7400280030012 0x2c003840501e6 0x17fa004c03107a6 0x11642ca8011006e) (w 0x1204156818b089a 0x241a58385090e 0x6401080050006 0x2c003840501e6)) (q (w 0x69437f85e88013 0x12c406c81e50986 0x61c0a983f5018a 0x7c20986c502f2) (w 0xf1c08387f90b0e 0xd9c3488467005e 0x84219801d06be 0x2401580f10032)))) (q (q (q (w 0x1400580f3080a 0x1652007c003000e 0xac00780138ede 0xc07984050012) (w 0x2c00c8005000e 0x3e01580128013 0x200422d813308ed 0x3a018c3f7084a)) (q (w 0x3e1c280310a8a 0x18ca018c68108cd 0xfd2019c3990cfa 0xcc01788010172) (w 0x3c1af802b0062 0x11e430086888057 0xd8c015839b07ee 0x3e219800f06be))) (q (q (w 0x29c20f80170af5 0x128400f809d0142 0xd2c1b38479078e 0xe6c2ca8467048e) (w 0xd7c3ae40178806 0x14005801908b2 0x9a015c003000e 0x442ff82cb0052)) (q (w 0xfcc015801700c2 0x340108009001e 0x140058019003a 0x177a00bc003000e) (w 0x93429286b3014e 0x18400885ff01ee 0xccc07f84348023 0xaac27a86af0272))))) (q (q (q (q (w 0xb2c13c8389049a 0x29c2da8672804f 0xe4c29285e68053 0x1d94088802c8057) (w 0xd2c00a8050805b 0xa425082c30596 0xe4c015845b014e 0x3c13c8011005a)) (q (w 0x7400680090042 0x2c00c80170006 0x1aca00ac007000a 0x29c01480010f16) (w 0x54013827903da 0x34004800f002e 0x7400580210006 0x600380050032))) (q (q (w 0xd2c345835b0709 0x9e406584a10962 0x14415c84f68053 0x9e4008802d070a) (w 0x3c00b8015004e 0x84001800d0012 0x1400c801d0016 0x14942bd4015800e)) (q (w 0xae400d4027891e 0x12441c280150912 0xa4050802706ce 0x5c008802d0002) (w 0xc004800f04f2 0x8c00e8005000e 0x640108433001a 0x1fcc23b40018016)))) (q (q (q (w 0x116c1c28485036a 0x188c00c845b004a 0x2c01180010bf2 0x260018007000a) (w 0x17440d281190bc5 0x31406c81d503ca 0x104c174815307ea 0xf1c3fc801f0c4e)) (q (w 0xd9c3488381005e 0x18842fb80210866 0xb431280030c46 0x34004849f080a) (w 0x1400580190bf2 0x4c0118001000e 0x188c004849f080a 0x8c00680010bf2))) (w 0x1c001800b0032 0xa 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h15 h31 h32 h39 h55 h59 h61 h64 h79 h80 h95 h96 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u60 := (R u64 (R u63 (R u32 Z3271 32) 63) 64)
  have u56 := (R u64 (R u63 (R u32 Z3273 32) 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1091260 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1497 u95 95) u125 125),Z2789,Z4094⟩,⟨Z522,Z1898,(R (R Z3224 u125 125) u128 128),Z522⟩,⟨Z935,(R (R Z2196 u47 47) u59 59),Z3718,Z935⟩,⟨Z1212,(R u112 (R u80 Z2476 80) 112),Z3951,Z1212⟩⟩,⟨⟨(R u65 Z129 65),(R u64 (R u32 Z1624 32) 64),Z2891,Z4125⟩,⟨(R u15 Z622 15),(R u98 Z1950 98),Z3341,(R u15 Z622 15)⟩,⟨(R u82 Z1007 82),(R u112 Z2261 112),Z3791,(R u82 Z1007 82)⟩,⟨Z1282,Z2610,Z4006,Z1282⟩⟩,⟨⟨(R Z270 u2 2),(R u98 Z1739 98),Z2948,(R Z4152 u62 62)⟩,⟨(R u80 Z713 80),(R Z2060 u103 103),Z3539,(R u80 Z713 80)⟩,⟨Z1053,Z2313,Z3866,Z1053⟩,⟨(R (R Z1364 u31 31) u59 59),Z2680,Z4028,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z414 1),(R u34 Z1802 34),Z3013,(R u1 Z414 1)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2111,Z3596,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1121 82),(R u112 Z2368 112),Z3922,(R u82 Z1121 82)⟩,⟨Z1428,Z2732,Z4054,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1503 32),Z2799,(R Z4100 u60 60)⟩,⟨Z548,Z1905,(R Z3229 u128 128),Z548⟩,⟨Z961,(R Z2217 u123 123),Z3724,Z961⟩,⟨Z1227,Z2499,(R Z3957 u56 56),Z1227⟩⟩,⟨⟨(R Z188 u66 66),(R u34 (R u1 Z1668 1) 34),(R Z2906 u128 128),(R Z4129 u56 56)⟩,⟨Z650,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3458,Z650⟩,⟨(R u82 Z1011 82),(R u112 Z2267 112),Z3806,(R u82 Z1011 82)⟩,⟨Z1287,(R (R Z2620 u55 55) u59 59),Z4011,Z1287⟩⟩,⟨⟨Z300,Z1746,(R (R Z2961 u123 123) u125 125),(R Z4156 u60 60)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2070,Z3560,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1070,(R Z2328 u125 125),Z3899,Z1070⟩,⟨Z1375,Z2691,(R Z4032 u60 60),Z1375⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1829 98),Z3111,(R u65 Z441 65)⟩,⟨(R u82 Z901 82),(R u34 Z2125 34),Z3619,(R u82 Z901 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2380,Z3934,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1440,(R Z2747 u125 125),Z4060,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1534,(R u127 Z2837 127),Z4116⟩,⟨(R Z561 u79 79),(R u34 Z1924 34),Z3318,(R Z561 u79 79)⟩,⟨Z966,Z2223,Z3739,Z966⟩,⟨Z1247,Z2539,Z3982,Z1247⟩⟩,⟨⟨(R u65 Z226 65),(R u98 (R u65 Z1695 65) 98),(R Z2911 u128 128),Z4142⟩,⟨(R Z665 u79 79),(R (R Z2037 u48 48) u56 56),Z3464,(R Z665 u79 79)⟩,⟨Z1027,Z2276,Z3830,Z1027⟩,⟨(R u82 Z1319 82),Z2643,(R Z4015 u62 62),(R u82 Z1319 82)⟩⟩,⟨⟨(R u15 Z314 15),Z1770,Z2994,(R Z4160 u60 60)⟩,⟨(R u80 Z814 80),Z2083,Z3577,(R u80 Z814 80)⟩,⟨(R u18 Z1083 18),(R u112 Z2356 112),Z3905,(R u18 Z1083 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2697,Z4040,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1841 98),(R (R Z3119 u123 123) u128 128),(R u65 Z450 65)⟩,⟨(R u82 Z910 82),(R u98 Z2154 98),Z3639,(R u82 Z910 82)⟩,⟨(R Z1177 u95 95),(R u112 Z2462 112),(R Z3938 u60 60),(R Z1177 u95 95)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z2752 u125 125),(R Z4064 u62 62),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1546,(R u127 Z2850 127),(R Z4120 u56 56)⟩,⟨(R u80 Z598 80),(R u98 Z1942 98),Z3333,(R u80 Z598 80)⟩,⟨(R u18 Z983 18),(R u112 Z2254 112),Z3763,(R u18 Z983 18)⟩,⟨Z1268,(R u98 (R u82 Z2583 82) 98),Z3992,Z1268⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1732 98),(R (R Z2935 u59 59) u61 61),Z4148⟩,⟨(R Z695 u16 16),(R u112 Z2054 112),Z3495,(R Z695 u16 16)⟩,⟨Z1039,(R (R Z2302 u47 47) u61 61),Z3840,Z1039⟩,⟨(R u82 Z1332 82),Z2647,Z4021,(R u82 Z1332 82)⟩⟩,⟨⟨Z353,(R Z1794 u103 103),Z3003,(R (R Z4164 u56 56) u62 62)⟩,⟨(R (R u80 (R Z824 u79 79) 80) u96 96),Z2100,Z3591,(R (R u80 (R Z824 u79 79) 80) u96 96)⟩,⟨(R u82 Z1113 82),Z2361,(R Z3914 u56 56),(R u82 Z1113 82)⟩,⟨(R u32 Z1399 32),(R (R Z2724 u55 55) u61 61),(R Z4046 u56 56),(R u32 Z1399 32)⟩⟩,⟨⟨(R Z510 u66 66),(R u39 Z1866 39),Z3220,(R Z510 u66 66)⟩,⟨Z917,Z2172,Z3684,Z917⟩,⟨Z1182,(R u112 (R u80 Z2468 80) 112),Z3944,Z1182⟩,⟨Z1479,Z2782,Z4084,Z1479⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1498 u125 125),Z2793,(R Z4095 u56 56)⟩,⟨(R u15 Z524 15),(R Z1900 u103 103),(R (R Z3225 u125 125) u128 128),(R u15 Z524 15)⟩,⟨Z948,Z2197,Z3719,Z948⟩,⟨Z1215,(R u112 (R u80 Z2479 80) 112),Z3954,Z1215⟩⟩,⟨⟨(R u65 Z130 65),(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2895,Z4126⟩,⟨Z628,Z1955,Z3372,Z628⟩,⟨(R u82 Z1008 82),(R u112 Z2262 112),Z3799,(R u82 Z1008 82)⟩,⟨Z1283,(R (R Z2615 u55 55) u59 59),Z4008,Z1283⟩⟩,⟨⟨Z281,(R u98 Z1740 98),Z2958,Z4153⟩,⟨Z722,Z2064,Z3540,Z722⟩,⟨Z1058,(R Z2323 u125 125),Z3875,Z1058⟩,⟨(R (R Z1366 u31 31) u59 59),Z2681,Z4029,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1826 98),Z3015,(R u1 Z423 1)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2112,Z3613,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1126,(R u112 Z2369 112),Z3923,Z1126⟩,⟨Z1429,Z2733,Z4055,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1512 32),Z2802,(R Z4101 u62 62)⟩,⟨Z554,(R u34 Z1906 34),(R u127 Z3260 127),Z554⟩,⟨Z963,(R Z2219 u123 123),Z3735,Z963⟩,⟨(R Z1234 u96 96),Z2525,Z3958,(R Z1234 u96 96)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 (R u65 Z1689 65) 98),(R Z2907 u128 128),Z4130⟩,⟨Z653,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3460,Z653⟩,⟨(R u82 Z1012 82),(R u112 Z2268 112),Z3809,(R u82 Z1012 82)⟩,⟨(R u18 Z1293 18),Z2623,Z4012,(R u18 Z1293 18)⟩⟩,⟨⟨(R u15 Z308 15),(R u39 Z1751 39),(R (R Z2964 u123 123) u125 125),(R Z4157 u62 62)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z2076,Z3572,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1072,Z2329,Z3900,Z1072⟩,⟨(R (R Z1389 u95 95) u123 123),Z2692,(R Z4033 u62 62),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1836 98),Z3112,(R u65 Z446 65)⟩,⟨(R u82 Z906 82),(R u98 Z2145 98),Z3620,(R u82 Z906 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u127 (R u112 Z2411 112) 127),Z3935,(R (R Z1153 u31 31) u55 55)⟩,⟨(R Z1441 u96 96),(R Z2748 u125 125),(R Z4061 u56 56),(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1535,(R u127 Z2841 127),Z4117⟩,⟨(R Z588 u16 16),(R u98 Z1932 98),Z3325,(R Z588 u16 16)⟩,⟨Z967,Z2227,Z3741,Z967⟩,⟨Z1248,(R u34 (R u18 Z2557 18) 34),Z3984,Z1248⟩⟩,⟨⟨(R u65 Z227 65),(R u34 (R Z1729 u2 2) 34),Z2912,Z4144⟩,⟨(R Z666 u79 79),(R u112 Z2051 112),Z3465,(R Z666 u79 79)⟩,⟨Z1032,(R (R Z2297 u47 47) u61 61),Z3835,Z1032⟩,⟨(R u82 Z1323 82),(R Z2644 u123 123),(R Z4016 u62 62),(R u82 Z1323 82)⟩⟩,⟨⟨(R u15 Z317 15),Z1780,Z2995,(R Z4161 u62 62)⟩,⟨(R u112 (R u80 Z816 80) 112),Z2091,Z3578,(R u112 (R u80 Z816 80) 112)⟩,⟨(R u82 Z1103 82),(R u112 Z2357 112),Z3907,(R u82 Z1103 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2700,Z4043,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z452 65),Z1850,(R (R Z3120 u123 123) u128 128),(R u65 Z452 65)⟩,⟨(R u82 Z912 82),(R u98 Z2157 98),Z3651,(R u82 Z912 82)⟩,⟨(R Z1179 u95 95),(R u112 Z2463 112),(R Z3939 u62 62),(R Z1179 u95 95)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2753,Z4081,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1547 u96 96),(R Z2855 u103 103),Z4121⟩,⟨Z615,(R u98 Z1943 98),Z3335,Z615⟩,⟨(R u82 Z997 82),(R u112 Z2255 112),Z3786,(R u82 Z997 82)⟩,⟨Z1274,(R u98 (R u82 Z2586 82) 98),Z3995,Z1274⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1735 98),(R (R Z2938 u59 59) u61 61),(R Z4149 u60 60)⟩,⟨(R u80 Z700 80),(R u112 Z2055 112),Z3496,(R u80 Z700 80)⟩,⟨Z1043,Z2303,Z3841,Z1043⟩,⟨(R u82 Z1334 82),(R (R Z2673 u56 56) u60 60),Z4023,(R u82 Z1334 82)⟩⟩,⟨⟨(R u80 Z393 80),(R Z1795 u103 103),Z3004,(R Z4165 u60 60)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2102,Z3593,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1114 82),Z2363,Z3915,(R u82 Z1114 82)⟩,⟨(R u32 Z1400 32),(R (R Z2726 u55 55) u61 61),(R Z4048 u60 60),(R u32 Z1400 32)⟩⟩,⟨⟨Z512,(R u39 Z1867 39),Z3221,Z512⟩,⟨Z922,(R (R Z2191 u47 47) u59 59),Z3686,Z922⟩,⟨(R u32 Z1184 32),(R u112 (R u80 Z2470 80) 112),Z3945,(R u32 Z1184 32)⟩,⟨Z1490,Z2783,Z4089,Z1490⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1499 u95 95) u125 125),Z2794,(R Z4096 u56 56)⟩,⟨(R u15 Z531 15),(R Z1901 u103 103),(R (R Z3226 u125 125) u128 128),(R u15 Z531 15)⟩,⟨Z950,Z2198,Z3721,Z950⟩,⟨Z1218,(R (R u112 Z2482 112) u128 128),Z3955,Z1218⟩⟩,⟨⟨Z139,(R u34 (R u1 Z1663 1) 34),Z2897,Z4127⟩,⟨(R u15 Z631 15),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3434,(R u15 Z631 15)⟩,⟨(R u82 Z1009 82),Z2265,Z3803,(R u82 Z1009 82)⟩,⟨Z1285,(R (R Z2616 u55 55) u59 59),(R Z4009 u56 56),Z1285⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1742 98),(R (R Z2959 u123 123) u125 125),(R Z4154 u56 56)⟩,⟨(R u15 Z735 15),Z2065,Z3542,(R u15 Z735 15)⟩,⟨Z1064,(R Z2325 u125 125),Z3881,Z1064⟩,⟨(R (R Z1367 u31 31) u59 59),Z2682,(R Z4030 u56 56),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1827 98),Z3016,(R u65 Z437 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2114,Z3614,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1129,(R u112 Z2370 112),Z3929,Z1129⟩,⟨Z1430,Z2739,Z4058,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1532,Z2804,(R Z4102 u62 62)⟩,⟨Z558,(R u34 Z1911 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z558⟩,⟨Z964,(R Z2221 u123 123),Z3737,Z964⟩,⟨Z1235,Z2537,(R Z3959 u60 60),Z1235⟩⟩,⟨⟨(R u1 Z205 1),(R u98 (R u65 Z1692 65) 98),(R Z2909 u128 128),(R Z4131 u60 60)⟩,⟨Z654,Z2011,Z3462,Z654⟩,⟨Z1023,Z2269,Z3810,Z1023⟩,⟨(R u18 Z1296 18),(R Z2641 u123 123),(R Z4013 u60 60),(R u18 Z1296 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u39 Z1763 39),Z2965,(R Z4158 u56 56)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z2077,Z3574,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1074,Z2338,Z3901,Z1074⟩,⟨(R (R Z1390 u95 95) u123 123),Z2693,Z4037,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1837 98),Z3113,(R u65 Z447 65)⟩,⟨(R u82 Z907 82),(R u98 Z2148 98),Z3632,(R u82 Z907 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u127 (R u112 Z2414 112) 127),(R Z3936 u56 56),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1447,(R Z2750 u125 125),Z4062,Z1447⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1536,(R u127 Z2843 127),Z4118⟩,⟨(R Z590 u16 16),(R u98 Z1936 98),Z3327,(R Z590 u16 16)⟩,⟨Z970,(R u112 Z2250 112),Z3745,Z970⟩,⟨Z1259,(R u34 (R u18 Z2560 18) 34),Z3986,Z1259⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1730 98),(R (R Z2933 u59 59) u61 61),(R Z4145 u56 56)⟩,⟨Z671,(R u112 Z2052 112),Z3467,Z671⟩,⟨Z1037,(R (R Z2299 u47 47) u61 61),Z3837,Z1037⟩,⟨(R u82 Z1325 82),(R Z2645 u123 123),Z4017,(R u82 Z1325 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1781,Z2997,(R Z4162 u56 56)⟩,⟨(R u112 (R u80 Z818 80) 112),Z2093,Z3579,(R u112 (R u80 Z818 80) 112)⟩,⟨(R u82 Z1107 82),(R u112 Z2358 112),Z3911,(R u82 Z1107 82)⟩,⟨Z1394,(R (R Z2721 u55 55) u61 61),Z4044,Z1394⟩⟩,⟨⟨Z471,Z1852,(R (R Z3122 u123 123) u128 128),Z471⟩,⟨(R u82 Z914 82),(R u98 Z2160 98),Z3682,(R u82 Z914 82)⟩,⟨(R Z1180 u95 95),(R u112 (R u80 Z2465 80) 112),Z3942,(R Z1180 u95 95)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2779 u56 56) u62 62),Z4082,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1552 u96 96),Z2888,(R Z4122 u60 60)⟩,⟨Z618,(R u98 Z1944 98),Z3337,Z618⟩,⟨(R u82 Z998 82),(R u112 Z2256 112),Z3787,(R u82 Z998 82)⟩,⟨Z1277,(R u98 (R u82 Z2587 82) 98),Z3996,Z1277⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1736 98),Z2946,(R Z4150 u60 60)⟩,⟨(R u80 Z701 80),Z2056,Z3524,(R u80 Z701 80)⟩,⟨Z1044,Z2307,Z3854,Z1044⟩,⟨Z1349,Z2678,Z4024,Z1349⟩⟩,⟨⟨Z402,(R Z1798 u103 103),Z3007,(R Z4166 u62 62)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2103,Z3594,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1115 82),Z2365,(R Z3916 u60 60),(R u82 Z1115 82)⟩,⟨(R u32 Z1406 32),Z2729,(R Z4049 u62 62),(R u32 Z1406 32)⟩⟩,⟨⟨(R u15 Z518 15),Z1886,Z3222,(R u15 Z518 15)⟩,⟨Z924,(R (R Z2193 u47 47) u59 59),Z3688,Z924⟩,⟨(R u32 Z1187 32),(R u112 Z2472 112),Z3948,(R u32 Z1187 32)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2787,Z4090,(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1500,Z2795,Z4098⟩,⟨Z547,(R Z1904 u103 103),(R (R Z3227 u125 125) u128 128),Z547⟩,⟨Z952,Z2200,Z3722,Z952⟩,⟨Z1224,Z2488,Z3956,Z1224⟩⟩,⟨⟨Z146,(R u34 (R u1 Z1666 1) 34),Z2898,Z4128⟩,⟨(R u15 Z634 15),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3439,(R u15 Z634 15)⟩,⟨(R u82 Z1010 82),(R u112 Z2266 112),Z3805,(R u82 Z1010 82)⟩,⟨Z1286,(R (R Z2619 u55 55) u59 59),(R Z4010 u56 56),Z1286⟩⟩,⟨⟨(R Z298 u66 66),(R u98 (R Z1745 u66 66) 98),(R (R Z2960 u123 123) u125 125),Z4155⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z2067,Z3543,(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1069,(R Z2326 u125 125),Z3896,Z1069⟩,⟨Z1370,Z2690,Z4031,Z1370⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1828 98),Z3017,(R u65 Z440 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2115,Z3617,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1141,(R u112 Z2371 112),Z3933,Z1141⟩,⟨Z1436,Z2742,Z4059,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1533,(R u127 Z2834 127),Z4114⟩,⟨(R Z559 u79 79),(R u34 Z1918 34),Z3317,(R Z559 u79 79)⟩,⟨Z965,(R Z2222 u123 123),Z3738,Z965⟩,⟨Z1236,Z2538,(R Z3960 u62 62),Z1236⟩⟩,⟨⟨(R u1 Z206 1),(R u98 (R u65 Z1694 65) 98),(R Z2910 u128 128),(R Z4132 u62 62)⟩,⟨Z664,(R u39 Z2015 39),Z3463,Z664⟩,⟨Z1025,Z2273,Z3817,Z1025⟩,⟨(R u82 Z1316 82),(R Z2642 u123 123),(R Z4014 u60 60),(R u82 Z1316 82)⟩⟩,⟨⟨(R u39 Z310 39),(R u39 Z1764 39),Z2992,Z4159⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2080,Z3575,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1076,(R (R Z2355 u48 48) u62 62),Z3902,Z1076⟩,⟨(R Z1391 u123 123),Z2696,Z4039,(R Z1391 u123 123)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),(R u65 Z449 65)⟩,⟨(R u82 Z909 82),(R u98 Z2151 98),Z3635,(R u82 Z909 82)⟩,⟨(R Z1176 u95 95),(R u127 Z2420 127),Z3937,(R Z1176 u95 95)⟩,⟨Z1464,(R Z2751 u125 125),(R Z4063 u60 60),Z1464⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1545,(R u127 Z2847 127),Z4119⟩,⟨(R u80 Z597 80),(R u98 Z1937 98),Z3328,(R u80 Z597 80)⟩,⟨(R u18 Z974 18),Z2252,Z3756,(R u18 Z974 18)⟩,⟨Z1265,(R u98 (R u82 Z2577 82) 98),Z3990,Z1265⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1731 98),(R (R Z2934 u59 59) u61 61),(R Z4146 u56 56)⟩,⟨(R Z694 u16 16),Z2053,Z3488,(R Z694 u16 16)⟩,⟨Z1038,(R (R Z2300 u47 47) u61 61),Z3839,Z1038⟩,⟨(R u82 Z1329 82),(R Z2646 u123 123),Z4018,(R u82 Z1329 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z1793 u103 103),Z2998,(R (R Z4163 u56 56) u60 60)⟩,⟨(R u112 (R u80 Z821 80) 112),Z2096,Z3589,(R u112 (R u80 Z821 80) 112)⟩,⟨(R u82 Z1109 82),(R u112 Z2359 112),Z3912,(R u82 Z1109 82)⟩,⟨(R u32 Z1395 32),(R (R Z2722 u55 55) u61 61),Z4045,(R u32 Z1395 32)⟩⟩,⟨⟨(R Z509 u66 66),(R u39 Z1854 39),(R Z3123 u128 128),(R Z509 u66 66)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2163 98),Z3683,(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1181 u95 95),(R u112 Z2466 112),Z3943,(R Z1181 u95 95)⟩,⟨Z1478,Z2781,Z4083,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 (R u32 Z1619 32) 64),Z2889,(R Z4123 u62 62)⟩,⟨(R u15 Z621 15),(R u98 Z1948 98),Z3339,(R u15 Z621 15)⟩,⟨(R u82 Z1000 82),Z2257,Z3789,(R u82 Z1000 82)⟩,⟨Z1280,Z2594,Z3998,Z1280⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1737 98),Z2947,(R Z4151 u62 62)⟩,⟨Z707,(R u112 Z2057 112),Z3538,Z707⟩,⟨Z1051,Z2309,Z3861,Z1051⟩,⟨(R (R Z1363 u31 31) u59 59),Z2679,Z4027,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z408 1),Z1799,Z3010,(R (R Z4167 u60 60) u62 62)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2106,Z3595,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1120 82),(R u112 Z2367 112),(R Z3917 u62 62),(R u82 Z1120 82)⟩,⟨Z1424,Z2730,Z4052,Z1424⟩⟩,⟨⟨(R u15 Z519 15),Z1887,Z3223,(R u15 Z519 15)⟩,⟨Z934,(R (R Z2195 u47 47) u59 59),Z3691,Z934⟩,⟨(R u32 Z1190 32),(R u112 (R u80 Z2474 80) 112),Z3950,(R u32 Z1190 32)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2788,Z4092,(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
