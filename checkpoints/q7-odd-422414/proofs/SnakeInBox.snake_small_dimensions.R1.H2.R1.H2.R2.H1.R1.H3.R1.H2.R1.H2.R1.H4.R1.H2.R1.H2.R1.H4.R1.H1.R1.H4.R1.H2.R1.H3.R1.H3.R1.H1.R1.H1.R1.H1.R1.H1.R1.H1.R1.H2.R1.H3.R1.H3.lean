import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1091260 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138553095848026) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 25841409253391) (lf 1540279456911474710) (lf 1958111)) (node (lf 95667109314694) (lf 31339772698647) (lf 123709890977997) (lf 3547567)) (node (lf 50031738724379) (lf 1441187618913452080) (lf 1071984270166999206) (lf 117657408552976)) (node (lf 30239724199943) (lf 14832771277) (lf 132507192074449) (lf 123156980039726))) (node (node (node (lf 11208302727) (lf 16912449637) (lf 11208302727) (lf 11208302727)) (lf 26941189333009) (lf 48934106603545) (lf 3350935)) (node (lf 10403094675) (lf 31339772813337) (lf 9298154428528259072156) (lf 3490135)) (node (lf 1286173) (lf 6912925767) (lf 8855486620552901755048) (lf 119856968712216)) (node (lf 1384489) (lf 6510223377) (lf 1666395090623021106) (lf 136351656640566))) (node (node (node (lf 1812062219) (lf 138555109113976) (lf 1812062219) (lf 1812062219)) (lf 32439284424723) (lf 136903762026649) (lf 3440927)) (node (lf 1237015) (lf 1116994424494424216) (lf 123709890896033) (lf 3506535)) (node (lf 19193348110) (lf 15638012103) (lf 1071986469458493610) (lf 15369207836)) (node (lf 32438747504683) (lf 47834460741651) (lf 139104664576181) (lf 15033172032))) (node (node (lf 918828891648401546) (lf 8929061901273685835922) (lf 121510733439179) (lf 3359031)) (node (lf 10330573011789929414664) (lf 35738222026805) (lf 958565) (lf 3539315)) (node (lf 1400995) (lf 129207314768011) (lf 9298226494919463764140) (lf 15033720928)) (node (lf 8633913990596238000266) (lf 1089988771796639890) (lf 136905574121688) (lf 14362124374)))) (node (node (node (node (lf 1204363) (lf 128657893703776) (lf 1204363) (lf 1204363)) (lf 1360112928808026126) (lf 119311441748167) (lf 1024097)) (node (lf 10035389073414974177288) (lf 1396146124410372118) (lf 139103053766861) (lf 3293509)) (node (lf 50031738707987) (lf 811075) (lf 1071983720075411622) (lf 126453501706256)) (node (lf 100617059377319) (lf 14832738445) (lf 132507057856689) (lf 131953073193006))) (node (node (node (lf 11208417415) (lf 133056342933606) (lf 11208417415) (lf 11208417415)) (lf 62126769446929) (lf 103972048137830297449857048) (lf 3547567)) (node (lf 12013723795) (lf 31339772715033) (lf 123160269373654) (lf 3440987)) (node (lf 121506840682651) (lf 127008023060679) (lf 1630362445917470794) (lf 128653061865496)) (node (lf 7046832169) (lf 123709085556881) (lf 133605898215603) (lf 119859250413626))) (node (node (lf 10403045515) (lf 92487031301390908245950482) (lf 136903761928345) (lf 3178789)) (node (lf 3691175955) (lf 1414163272303001626) (lf 1013431976446263456) (lf 3391851)) (node (lf 123705863938201) (lf 15638143177) (lf 110016824881924623227781164) (lf 133051376877596)) (node (lf 58827831894059) (lf 63227757748243) (lf 139104664330421) (lf 15704342592))) (node (node (lf 3154255887) (lf 12416622771) (lf 120410684874907) (lf 3506487)) (node (lf 119307280507029) (lf 35738221977629) (lf 2007269) (lf 3375481)) (node (lf 1384611) (lf 128657491845258) (lf 16175194287) (lf 16107462768)) (node (lf 11879686315) (lf 14564368595) (lf 1121530463204868280) (lf 131955757547606)))) (node (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 1071953480082866342) (lf 122609976631447) (lf 991297)) (node (lf 7674566190327676371080) (lf 100617327796375) (lf 139103322218701) (lf 3440975)) (node (lf 120407060603019) (lf 1876169) (lf 132506789404873) (lf 136349106503696)) (node (lf 100617059360903) (lf 183623811153990) (lf 1085498367919587504) (lf 12214337590))) (node (node (node (lf 13745036271623) (lf 133056611369066) (lf 13745036271623) (lf 13745036271623)) (lf 132503030849681) (lf 123709622509769) (lf 3457297)) (node (lf 14161436819) (lf 101717107974297) (lf 123710025212121) (lf 3244381)) (node (lf 8117288054694580748428) (lf 117661167575174) (lf 131407546245323) (lf 138548666662936)) (node (lf 15637749927) (lf 132505178546321) (lf 133605831098546) (lf 128655343566906))) (node (node (lf 13624369291) (lf 102816619585683) (lf 1794139) (lf 3309863)) (node (lf 118207768879239) (lf 103916399648923) (lf 106993846205060452603936802) (lf 3539307)) (node (lf 123156108116120) (lf 1663051) (lf 139104127639757) (lf 12215148598)) (node (lf 102816082665643) (lf 118211795902611) (lf 9298276040562678857908) (lf 16912449600))) (node (node (lf 3154239499) (lf 12685090997) (lf 990912328639266970) (lf 3440955)) (node (lf 6789122479188201341064) (lf 139100906021037) (lf 1612345848116297766) (lf 3219847)) (node (lf 1876137) (lf 7315497035) (lf 1080995317913796782) (lf 16644333688)) (node (lf 12685025453) (lf 16443449557) (lf 139104664527037) (lf 123159932829786)))) (node (node (node (node (lf 4764852231) (lf 16108003440) (lf 4764852231) (lf 4764852231)) (lf 1450033) (lf 972895731106496662) (lf 3162371)) (node (lf 1543675923) (lf 101167352037526) (lf 139103053652125) (lf 3244369)) (node (lf 837755303000948874) (lf 125358554317000) (lf 136905372803273) (lf 95667712540696)) (node (lf 6715398561535624495238) (lf 1712209) (lf 1990771) (lf 15369420854))) (node (node (node (lf 110512261243017) (lf 136355548954736) (lf 110512261243017) (lf 110512261243017)) (lf 1080961229026328744) (lf 119311441666201) (lf 3391773)) (node (lf 99516339658901) (lf 136901614297241) (lf 123710025179297) (lf 3162467)) (node (lf 8117414157133615890572) (lf 7047028807) (lf 130307900137643) (lf 10469507100)) (node (lf 12416524425) (lf 1080978823225868432) (lf 139104933028083) (lf 138550948364346))) (node (node (lf 9887797121271134789642) (lf 6863008549520194945170) (lf 1558295504352788506) (lf 3457327)) (node (lf 819738705199775878) (lf 103366643761306) (lf 1089999767986790562) (lf 3391859)) (node (lf 352291) (lf 6107521035) (lf 139104396091565) (lf 14362001443)) (node (lf 129205167055019) (lf 120410953375891) (lf 136905641238745) (lf 16107044931))) (node (node (lf 385039) (lf 16443154581) (lf 51133398229021) (lf 3350935)) (node (lf 7969822190145161560200) (lf 851282596235411612) (lf 128108608643239) (lf 95667175669776)) (node (lf 1026919682631073954) (lf 7315496973) (lf 7583965233) (lf 102266258800686)) (node (lf 15906349229) (lf 9003002018649834406036) (lf 139104597409980) (lf 128657491050586))))) (node (node (node (node (node (lf 1138823) (lf 15033213024) (lf 1138823) (lf 1138823)) (lf 1360113478899417126) (lf 1540279456911376406) (lf 1949918)) (node (lf 1187857) (lf 1396146674501828646) (lf 139103322218715) (lf 3178821)) (node (lf 6107127827) (lf 581699) (lf 8781695141208057757862) (lf 119856431841296)) (node (lf 56628540203047) (lf 15906513101) (lf 132507192074417) (lf 15369355310))) (node (node (node (lf 10134610055) (lf 16913309820) (lf 10134610055) (lf 10134610055)) (lf 35737416622097) (lf 53332287348761) (lf 3449251)) (node (lf 12013707411) (lf 35737953558569) (lf 15101321435) (lf 3539287)) (node (lf 10478164998020038606868) (lf 5839052807) (lf 9150634525732254580904) (lf 123155503644696)) (node (lf 3288670247) (lf 7583965201) (lf 134706483716307) (lf 138550679928886))) (node (node (lf 2885804043) (lf 63225878470707) (lf 136904298930377) (lf 3473695)) (node (lf 3691192343) (lf 1531963) (lf 1013431976714764496) (lf 3539303)) (node (lf 19193315342) (lf 13490512009) (lf 1062978719843958954) (lf 126454307012636)) (node (lf 58827026571307) (lf 63228026200147) (lf 139104933028053) (lf 827456))) (node (node (lf 918828892453707914) (lf 1482805) (lf 121510733439131) (lf 3408183)) (node (lf 10330573028832560988180) (lf 35738222026781) (lf 1876195) (lf 3309941)) (node (lf 1466531) (lf 128657491853515) (lf 9298240007367613317292) (lf 15436374118)) (node (lf 1417261) (lf 1089990970819895442) (lf 136905574121656) (lf 15369683030)))) (node (node (node (node (lf 1335435) (lf 131956428636256) (lf 1335435) (lf 1335435)) (lf 97318524510375) (lf 119311441748119) (lf 1024065)) (node (lf 10035389090457605750792) (lf 101717107957927) (lf 139103053766813) (lf 3342661)) (node (lf 102814874558611) (lf 11953940565911115726914) (lf 1908841) (lf 128652524994576)) (node (lf 127005338443943) (lf 15906480269) (lf 132507057660081) (lf 133052584837166))) (node (node (node (lf 13355901063) (lf 136354877866086) (lf 13355901063) (lf 13355901063)) (lf 132503030849709) (lf 123709622509781) (lf 3522823)) (node (lf 14161207443) (lf 66524279136281) (lf 1843297) (lf 3473755)) (node (lf 121506840682645) (lf 118210990497927) (lf 1630362445917470762) (lf 131951596797976)) (node (lf 11879653543) (lf 132505178579089) (lf 134156727894226) (lf 123157785346106))) (node (node (lf 11476787339) (lf 102816619602099) (lf 9150593986187843240136) (lf 3227941)) (node (lf 5838921751) (lf 1414163272302936090) (lf 1013430876934635680) (lf 3441003)) (node (lf 123705863938193) (lf 14564270217) (lf 139104396091627) (lf 136349911810076)) (node (lf 58827026554891) (lf 63228026183699) (lf 9298276040563618513076) (lf 16107044928))) (node (node (lf 139279) (lf 12685058227) (lf 999920078253867210) (lf 3522871)) (node (lf 101715631349911) (lf 103916399665309) (lf 1892455) (lf 3449251)) (node (lf 1417379) (lf 1679437) (lf 16040943847) (lf 16241279011)) (node (lf 12684992683) (lf 14832804051) (lf 2072701) (lf 133055269191766)))) (node (node (node (node (lf 2617319431) (lf 15436914790) (lf 2617319431) (lf 2617319431)) (lf 1071953480082866318) (lf 122609976533143) (lf 925793)) (node (lf 7674638247921714299016) (lf 101167352135846) (lf 123709890863261) (lf 3457359)) (node (lf 120409073885339) (lf 1745101) (lf 132506789404841) (lf 138548129792016)) (node (lf 127005875364007) (lf 183623811153934) (lf 1085498367919390896) (lf 117659958689846))) (node (node (node (lf 40133852274697) (lf 136355146301546) (lf 40133852274697) (lf 40133852274697)) (lf 132503030833297) (lf 136904298930391) (lf 3522833)) (node (lf 15944596496403) (lf 136901614297269) (lf 123710025212113) (lf 3318163)) (node (lf 8117414157133615939732) (lf 126457260597382) (lf 131407546245291) (lf 10940022812)) (node (lf 12416589993) (lf 132506252353681) (lf 2007157) (lf 131953878499386))) (node (node (lf 13624500363) (lf 133603213631667) (lf 1558296054712647754) (lf 3309867)) (node (lf 118209782161559) (lf 102816351084699) (lf 133606435250403) (lf 3178861)) (node (lf 123156108116112) (lf 6107537483) (lf 139104127639725) (lf 12483584058)) (node (lf 129204361732267) (lf 133605361361107) (lf 2039929) (lf 14362001475))) (node (node (lf 3154239495) (lf 16443187381) (lf 999919527894007962) (lf 3473723)) (node (lf 7969822190145161576596) (lf 139100906021021) (lf 1612345848116068390) (lf 3416479)) (node (lf 1482925) (lf 7315529805) (lf 1974385) (lf 16912449571)) (node (lf 11879686285) (lf 14564368533) (lf 139104664395965) (lf 14630559834)))) (node (node (node (node (lf 4765048839) (lf 16242221170) (lf 4765048839) (lf 4765048839)) (lf 35737416622125) (lf 999917878962077846) (lf 3187075)) (node (lf 3422724115) (lf 100617260679318) (lf 8265136760400524181660) (lf 3408215)) (node (lf 981870491076804746) (lf 1630279) (lf 136905372803241) (lf 100065759117336)) (node (lf 8486322024707362447522) (lf 5436448785) (lf 1666395641519816786) (lf 126456051843126))) (node (node (node (lf 756688309946753158) (lf 138554572243056) (lf 756688309946753158) (lf 756688309946753158)) (lf 1466419) (lf 136903762043033) (lf 3522845)) (node (lf 117108525703317) (lf 136901614280857) (lf 123710025113761) (lf 3408231)) (node (lf 1812127759) (lf 5436416009) (lf 131407411765419) (lf 117658213859356)) (node (lf 15637881001) (lf 1728595) (lf 136905641320661) (lf 548928))) (node (node (lf 95118293049483) (lf 8929061901273753084066) (lf 122610379350227) (lf 3506479)) (node (lf 963870386017198226) (lf 846779546229620890) (lf 827491) (lf 3424627)) (node (lf 417827) (lf 58829979607051) (lf 132507057627309) (lf 14362632278)) (node (lf 129205167022219) (lf 133605092909203) (lf 136905641238713) (lf 16912449603))) (node (node (lf 79174434898054) (lf 9002857885867424759956) (lf 68725718605853) (lf 3375425)) (node (lf 1269787) (lf 1135011022027194524) (lf 131407277777095) (lf 100065222246416)) (node (lf 1368103) (lf 14027432139) (lf 132507192107241) (lf 11677466670)) (node (lf 15906218125) (lf 1761367) (lf 139104597278908) (lf 131956025983066))))) (node (node (node (node (node (lf 1204359) (lf 15369764960) (lf 1204359) (lf 1204359)) (lf 1360113478899417102) (lf 1540278906820018198) (lf 1024121)) (node (lf 44533509398541) (lf 1396146674501828630) (lf 123709890977949) (lf 3195205)) (node (lf 6107127819) (lf 614467) (lf 1044962122311188646) (lf 123154966773776)) (node (lf 56628540137479) (lf 14027432077) (lf 132507191877809) (lf 126455514972206))) (node (node (node (lf 11208351879) (lf 128658296356966) (lf 11208351879) (lf 11208351879)) (lf 62126769446959) (lf 48934106505241) (lf 3482023)) (node (lf 14161191059) (lf 35737953558553) (lf 15101321431) (lf 3211609)) (node (lf 10478164998020038606860) (lf 6912794631) (lf 9150666052578913616040) (lf 15369175064)) (node (lf 7046766631) (lf 101553901350691461164236816) (lf 134706483716275) (lf 12482773050))) (node (node (lf 10403029131) (lf 63225610002451) (lf 123709622395033) (lf 3490079)) (node (lf 5838675991) (lf 32439015923739) (lf 1013431976714764448) (lf 3309929)) (node (lf 157231907782670) (lf 14564335817) (lf 1071985919098699946) (lf 128653330300956)) (node (lf 58827831877675) (lf 63228026216531) (lf 139104933028021) (lf 1876032))) (node (node (lf 1171471) (lf 4094074931) (lf 122610245066955) (lf 3424567)) (node (lf 10330573028832560988168) (lf 68723839311931) (lf 1908965) (lf 3342709)) (node (lf 1859747) (lf 119860459298954) (lf 16175194347) (lf 15704809578)) (node (lf 3288703019) (lf 5973385299) (lf 136905573990584) (lf 126458199326806)))) (node (node (node (node (lf 1335443) (lf 133055940280416) (lf 1335443) (lf 1335443)) (lf 97318524477583) (lf 122610110881991) (lf 991345)) (node (lf 97317584773261) (lf 101717107957911) (lf 139103322218709) (lf 3342663)) (node (lf 120407060603027) (lf 1679561) (lf 108807751488355205353373736) (lf 131951059927056)) (node (lf 100616656707719) (lf 8707854109071898132620) (lf 132506789224625) (lf 136351119769646))) (node (node (node (lf 13356032135) (lf 138553901154406) (lf 13356032135) (lf 13356032135)) (lf 97318524493969) (lf 136903762043093) (lf 3178765)) (node (lf 12013756563) (lf 35737953542169) (lf 6510288977) (lf 3490139)) (node (lf 121508719763613) (lf 127008023044231) (lf 1630362445917274154) (lf 133051108442136)) (node (lf 12416524455) (lf 132506252353737) (lf 134156727894194) (lf 15369453626))) (node (node (lf 13624270987) (lf 133602945179827) (lf 8265118743802991411352) (lf 3309861)) (node (lf 100615582834835) (lf 1414162721943142426) (lf 1859683) (lf 3457387)) (node (lf 123705863905425) (lf 15638012041) (lf 132507057873101) (lf 138548935098396)) (node (lf 58827831861259) (lf 120410953392339) (lf 9150688575524852891828) (lf 16241279040))) (node (node (lf 3154255887) (lf 12148170901) (lf 999920078253867162) (lf 3359035)) (node (lf 119307817394327) (lf 139100906021045) (lf 56631493189671) (lf 3506553)) (node (lf 1417385) (lf 5436448843) (lf 16040943791) (lf 16241680498)) (node (lf 11611234445) (lf 16443416787) (lf 8389501021) (lf 136353804124246)))) (node (node (node (node (lf 1543626759) (lf 15705350250) (lf 1543626759) (lf 1543626759)) (lf 1071953480082833550) (lf 999917878962176198) (lf 925761)) (node (lf 7674638256168252850316) (lf 101167352135830) (lf 139103322218653) (lf 3490127)) (node (lf 120409073868947) (lf 1876173) (lf 136904835915977) (lf 85772107743256)) (node (lf 127005338427527) (lf 183623811121166) (lf 1085498367650955440) (lf 119858981978166))) (node (node (node (lf 84122371432583) (lf 138554169589866) (lf 84122371432583) (lf 84122371432583)) (lf 132503030800529) (lf 123709622509721) (lf 3424537)) (node (lf 29139004497941) (lf 101717107875993) (lf 123710025212065) (lf 3375457)) (node (lf 8117414157133615939724) (lf 126458200121478) (lf 130307900334283) (lf 100066027552796)) (node (lf 11879653513) (lf 1080987069898653896) (lf 68727597867123) (lf 133053390143546))) (node (node (lf 7453250302387237781643) (lf 133602945163411) (lf 1558296054712647706) (lf 3408175)) (node (lf 118209782145171) (lf 103366643826858) (lf 1053968771944571042) (lf 3342701)) (node (lf 123156108083344) (lf 58829979623499) (lf 130307900154029) (lf 524323)) (node (lf 129205167038635) (lf 133604958691475) (lf 8121032793) (lf 14630469699))) (node (node (lf 122887) (lf 12685058197) (lf 1810525) (lf 3506491)) (node (lf 7969822186296669536392) (lf 139100905971869) (lf 1612345298024710182) (lf 3383707)) (node (lf 1876141) (lf 5436448781) (lf 7584194641) (lf 16912769148)) (node (lf 15906250925) (lf 16443482325) (lf 139104127525053) (lf 15369715802)))) (node (node (node (node (lf 79187223900077411688054791) (lf 16643981413) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 26941189365777) (lf 999917328870719638) (lf 3293443)) (node (lf 3422773267) (lf 1515577) (lf 9298167940976811344028) (lf 3424599)) (node (lf 981886983818403986) (lf 5839069255) (lf 132506789159081) (lf 10201071640)) (node (lf 8486285992611741450374) (lf 5436416017) (lf 1666395641519816754) (lf 128655075131446))) (node (node (node (lf 900812294115631238) (lf 136355683172466) (lf 900812294115631238) (lf 900812294115631238)) (lf 32439284441139) (lf 136904298930389) (lf 3359007)) (node (lf 954862087250813074) (lf 136901614182553) (lf 123709890961617) (lf 3424615)) (node (lf 157231907782670) (lf 14027399367) (lf 1071986469458690250) (lf 119857237147676)) (node (lf 15637749897) (lf 50033618231379) (lf 136905641320629) (lf 14362001472))) (node (node (lf 112710479093899) (lf 8929043885775664726162) (lf 122610379350219) (lf 3522863)) (node (lf 963870385950048390) (lf 102816283967642) (lf 860261) (lf 3473779)) (node (lf 811043) (lf 129207314784459) (lf 139104127393965) (lf 14631067738)) (node (lf 6862972516324592599178) (lf 1089990970954121427) (lf 136905641107641) (lf 119861129461846))) (node (node (lf 95667176464522) (lf 1499191) (lf 105181121531399715324264476) (lf 3473729)) (node (lf 3959660571) (lf 4362575929) (lf 128108608413863) (lf 102264245534736)) (node (lf 30239724216359) (lf 14832738507) (lf 132507192107217) (lf 117659421818926)) (node (lf 1433647) (lf 48934106587207) (lf 139104060407996) (lf 133055537627226))))) (node (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 1360113478899384334) (lf 122610110882003) (lf 1024113)) (node (lf 10035244958226898321416) (lf 1396146674501730326) (lf 139103053766869) (lf 3227973)) (node (lf 6107389979) (lf 680003) (lf 1071984270166769830) (lf 15369109520)) (node (lf 88859811120682653817520134) (lf 15906611405) (lf 132507057856721) (lf 128654538260526))) (node (node (node (lf 13355835527) (lf 131956831289446) (lf 13355835527) (lf 13355835527)) (lf 62125695688721) (lf 66526426882073) (lf 3514795)) (node (lf 10403111059) (lf 66524816023607) (lf 14967070935) (lf 3391835)) (node (lf 103914654638235) (lf 98531217821732469624815622) (lf 1925227) (lf 126454038577176)) (node (lf 3825606697) (lf 132506252353741) (lf 134706483585203) (lf 117660227125306))) (node (node (lf 11476770955) (lf 63225878437907) (lf 136904298930329) (lf 3522847)) (node (lf 47832447000599) (lf 1414163272303001642) (lf 1013431976714698912) (lf 3342697)) (node (lf 88521223381137) (lf 15638077641) (lf 1941613) (lf 131951865233436)) (node (lf 32438747488267) (lf 50033618214931) (lf 136905641074869) (lf 15435874368))) (node (node (lf 25839664226311) (lf 3557187605) (lf 122610245066907) (lf 3473719)) (node (lf 101715094462613) (lf 68723570860061) (lf 1941733) (lf 3252619)) (node (lf 10773348927599370633250) (lf 128656552321162) (lf 16175194343) (lf 16107044899)) (node (lf 7315234859) (lf 7852433491) (lf 136904768684216) (lf 128657222615126)))) (node (node (node (node (lf 89070240874630) (lf 136354475212896) (lf 89070240874630) (lf 89070240874630)) (lf 792729753094504590) (lf 122610110881943) (lf 991329)) (node (lf 114910844690577) (lf 101717107859607) (lf 123709890928797) (lf 3408207)) (node (lf 102814874558603) (lf 1745097) (lf 136905372803303) (lf 133050571571216)) (node (lf 127005875314855) (lf 5033746447) (lf 1085498367919587536) (lf 138550143057966))) (node (node (node (lf 7305658333200028598407) (lf 131957099724906) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849705) (lf 119311441764505) (lf 3244301)) (node (lf 14161240211) (lf 66524816023577) (lf 1585320401323098192) (lf 3539291)) (node (lf 6936696433977169445004) (lf 126458200129735) (lf 1630361895557480490) (lf 136349643374616)) (node (lf 11342766217) (lf 123709085524113) (lf 134156727763122) (lf 126456320278586))) (node (node (lf 11476885643) (lf 133603213615283) (lf 9150562459341049888920) (lf 3326245)) (node (lf 100615582834823) (lf 103916399648939) (lf 63229100089443) (lf 3506539)) (node (lf 88521156264080) (lf 8560262142083443769480) (lf 132507057873069) (lf 11678277678)) (node (lf 90067113590792198824411146) (lf 133605092925651) (lf 9298262528114529304756) (lf 16643981376))) (node (node (lf 3154239499) (lf 16443154611) (lf 999920078253801626) (lf 3391803)) (node (lf 119307817394325) (lf 103916399599773) (lf 1612345848116297798) (lf 3187075)) (node (lf 1482921) (lf 6241755211) (lf 16040911023) (lf 16643981347)) (node (lf 15906218155) (lf 14832836821) (lf 139104664527069) (lf 138552827412566)))) (node (node (node (node (lf 2617368583) (lf 16107044965) (lf 2617368583) (lf 2617368583)) (lf 1071952929991475342) (lf 999917878962176150) (lf 794689)) (node (lf 7674638256168252833928) (lf 828762948696850582) (lf 139103053717661) (lf 3539279)) (node (lf 120409073868939) (lf 1876181) (lf 136904835915945) (lf 10939990040)) (node (lf 127005875298439) (lf 183623408467982) (lf 1085497268139327664) (lf 123157516910646))) (node (node (node (lf 110511187435657) (lf 133057014022256) (lf 110511187435657) (lf 110511187435657)) (lf 797232803100295312) (lf 136903762043081) (lf 3522841)) (node (lf 86321931657363) (lf 136901614297257) (lf 123710025179345) (lf 3514795)) (node (lf 8117414155484147122316) (lf 1646665) (lf 130307900334251) (lf 102265050841116)) (node (lf 15637815465) (lf 1008921229187940496) (lf 112434676557187076642734132) (lf 136351925076026))) (node (node (lf 9887797121270329483274) (lf 133603213598867) (lf 1558296054712582170) (lf 3440943)) (node (lf 118209782145159) (lf 103366643826842) (lf 1089997568963535010) (lf 3482023)) (node (lf 319523) (lf 7181393995) (lf 139104396091597) (lf 1335360)) (node (lf 102816082649227) (lf 133605361377491) (lf 13872496542763149099064) (lf 15033172035))) (node (node (lf 3154239495) (lf 16443220149) (lf 53332555816989) (lf 3522875)) (node (lf 7969822190145161576584) (lf 139100905906333) (lf 128108608643271) (lf 85771570872336)) (node (lf 1876149) (lf 7315628109) (lf 7584161873) (lf 100067235512366)) (node (lf 12684992653) (lf 16443416725) (lf 139104597410012) (lf 126458467762266)))) (node (node (node (node (lf 9597689991) (lf 16644874360) (lf 9597689991) (lf 9597689991)) (lf 35737416622121) (lf 1777753) (lf 3326211)) (node (lf 5570453523) (lf 35737953558581) (lf 9298167940976811278492) (lf 3473751)) (node (lf 981886983818403978) (lf 6912811079) (lf 136904835670185) (lf 117657945423896)) (node (lf 8486322021408760414342) (lf 7584096337) (lf 1666395641519685682) (lf 131953610063926))) (node (node (node (lf 900812294652502150) (lf 138554706460786) (lf 900812294652502150) (lf 900812294652502150)) (lf 63225610018867) (lf 123709622493337) (lf 3408159)) (node (lf 954862087519248530) (lf 833265998702641304) (lf 123709890961569) (lf 3457383)) (node (lf 19193348118) (lf 14564270279) (lf 1071986469458690218) (lf 123155772080156)) (node (lf 1400875) (lf 63227757764691) (lf 139104664576213) (lf 14630469696))) (node (node (lf 112710479126669) (lf 8929061900174174208146) (lf 122610379350171) (lf 3309875)) (node (lf 1253401) (lf 1548349) (lf 893029) (lf 3506547)) (node (lf 1368227) (lf 120410282221707) (lf 8855504637150434525356) (lf 15033172003)) (node (lf 8633859947400709554314) (lf 981902380739747986) (lf 136904835801273) (lf 123159664394326))) (node (node (lf 95667176464518) (lf 31339772796951) (lf 123709890978005) (lf 3522881)) (node (lf 6107144219) (lf 4362543153) (lf 1071984270166999238) (lf 9664200720)) (node (lf 56628003282983) (lf 15906480331) (lf 132507192107185) (lf 119858445107246)) (node (lf 26941189316623) (lf 1540279456911474758) (lf 1139544861982818492) (lf 136354072559706))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dea421c3d70829 0x1bfa113c2270452 0x89e11386f9044a 0x8a60ab815d09e1) (w 0x18f2422c3450631 0x1bac32b463d8dea 0x2126083813e908f 0x19fa425c0a705ad)) (q (w 0x134c27f467f8c52 0x10e621c8318909b 0x19b2427c63d0d69 0x189435f466d8dea) (w 0x214e0d6829490a3 0x11aa42ac1b10a49 0xdec422485787ae 0x191e314864690b3))) (q (q (w 0x94c16a485b8282 0x196436b864290bb 0x2186068841a90bf 0x812431c1070281) (w 0x95c00748658392 0x9cc2e8486782c6 0x21ae010803e90d3 0x21b619e83450835)) (q (w 0x21be01683290339 0x153c109804d0a81 0x502026c1d30456 0x9a412c487190be) (w 0x7ac0f785f890e7 0x19b6336867a90eb 0x1f0243bc657040d 0x120c3e848798292)))) (q (q (q (w 0x163a43dc7bf0f82 0xfa442c487d8a96 0x11bc23684c5098e 0x1b9c343487f8946) (w 0x220e21d85e69103 0x14f2442c5b90b5d 0xbcc3d248878a96 0x14642f048898fa2)) (q (w 0x1a4a446c3191117 0xeb4264488f8dae 0x1c8c30b871c9123 0x1a5635b86949127) (w 0x185c39c48958cb6 0x188e3118664912f 0x19ba44cc6270ce9 0x227631f889b8de6))) (q (q (w 0x204244cc8990d59 0x1eaa44fc7ab05e6 0x2042450c7a50c2e 0x185c3df48a38c16) (w 0x1d7400748a58fe2 0x1d5e3ab800e8ebb 0x3a3b0c761001d 0x123418c47538ea6)) (q (w 0x10bc21c48a78922 0x10e63128658885f 0x17e233ec67d040e 0x5dc27384e905f2) (w 0x2408e48a982ea 0x1bd4330411d823e 0x1a12330c67b023f 0x1a1618586a50de2))))) (q (q (q (q (w 0xa1c352c6270cd1 0x13a42fb46f18c8a 0x1bac34e46f589ce 0x100c456c6411157) (w 0x22c63118640915f 0x3a459c6290d45 0x18a432e47518ea2 0x22d635182070cbb)) (q (w 0x1fb245bc8ab0d21 0x22e63de8793054e 0x191245dc4890631 0x10ec2f246278c4e) (w 0x22f60d881788c8b 0x1e5c3e082a7101d 0x1f8c3ad8178917f 0x139c27485f88eb7))) (q (q (w 0x208c3ba81789183 0x59c310864e8eeb 0x193e2dc85e48c43 0x16f445e48c3888e) (w 0x57c2f285e709d2 0xb5c02782d4917b 0xf661ec8416918b 0x198a463c1d90a81)) (q (w 0xa2416488c99136 0x23362dc85ac9197 0x1a9a467c4d30a7d 0x234e34d88d18de6) (w 0x235630586050f9d 0x229c18c83a70985 0x17942f385c30a32 0x20b4287883a91af)))) (q (q (q (w 0x236e30887ec91b3 0x1f3a46ec5b90bc1 0x190a46fc60d0c2a 0x238e1ca88e1911e) (w 0x23963f4850f0fc9 0x239e3048605101d 0x1f3a474c5570b25 0x203a475c7c10c1e)) (q (w 0x23ae47586170c22 0x22ce33588b30805 0x1dea476c8510d3d 0x211c33248ef8c22) (w 0x211e47181428ccb 0x196431286430285 0x23c645781428cb3 0x47402a48f38efa))) (q (q (w 0x23de375869091eb 0x23e60c9856f0a0d 0xb9617282e30e99 0x23ee3a482e30f69) (w 0x2fa47ec74f001d 0x3fc3f848ff84da 0x13a42d549018e7e 0x1964103490389c6)) (q (w 0x241e2ad858e920b 0x16520cec15f0339 0xd1c29149098362 0x178a485c5930b22) (w 0xa52486c4e509d2 0x1652487c0cd04a2 0x1362488c3450692 0x1502489c0510a82)))))) (q (q (q (q (q (w 0xb2a48ac1eb03f2 0x1b6a48bc2e70392 0x246e33889198dd6 0x66a11bc1b3046d) (w 0x1bcc331419b835a 0x158248fc6d9123b 0x9c416b492189ce 0x19b4164492384d2)) (q (w 0x199633282088cdb 0x1924492c6ef0c31 0x72c493c1670002 0x1bcc36c49298386) (w 0x1b6437986ba9257 0x186c30c8000925b 0xb1c46482888c33 0x24be37986548c37))) (q (q (w 0xa9c397466f8cde 0x7243c642a7854a 0x18a433b49318f6e 0x19de0c184f48c53) (w 0x135e0b284e309ad 0x14fa312c6250ccd 0x16cc2ce49338a96 0x24de2d985f6926b)) (q (w 0x17da464c8c90505 0x121c45d49398a96 0xa1249dc46b1177 0x24bc36c46618cc2) (w 0x166c2a389368db3 0x24f623182d8926f 0x1b3249fc11508d9 0x250e33989418dae)))) (q (q (q (w 0x25162fe82770bed 0x251e0f581f10425 0xb22312c6250d7d 0x72429649498486) (w 0x14b44a182ca9297 0x1bcc36449438392 0xf824a7c663129b 0x162c2af495187da)) (q (w 0x1b6c37586ca92a7 0x25562cd85290db7 0x1b224abc5110b1d 0x60c14146c9925e) (w 0x25661fa85fc925f 0x256e3c482230e19 0x256a4aec1fd044a 0xaac3e7495b844e))) (q (q (w 0x257e2fe87d08557 0x1af24b0c3d708e5 0x214c0ce49638dd6 0x2596240846e90a7) (w 0x11aa4b3c4810631 0xfbc18c49698902 0x1f1c26784f492d7 0x16d42f087ce92db)) (q (w 0xdf423645b58b66 0x164c0db852292df 0x10c418c49718b1e 0x7c417c49738856) (w 0xdec19e831892eb 0xc624bbc4c30836 0x247435349798886 0x25ee11d829a923b))))) (q (q (q (q (w 0x135a4bec16d0581 0xc624bfc5430ad6 0x9cc2e7498187d6 0x259a4c1c5e10bce) (w 0xb5c3d2447f88fe 0x13c44b18876930b 0x133c3e448778306 0x26260d982be930f)) (q (w 0xa1a49bc9370a51 0xafa312c4f30c4a 0x6ec290498b84d2 0xa6a4c6c5e10bca) (w 0x1c5c007498f90a6 0x449286828e2f 0x15b426a46838616 0x90449349258ade))) (q (q (w 0x9dc2e8423d847a 0x5a400742418be6 0x249e1d6831882d3 0x17da4c8c2530535) (w 0x15f418c899387e2 0x138c26a4995874e 0x182430b87d089ab 0x266619f8330932f)) (q (w 0x127624e8313093d 0x16aa24fc42f10c1 0x120c2fd486187ea 0x147c21b85e09337) (w 0x17840dd85e4933b 0x233e2b588ce933f 0x4fa4b7c96f08e5 0x94c2d849a1818a)))) (q (q (q (w 0x2696379863e9347 0x269e164889d0281 0x184440584331071 0x247414249a98c2e) (w 0x24761e2824308aa 0x26ae1a983590d05 0x26b61a3833d0a0d 0xb2a4d7c4d30b55)) (q (w 0x26c607e89a1113a 0x11b4235805106cd 0xa1445881429367 0x9c40fc8178936b) (w 0x26de2f2899f0bee 0x130c262814b0771 0x15824dcc313061e 0xb142d04561870e))) (q (q (w 0x143c2ca42c58a5e 0x1a9e4d286a69377 0x269608384571092 0x220618588810d31) (w 0xf1e1e383bd0d05 0x26f6222843f0631 0x249a4bcc43d12f1 0x3fc22b4927874e)) (q (w 0x7d42b049bf86ae 0x1aaa4e0c5950b1e 0x114c366c6cd0dae 0xb524e1c3570a5e) (w 0x4fa4e2c26f04ee 0x108c45749c781fa 0xfa4e4c9a1018a 0x7e04b8095003e))))))) (q (q (q (q (q (q (w 0x1ab42cd86b70dbd 0x272e2a8853c807f 0x1a824e6c2530b59 0x50a352c2850d4a) (w 0xa124e7c39311c2 0x274609f88b19162 0x5e24e9c54b0f1d 0x267c4c682690a9e)) (q (w 0x274c3c449d58bca 0x50a4e9c60d0c0a 0x4fa4ebc401115a 0x276606588af915e) (w 0x276e0c785130a01 0x10624eec1ab0339 0xad414c49df8666 0x1a2c18549e1831a))) (q (q (w 0x278e26685448d17 0x27524f2c5870bc1 0x1a824eac781087a 0x76c43346a18d6e) (w 0x27a61cc839093cf 0x19aa4f5c3330829 0xac20b466b8d02 0x32c14249ed882a)) (q (w 0x100c36b869e93df 0x1bac320813e93e3 0x19ac144469d8d3a 0x184c4bc878093e7) (w 0x27d63c18789131a 0x152c3c7860913a9 0x16ac2d784d313ea 0xc4c4e9878d0b76)))) (q (q (q (w 0x27aa4eac7830e9e 0x10cc26149eb93da 0xa54014819c93ef 0x27c435f49f98526) (w 0x1e3c30387888d7f 0x275418c854d0aa2 0xfb44c649d58f06 0x27ee2b2860293e3)) (q (w 0x130a4fec0cb027d 0x27c24ffc3870706 0x130a4f8c31912f2 0x184c3c44a0193ca) (w 0x1e3c2a889f09407 0x1e044e986070f1a 0x27543c187891406 0x2816305877a9407))) (q (q (w 0x280c2a58a078f1e 0x1424015829a9407 0x14040d685e69413 0x63c2804a0b8a2e) (w 0x26dc2fd4a0d8a2e 0x16e418c83e907d6 0x15ac30149b78aa2 0x1a1e343830a941f)) (q (w 0x13fc280802d0661 0x13fc42a85089423 0x284e08382ca90ab 0x178250ac50f0bc1) (w 0x25e418c8a1787da 0x1e243c0854d0a1e 0x26dc3c786070c12 0x1d3c50189d30f1a))))) (q (q (q (q (w 0x17da4dbc9d50f06 0xd442a049d38b72 0xbe2501c1bf13ab 0x10cc4f54a19922a) (w 0x287608382cc9437 0x274a50fc2b90531 0x184c3c78781114e 0x25a2510c7830c0e)) (q (w 0x6c4290496986ba 0x289626684ee9447 0x2882513c10708ad 0xc2a514c789136e) (w 0x18343c4430b8d12 0x28a6514878d0d13 0x16ac2d8826f0ba1 0x28ae306878c8ba3))) (q (q (w 0x13bc27a81a50a19 0x28b64fd8a28834b 0x24542c7851b02f1 0x17e41be838104d6) (w 0x15942dc89d30b5e 0xc644db874f140e 0x1e32517ca290f06 0x25c449387810c1e)) (q (w 0x15943c189b7145e 0x190c0a04a299452 0xe54349c6930dae 0x28c607d8a2f80d6) (w 0x11ca356c6b70d59 0x185c3bd46b7822e 0x123451ac7811467 0x26dc502878f13a6)))) (q (q (q (w 0x15944b84a379452 0x28ee21589ea9473 0x14fc29e805306c9 0x1af647b86bc947b) (w 0x16fc47bc48d0bed 0x183c3c78781147f 0x28dc3c68a418c0a 0x17da514c9b71452)) (q (w 0xc841c84a37914e 0xb3c0f581dc9487 0x291e2518602948b 0x2926189805306ca) (w 0x1e24525c50f0b1d 0x17f43c785d10c0e 0x292418c837d06f6 0x16c40298a450f06))) (q (q (w 0x16e43c7474f8e9e 0x1e0430786090f1a 0x233c2d5853d0e9e 0x26dc51484d30ad6) (w 0x28a603581408e9f 0x291614a80290525 0x1e24510ca211455 0x29264db85651457)) (q (w 0x21aa526c05106c9 0x28c47f486b835e 0x13560b284d491ff 0x66212fc16304bd) (w 0x13a42e6419982be 0x173e27485ce8b9b 0x97226cc16509b1 0x5840ee425d82c6)))))) (q (q (q (q (q (w 0x7860b081e083bb 0x67a0efc16103bd 0x58c130419f82be 0x172e27485ca84c3) (w 0x96212dc16304b5 0x13a4434425982c6 0x157e273855e90d3 0x1492290c4e50a41)) (q (w 0x139c2b1452589ca 0x148e27285228ac7 0x2582439c16310e5 0x57c0cd4961894e) (w 0x24960b289248337 0x26a2120c3f50481 0x12944fb49a98c2a 0x21be0af886e93ef))) (q (q (w 0x1432193c303064d 0x13842db44dd89ba 0x9260ad824889c3 0x73a286c4df0a91) (w 0x55c0c341cf82b2 0x5760ae84d0830f 0x2782268c4e712a5 0x15a40264549819e)) (q (w 0x16de24789b8809b 0x24a2489c1651225 0xc144d5492982b2 0x265625e899492a7) (w 0x235a1e3c307078d 0x187400048d7921a 0x630f80008c3b 0x59a00ec62b0039)))) (q (q (q (w 0x192c0b3461f8c92 0x59e32681668c57 0x18d231cc6f30c71 0x1b5c31846358dd6) (w 0x18ce34086328c63 0x18ea31bc6810c6d 0x1a0400e463b8d02 0x192637786b8803b)) (q (w 0x1a1a315c6e70c55 0x1acc30e464b8dce 0xc2e359830a8c3b 0x3a000c6790001) (w 0x594007415f82be 0x5860b0800e82cb 0x3a0b1c163001d 0x1d8c007416b82d6))) (q (q (w 0x19e63b6800e8c9b 0x3a340c769001d 0x1dc400746878e66 0x3e3b2800e8d67) (w 0x5e2003c00702f1 0x340bc400b8016 0x136c184815c801b 0x5e627184d882bb)) (q (w 0x902184c4e31249 0xe0c268424189d2 0x1366027891289a3 0x13ba26dc3ad1329) (w 0x28dc50346b991da 0x26dc3a7831907da 0x4ec1cb46d78f06 0x3209dc459080a))))) (q (q (q (q (w 0x14fc2d681e90b7a 0x1a7c42884ef099a 0xa6c3bb80cb080a 0x163c28581b7033a) (w 0x1e241d3859312e2 0x2ac05883211442 0x12943be83df000a 0xeec4db8783145a)) (q (w 0x1b5c18987850e9e 0x1b5e5248a471492 0x1b5a373c8ef0f19 0x7ac00646eb941e) (w 0x176c43482730bfa 0x14240d88199052a 0x2ac05883310b5a 0xc4c1be83df000a))) (q (q (w 0x12942518a1106ca 0x15ac29e80530dd6 0x1d3c36b84d3119e 0x290a36bc783136e) (w 0x18143c646eb86ae 0x1bbe2df85bb0f1e 0x1bce36b84d50b56 0x2904306857d0f11)) (q (w 0x27c42c085e08e67 0xfb426187330f1a 0xc6437983eb07d2 0x234434746f38f06) (w 0x1d3e44d82c88e67 0x180a3b1c28d10e5 0x1c0b146f38de6 0xd5c22c47658016)))) (q (q (q (w 0x1db61c385928ed3 0x1e3c3c48557146d 0xf7c05885ac8ee3 0x14055898e90d3) (w 0x244e0f582fa91db 0x77a492c04f0235 0x263e16e82d703d6 0x281a4cac009015e)) (q (w 0x5ec14c49ab8b72 0x278619083fe9373 0x27c61c183a71455 0x1dec30a860b0ee1) (w 0x1dc637389ab0f06 0x1d3c31f46f38de6 0x288645b83968e9f 0x25c2515c0ff13f9))) (q (q (w 0x29063c48a2d8aae 0x16c2430c3eb10c1 0x1d92521c5ad07da 0x182c3c788f70ab2) (w 0x267c2f282690ef6 0xfa4477878d13ea 0x290c37785ab07aa 0x1b5c26a87830632)) (q (w 0x183452085d087ab 0x174618987830ba6 0x1e32477c693072d 0x13542d585d11356) (w 0x27c437986d70c02 0x234c22c45d187aa 0x32c08384051357 0x23b44ca87770ef2)))))))) (q (q (q (q (q (q (q (w 0x17441dd83df0162 0xd5c19083d50626 0x1294251877d0efe 0x1b5c3c387850de6) (w 0x17462b3860287ab 0x163c2ca81f51241 0x17ec0fc855e8de7 0x28523bcc8f70eef)) (q (w 0x52c26548ed8b76 0x27d605583de93e3 0x124c1d4814b098d 0x273e03589ce9483) (w 0x2c006800711f9 0x2926035839291fb 0x264414a818f0581 0x1a4e3498392949f))) (q (q (w 0x2682528c06b0746 0x143c4e04a5381fe 0x23ce06288f294ab 0xa4a52bc94d0a51) (w 0x23b43c64a598356 0x1e3c30386050f12 0x23b252dc3ef091a 0x1e243c68a5d887a)) (q (w 0x1b9a52fc6070c0a 0x296c36b877914ba 0xc6452f878f0dde 0x1dea36bc3d50f06) (w 0x1dc436b46ef8c2a 0x166c48c86908daf 0x296e1e589528ee3 0x1b0252fc8d30801)))) (q (q (q (w 0xc8427784530d5a 0x129450d4a6186ae 0x298e35384549437 0x17ea532c88f072d) (w 0x90c4e84a6787da 0x15140f7856293a3 0x29ae063840094d3 0x166a536c02502bd)) (q (w 0xc2c3624a6f8b66 0x1b1e00086c694e3 0x28f2539c92b0b35 0x250434f4a758a96) (w 0xc8426783ff0a52 0x285a53bc3c506ae 0x29e64d98a178b02 0x170c3bbc7770bed))) (q (q (w 0x29f62e185f694f7 0x29fe1dd835108d5 0x105a540c4050722 0x153c2c84a838776) (w 0x2a1e19084ee950b 0x2a2607f847b08a9 0x1732545c2770bf9 0x24643544a8d84ee)) (q (w 0xfe01f8452951f 0x2a362fb8a8d0bf9 0xc9a47ec78311f9 0x126418c40198032) (w 0x19fc34b4327892e 0x1b5631086d49523 0x2a344c9c3ef1325 0xc6c1dd84149527))))) (q (q (q (q (w 0x105405583e2952b 0x144427f40ab8836 0xb5a54bc3290ace 0x144c2c74a9984de) (w 0xd0419e858e9537 0x164c1a38590953b 0xe4c00c8390953f 0x21362b5884c8033)) (q (w 0xc8c2018015072d 0x2a8e269853c9543 0xf3c2d54aa58ad6 0x17042d64aa78b7e) (w 0x2aae1bf83669553 0x2ab62a6835d0a79 0x14a243ec56510f9 0x11ba1b7c37706de))) (q (q (w 0x14021bbc11706c2 0x28f2557c5090682 0x2ac62698aa306fa 0x972196c32d0835) (w 0xb7416c8ab384d6 0x2ade54e8414956b 0x2ae61a2834910f9 0x2ade2b2854b156e)) (q (w 0x2aee51e85a30bf1 0x2af623780af07c1 0xc4c240835d12d2 0x2c44ca49698946) (w 0x7542b1499587c2 0xb622b1c5450a7a 0xcf40554abf83aa 0xca40554ac1861e)))) (q (q (q (w 0x3045414ac3861e 0x2bc1b3846e9507 0x2b164d983e10012 0x21f451e851109ad) (w 0xa4a563c54b0aca 0x23841c94ac984a6 0x2b360df82c69597 0x662567c32b0835)) (q (w 0x155c2fb402d805a 0xeec1a8893695a3 0x13fa49bc46d08de 0x2952016c501005a) (w 0x146418c4a558ace 0x10dc216831895a7 0x2b5e06b832c95ab 0x2b6627f833f1421))) (q (q (w 0x2b6e22484410631 0x211256ec3f51305 0x260a422c3ef0702 0x27aa56fc30f0a32) (w 0x15342c74ae19302 0x2af655e846a95c7 0x2b962a989150bf9 0x163a537ca6f0bc1)) (q (w 0x10b4235855710b2 0x2b6420484a715aa 0x10262b3850f09fe 0x2b9e2e282b30bc5) (w 0x17f24e5c35d1395 0x17ea574c55305e2 0x972575c5c505da 0xb54576c2d9015a)))))) (q (q (q (q (q (w 0xfb427e841895df 0x34c2f385e50532 0xacc2f24af18572 0x2bd613b85ce95e7) (w 0x2bde2a982f70bf9 0x145c57cc2b70bcd 0x2bf60d985e695f7 0x152c2b2851b0b22)) (q (w 0x7a42e288fc95ff 0xdec1be85931272 0x2bfc29e8a3d0a7e 0x21f2580c54b0aca) (w 0xf0c52d4b03924e 0x2c161cc859494b7 0x2b8a4f0c3c513c1 0x16f45794ae3924e))) (q (q (w 0x94c0ea82d495e7 0x2c26505802c960f 0x165a585c8bb13a5 0x17ea586c55b0466) (w 0x30c09f4b0f83f2 0xe1c1bf846a9623 0x7c40f981389627 0x2c5e1c08318962b)) (q (w 0x16ba58cc25305ad 0x13ba58dc5bd049e 0x2c7634f84cd10a2 0x126a2b8c5710c05) (w 0x16e44e985f905e6 0x2c862ac85f8963f 0x2c8e18c855713a5 0x16aa592c3d31176)))) (q (q (q (w 0x94c4fc486990d2 0x2ca60db8520964f 0x2632595c4cf09dd 0xbe2596c30f0b86) (w 0x143c0ce4b2f84e2 0x170c18c4b318a36 0x2cd611985929667 0x2c22535c42314d5)) (q (w 0xc62584c5e70572 0x29f418c4a7b94f6 0x126a59bc8bb14fb 0x3ec0a04b39861e) (w 0x2cf606581429677 0xc6259fc37d12d5 0x2d062a58ab91326 0x2d0e2f181b30b29))) (q (q (w 0x21225a2c4d510c1 0xdf44c04b478196 0x18042878b089303 0x2d2635086de9613) (w 0x2a325a5c5b30b3d 0x23f2546c3130aae 0xaf42f34b4d8ab2 0xf142004b4f8a2e)) (q (w 0x2d4e1e283fe96a3 0x275e06283c513ad 0x2d5622988d30809 0x2af244cc8990595) (w 0x2d5e4bc84330902 0x17825acc23b0525 0x14642c78b5b8bde 0x17a25aec4c3114e))))) (q (q (q (q (w 0x30c4d24b5f8b8a 0x17dc42285e096c3 0x131c22188a696c7 0x15442fb4b658992) (w 0x25e42ec84bf16cf 0x2dae1908a2e96d3 0x1e225b6c0c31369 0x133c35c4b6f8dde)) (q (w 0x1e143c3832113c2 0x163c285850f16d2 0x1b5c2ab877d0f16 0x107c22189790866) (w 0x1e0c5b28b5d0f06 0x281c3738a350efe 0x25e43734b5d96de 0x17da5b4c783074e))) (q (q (w 0x249c2e1848d0b0e 0x1a543674b718f06 0x170c5b885e096e7 0x1b9c5b8c783124e) (w 0x281c5b78b5d16d2 0x29cc34d4b5d946a 0x17dc4f084cf0b66 0x15942ab87850f0e)) (q (w 0x1dec30a87890ace 0x1b5c3be878b078a 0x110c4bc8433097e 0x28143c7878316ca) (w 0x28d45ae86e7083e 0x3ac0a74b698efe 0xf14119877d082e 0x6cc01f88fd0776)))) (q (q (q (w 0x17bc3c58597099e 0xd5c2d985b90b8a 0x14643c287870bc2 0x1e242b3856511ae) (w 0x229c23a84c90dde 0x2da426184950f06 0x28d45ae8a050f1e 0x2dba5b4c6e70efe)) (q (w 0x28143c7878309b6 0x1e3c5b88b6e96eb 0x2d745b48b75140a 0x17da5aec6e7146a) (w 0x155c2c78b698bb2 0x2dd61f489b296e3 0x2dde2ab854b0632 0x1be43be806b11e5))) (q (q (w 0x7c419088fd046a 0x1e2420485970f0a 0x17142ec877b0c2a 0x5e41bf85fd0bee) (w 0x1df44b48abd0e32 0x10cc223843d0dae 0x107c3c1844312f2 0x2d74502878f0906)) (q (w 0x2a4a204ca330f02 0x120c3c186d716ee 0x102620486e68df3 0x10cc21e837b1579) (w 0x1be4344471992f2 0xd1436b87190f1a 0x28143c784830812 0x2d743c18a330f02))))))) (q (q (q (q (q (q (w 0x130c2418a068813 0x10245ae8a330f02 0x1b8e30e86e28d13 0xeb42e189e5166d) (w 0x2dbc49386f9874e 0x2d743c18a07146a 0x1a2637386890812 0x1e245028b710f1d)) (q (w 0x12c43c189790dde 0x1a243008a35096e 0x7d42fc47198dce 0x1a84356813a8f1b) (w 0x133c27786c10d2a 0x2c041e2878706ae 0xf5426b83210f16 0x142c28785190f0a))) (q (q (w 0x128c3bf84a50efa 0x281c3bd86170f02 0x1a2438c86ef0f12 0x163c0d98b4c8277) (w 0x170c2e289270b2a 0x1e0409d85e10bce 0x1e24503877b0c2e 0x1a2430087830dde)) (q (w 0x173a09dc6e70e32 0x6fc295468987e2 0x1bbe08084548dcf 0x1e8238cc4350835) (w 0x13c0b042af855e 0x40c082861c8eff 0x124c2478318820b 0x1e0e1d588e88f03)))) (q (q (q (w 0x86e10d821f02cd 0x1e64006800b0ea1 0x1d4624685fc843f 0x87a3c2c11305b1) (w 0xfa42d5421f800e 0x76416c478787e2 0x1e3e11582128f13 0x259a474c26b0bf5)) (q (w 0x2bc23548f387de 0x31447848fd88de 0x10f4571897892cf 0x27d61f489f4940b) (w 0x281e1908a2113c1 0x26ae1e289ab13c1 0xb5a10fc799043d 0xd3400f4a3384ae))) (q (q (w 0x67a00fc097037a 0x134c5344a358362 0xd2418c4a699546 0x93c2de85ac9547) (w 0xb6405682d49603 0x2d760f88592969b 0x1c8a5b7c0ff0281 0x22fe15288bf0876)) (q (w 0x14225bbc8bb08d9 0x2b742f04b7982f6 0x2dee2a3852a95bb 0x972496c92d0b35) (w 0x247c1434b7d84de 0x179c2d9829d0b36 0xdec1db491f8bc2 0x2e06054816296ff))))) (q (q (q (q (w 0x11cc23783eb162d 0x16ac137825888e7 0xf5c2d84b178b62 0x2ad60eb8ab49707) (w 0x6625c2c1930531 0x66627f85090362 0x1e5a5c3c66f0595 0x232416448bf917e)) (q (w 0x1b26364852c9193 0x17ec2fc83870935 0x2e2e267859a9713 0x207a5c6c2430b3d) (w 0x90c1414b8f921a 0xd241a0841a9723 0x267c13882be9727 0x17cc57a4b958bca))) (q (q (w 0x11bc1c3854295eb 0x9c2844b9786ba 0xfac2374027804a 0x2d6235bc6b707c2) (w 0x80c1638b5982f6 0x20325ccc65d0c52 0x299c5bb4b9b8b5e 0x17f2533c30f090e)) (q (w 0x133c2954b9d8aba 0x5ec4bd4b9f8392 0x2e8627e819c92f7 0x23de2dc88f710d1) (w 0x163a5d1c5b91399 0x2a8c2f14ba58a32 0x2a8e12c887302ee 0x9ac2a182cf04b1)))) (q (q (q (w 0x15442fb85f906fa 0x11841678542974f 0x24f25d4c5f70bf2 0x1804237493d8bea) (w 0x11943014bab8a8a 0xb445d545318a62 0x17ea49ec93d0bf6 0x14cc167860308b6)) (q (w 0x21cc5d48531127a 0x2b541a488690bc6 0x16ac0588ba70632 0x14ce3c385b90b5a) (w 0x21a458f8435057d 0x139c5c782591752 0x1e1c299817702e2 0x16ac0588ba70ba6))) (q (q (w 0x17e2299c5b90b5a 0x13943b2855305e2 0x267c2f0887304d2 0x16ac05885330bca) (w 0x1512299c5b90b5a 0x28ba49ec53f06fe 0x101c4344b8f8746 0x16ac29d835d0c06)) (q (w 0x184c3e0453b8f0e 0x19641044ba78c2a 0x1e7c41380cb0306 0x24c0328ba70fd2) (w 0xc841d088468cb3 0x202c386882700da 0xbc0608ba70fd2 0x128c197865900fa)))))) (q (q (q (q (q (w 0x101c1c589b710d2 0x1e1c18c86030a7a 0x6f42728a230b56 0x19661a48521036e) (w 0x26de4d489970f81 0x265c5d4c6071021 0x26de21989b69757 0x2e9a5d6c3210729)) (q (w 0x26dc434846f0902 0x13943c383490632 0x36c197802e8903 0x20ea197c4470866) (w 0x180424087cb0c16 0xb4c4f3853b0cb2 0x14cc0df81d903b6 0x96427287870632))) (q (q (w 0x2c41a4852102de 0x202a240c5ad0b56 0x2eac29dc83b0c12 0x1f0430488888cb3) (w 0xbec161853b0c2a 0x2e5c16c88690866 0x5bc12c816d0a66 0x18042d680b10a42)) (q (w 0x1e1c1a48319127a 0x21a229dc4e50b56 0x26de2998609936e 0x2ea440549e78f0e) (w 0x2e9e1908966972f 0x2ea6413872b0fd2 0x1ef25d5c0cb0801 0x22ac5d58baf8c2a)))) (q (q (q (w 0x1c6a5d8c1410c82 0x2ec43c9879b174e 0xcbe19780651752 0xddc0b18659088e) (w 0x14cc4f383d708c6 0x5bc12c841f0776 0x18042d685ab0162 0x120429d80fb127a)) (q (w 0xc642908a23037a 0x12061a484e50f0e 0x14ee251835d12c9 0xc8406388b30511) (w 0x204c39287e30306 0x6e419747998f32 0x58c2a18555000e 0x14ec1bb80fb05a6))) (q (q (w 0x1e644bc88f306ba 0x180c2b6819b07aa 0x8ec22184a3088e 0x21cc134841f0776) (w 0x16b405884810bc6 0x150a197c5ab07ae 0xaf43b2855503aa 0xc3418a835d089a)) (q (w 0x181c40c437784d2 0x21cc1bb83191046 0x36c017453b8162 0x1a7c447839700ca) (w 0xbe20f832107fe 0x199c44780790725 0x1f7c0c1839f0506 0xbc3c9877d0fd2))))) (q (q (q (q (w 0x1a94535402f853a 0x201c3cd8727018e 0x66c01780db8fca 0xd8430181630ada) (w 0xeec11d835108ca 0x1022017c0b1053a 0x184c3cb439f925e 0x19ac1cf84098f3e)) (q (w 0x107c19083ff0d46 0x1fbc30387e88d4b 0x18042b680db0d4a 0x11241a5802f0ac6) (w 0xcbc1bb853b067e 0xeec11d853307ae 0x178c439829d0f0e 0x16b42d580b10902))) (q (q (w 0xbe3c385330c12 0x36e3d980fd0e8d 0x1eac197c0fd0e7d 0x27f206dc0db0c26) (w 0x184c4728bab115a 0x4dc20480db172e 0x1d94135824f04da 0x139c1c585550a2e)) (q (w 0x128c5528a6915b2 0x21a4232846708b6 0x13ac507856b080e 0x16ac05883bb0a66) (w 0x36e3c3841f0b5a 0x119429e83830769 0x180420384b710d2 0xd2e1a287870b56)))) (q (q (q (w 0x150c0b782d304b1 0xd741c1852108e6 0x14ec1da85e3121a 0x7721bbc3450162) (w 0x13c169825902e6 0x21641c1846f0a86 0x12f41ea879912f2 0x14cc1eb8377088e)) (q (w 0x16b42d580b10476 0x15b41a28787083e 0x36c017834b0c06 0x178a017c787136e) (w 0x147c48880db8366 0x75427387650632 0x2a8c29e85451602 0x101c4348aad08ca))) (q (q (w 0x1e1c01789fb0aca 0xbe2d685ab0162 0xd2e2b2854f0a7d 0x15141bbca4d05b1) (w 0xc641e9853f03f2 0x9a43b281d5127a 0x2c42f28873133e 0xbc2f084e50b5a)) (q (w 0x32c4da43b58b56 0x16ac298886887ab 0x10241eb83768813 0x14fc0fc83b5061e) (w 0x21cc0ea893d0a8a 0x267c2f282690eca 0x2c401785e109ca 0x1e8a1bbc5ad0b56))))))))) (q (q (q (q (q (q (q (q (w 0x181c3cf43b5936a 0x4ec03c83b5136a 0x12821dac0c1053a 0x102626184c90252) (w 0x15b4299823b0769 0xd2c2b5898d1726 0x9a43b2887303aa 0x16ac058899f0bca)) (q (w 0xbc2f084e50b5a 0xe5a1dac3770c02 0x1962232c8270642 0x118623084678986) (w 0x7e416c846308cd 0xed443484610a86 0x15ac4c6830f068e 0x7541a583770c02))) (q (q (w 0x21cc13484e50eca 0xbc2f2899f0bc2 0x16b42d580b10a66 0x73c30e8652805f) (w 0x2c0038678839f 0x1c3a943779036 0x67a1dac7ad0016 0x1186109820f0ade)) (q (w 0x842233c7330725 0x2c003816102be 0x8440248a6c8903 0x341da45318426) (w 0x14c65a68530876b 0xb62240c00d0901 0xfac1f145318a62 0xfd42e6446388c6)))) (q (q (q (w 0x1d5a29dc5fd0bf2 0x1f14003800b001a 0x15562b482108a8b 0x16442ca83831241) (w 0x182655783308ac7 0x194e3e383210f79 0x84232cc27105a9 0x142233cc1b3035a)) (q (w 0xbc457746a58636 0x1d4e4ac85cc8e67 0x77c1c385690abd 0x1e6643a85fb0bf2) (w 0x14fa459cb0f0bed 0x251c16c49218aa6 0x15b4301492f83a2 0x19661348658928f))) (q (q (w 0x25660d981ad041d 0xa6a2e5c7530b95 0xc242d6475382be 0x26de493859492cb) (w 0x24424f3c56f0c05 0x152c2c84a238ace 0x29a61ab8390949b 0x1aaa535c99f057d)) (q (w 0x2996229831b14ca 0x141a536c1910535 0x97416b4aa38ad6 0x159c26a4aa59246) (w 0x16e42fc4b0f8aca 0x2e5e0f482d8969b 0xd661ac8353078d 0x12825d4c3870abd))))) (q (q (q (q (w 0x17ea5d8c30d061e 0xf7a5d4c5f91752 0x3625d9c4a3094a 0xc625dac41713da) (w 0x8525dbc3a9075e 0x249a011c0230052 0x22ec24d47518ea2 0xfd41938381114e)) (q (w 0x74e0e9834a9773 0xb5a1a5c313076d 0x9bc13b89c5009e 0x7bc0fa8210938b) (w 0x12c0f04bbb8c02 0x6b40b68679042a 0x22dc1c846798366 0xbcc3c24bbd87fe))) (q (q (w 0x1c6625287188f0b 0x2a2e2a58a8b1271 0x17f24abc56712ad 0x16425dcc5f91772) (w 0x2b925dfc50f0ace 0xd4448a4bc18aca 0x171417685f89787 0x2f1e0d98596978b)) (q (w 0xaf45e4c2f3029d 0x130a5e5c5e90bf6 0x18044db4bcd924e 0x17142f04bcf979a) (w 0x17fc13885e297a3 0xd5c22b4bd38b8a 0x2f5e1d8831897ab 0x13ba35ec6bd09dd)))) (q (q (q (w 0x14199492d925a 0x14aa5ecc3e30156 0xcfc4264bdb8392 0x145c2804bdd8692) (w 0x2f8644a820697bf 0x21025f1c4750bf9 0x239e47388110c1e 0x265e4cb88a30f81)) (q (w 0x11dc529884f095d 0xf145aa484f8846 0x2f961e286ee96ab 0x9bc2d380b104bd) (w 0xc3c18983b897cf 0x10541a089ea97d3 0x12e025821097d7 0xa6414980a904bd))) (q (q (w 0xeec35686ee97db 0x12e025821497df 0x1145f8c38b00c1 0x11609981390bfa) (w 0xf145a88b490b41 0x6dc0d8821497e7 0x13540c5848097eb 0x171c18c4bf789c6)) (q (w 0xaec05c80f897f3 0xd3407c4bfb95b6 0x2ffe291834917fb 0x27d2268c1f509a1) (w 0xfd457a440b8816 0x118e057846293eb 0x210a2b0c4e70ac1 0x15945564843894e)))))) (q (q (q (q (q (w 0x231e2b688c6955b 0x2c32525c5671495 0x343b24af58756 0x29362b28a4c8ecb) (w 0x1362536c0d714d9 0xd1456044d989c6 0xc461888ade9583 0x281256fc3171659)) (q (w 0x5640e74a058aca 0x299e18b8a66839f 0x2bc2586c17717f5 0x15945714af1885a) (w 0x2cb62b4860295c7 0x1fa5abc43d16ad 0x2ad203ec07d0006 0x15ac558407f8012))) (q (q (w 0x2ad61868ac69563 0x25da563c4a316ad 0x7bc2af4977894a 0xe84036839496af) (w 0x1eb41da4bfb8642 0xc0028118876b 0x300611889b68233 0x84402581ef03c1)) (q (w 0x30160bd82149807 0xc54603c4e71479 0x140ce4c0989c6 0x139c2c84c0b84be) (w 0xc844164c0d89ca 0x304652d859a981f 0x14962808aaf0a49 0x14fc29e805303b9)))) (q (q (q (w 0x11d45f2887a83bb 0x2c00686b297cb 0x1422359c81f000e 0xd5c29746098c12) (w 0x163c1c586f29827 0x3056053811a8de7 0x4f609e83571595 0x11321c5c38b00c5)) (q (w 0x34c14a4acb881e 0x30662528602982f 0x17f260dc6cd0a5d 0xf142cd4c1d8ab2) (w 0x30860f782d4983f 0x308e59381ab1591 0x1c005800d02c9 0x92c3b24c2589c6))) (q (q (w 0x30a64f384d4984f 0x2ed2615c3470a41 0x44c2374c2d8b4e 0x30c60c784d6985f) (w 0x84a619c6a10809 0x150261ac5690462 0xa414a497f92fe 0x25aa61bc2531592)) (q (w 0x107620b841d067e 0x17924b5c4190951 0x179a61cc5c307de 0x173a61dc347068a) (w 0x167261ec2530496 0xf145304c3f9256 0x310606a829494c3 0x309a621c1930525))))) (q (q (q (q (w 0x311614a8299031e 0xa12623c3990729 0xadc6124c498486 0xbb416b4c4b8566) (w 0x313e15f85e4989b 0x1c94005800d0e2d 0x3a38bc725000e 0x2054006800b000e)) (q (w 0xad40c48298801f 0x3400381608e4b 0x16542ab83b698a3 0x2ee42c94c538b22) (w 0x31562e183190aae 0x218c62bc0fd0e79 0x1b244324c598282 0x1b6c2ce46c98392))) (q (q (w 0x90c36dc4cf17b6 0xb6287802c98b7 0x1b662ce86d90405 0x31762ce89190c81) (w 0xb240e480fd0e89 0x316431f889b058e 0x31862dc85e298bf 0x315a631c3570fe1)) (q (w 0x12f42fb4c57820e 0x170c4934c658bc2 0x31962cb8c6509d2 0x60c5ed894f0505) (w 0x2f6e1ab89a4929f 0x253e12184cf129d 0x13741b883e714e1 0x16842ce83390352)))) (q (q (q (w 0x80c27884f50a5e 0x10e426781c9129e 0x24ac333894110a2 0x60c12182830cc6) (w 0xa0e2b289328353 0xce606580c30e3d 0x1d821b8c1830c49 0x1376005800d000e)) (q (w 0xc01281e10425 0x6b40cd819f03c3 0x1c6c06287928337 0x217c431419f8672) (w 0x13724a7c2050c4b 0x1c32644dd900a 0x29c6409800b001a 0x24121bbc00d06ed))) (q (q (w 0x22541c94c678306 0x1a44a74895840a 0x31ae121883c98d3 0x31b63d081831055) (w 0x210a637c5670a01 0x2faa638c3410692 0x2cfc430884309ee 0x25bc4b08c710632)) (q (w 0xf5e1eb84a708da 0x210e1908079072d 0x2c424b0c0cb050d 0x93c5544c7181fa) (w 0x24860ea892098e7 0x23aa63ac1f10421 0x57a63bc9970b8a 0xa413b89c51096))))))) (q (q (q (q (q (q (w 0x9bc1398293052a 0x271603c89049097 0x30463cc0790285 0x1be037861c98f7) (w 0x31f625380cb0fbd 0x17ea5c6c3c51719 0x1fbc3ee873b0916 0x13a427285e098ff)) (q (w 0xc841ab88249903 0x1f2a641c3950726 0x2092113c95d044e 0x81c432879d0306) (w 0x25760d98238904b 0x321630a86111071 0x25404881b50471 0x8e612985ae8123))) (q (q (w 0x115a4bec17312f9 0x67c4e84c879132 0x64c5dd49d18f26 0x41c03481409777) (w 0x322e30587bc9913 0x1f72634c1c918d1 0x133c1244c8d86ae 0xde419c80190a52)) (q (w 0x1c0402b814d06ea 0x18b432f868d1452 0x26430c861d0002 0x494164801504ce) (w 0x223c4a088630246 0x1aac323863b0c52 0x323422b89a50d5e 0x1f7408387590fa6)))) (q (q (q (w 0xcdc3f381cd038a 0x32343f3401588ea 0x65c06782988033 0x9e013860880af) (w 0x179204cc50f0bc5 0x62c5ef4123888e 0x8bc115875a8493 0x16c452183de8673)) (q (w 0x6fc0bd861a86eb 0x5121bcc213042a 0x1d6a1efc2cb113a 0x293230dc2f505ee) (w 0x2a7c193462d8a26 0x1ef231dc5590bfa 0x185c3ef465f8c2e 0x290e3de81490d1b))) (q (q (w 0x6cc3f48c6111bd 0x2f7e30d822f036e 0x125432fc65f0fbd 0x8bc3ad85c10bf6) (w 0x323664587ef0456 0x3234647c6150fd1 0x322c5efc7ef17be 0x8c03d4c8d8f7a)) (q (w 0xc6422583ab01ee 0x6f42df804b124e 0x274c0dd81b117ea 0x164c2c88a9f0bee) (w 0x16b203dc5690fc6 0x17c42a58c0317ee 0x15a464587ef00f6 0xc9c2fa8a9e80f7))))) (q (q (q (q (w 0xbd43f1856900f6 0x322c3f7861b05ee 0x290c3de8c8d191e 0x3e405b80dc80f7) (w 0x244401c81e101ee 0xc643ad8c030cf2 0x16fc2e085570a96 0x15a431d85fb0bfa)) (q (w 0x3763f18c8b0fde 0x37407cc4950d19 0x1ec6478c8b0fde 0x1ee3de8a43191a) (w 0x266c453854b0029 0x1d6c2e085fb0bf2 0x1f8c118822b02a6 0x563de873b05c6))) (q (q (w 0x17dc2c48c6111b5 0x12d430140dd8b82 0x1ef4118815301ba 0x17041388965191e) (w 0x7863de81f105f2 0x152c3ee8019190d 0x17ec2fc899b08ea 0x540a9875b0b82)) (q (w 0xb8c118822b045e 0x323c39d80fd0f7a 0x1ef464587ef03c2 0x163a00ac7a700f6) (w 0x229c1d6844517fa 0x1f8c34680dd0bea 0x2594647827504e2 0x540f882f90b82)))) (q (q (q (w 0x322c3f787bd00f6 0x6635389be802b 0x266c3ee80dd9452 0x11d42a587e70d1a) (w 0x1d6c2e085fb0bf2 0x8c4115822f0e02 0x1fbc00a8c8f01fa 0x1ec39d87bd1916)) (q (w 0x22f446d40158f4e 0x300c17c89bd04e2 0x17dc49c81f90aae 0x1ef464587ef0fc6) (w 0x249c2c941e18ad2 0x15a40f085bf0be2 0x7863f18c8b0fde 0x22ea225cbaf0fd1))) (q (q (w 0x9451a468d953e 0x22f622d85ae804b 0x7842fa8a9f114d 0x1ec00a865f0ad2) (w 0x323c3f18c8b0fde 0x28540cd407b8f7a 0x1794590854b1806 0x1fb42dc8b4d088e)) (q (w 0x1fbc3de85690c22 0x1ec32f8c8f1916 0x236a00ac7bd002a 0x2c4203dc5fb0b72) (w 0x3f4180867b0c7a 0x8645ef873b05c6 0x300a0cdc793054a 0x274c2b4893917ee)))))) (q (q (q (q (q (w 0x1fb43f485b9119a 0xbd417b86110c2a 0x12543d3871f0336 0x300a0f0cc8b0fde) (w 0x152c4db875b0362 0x17f43f185690c76 0x78403d48db892a 0x543f7865f092a)) (q (w 0x15520f0cc8b0f7a 0xa1c3f481bf02f6 0x226c31186150596 0x2c44152863f0c82) (w 0x78439d82e301fa 0x5438f819f0336 0x1ef464587930f4e 0x41c23787dc802b))) (q (q (w 0x155c4bc419b81f6 0x28d623b86ee83c3 0x132c30d858b0ea1 0x1fb43f48447045e) (w 0x197c0a486110c2a 0x13822c5c7bd0fc6 0x162c3f743e787ce 0x17c428d859089c3)) (q (w 0x146c2f4458b8c36 0x1fb43f48447057a 0x185c30886150fbe 0x1d4430d85fa8ea3) (w 0x15a42c588da8ea3 0x1fb43f485c50b86 0x185c30886150fbe 0x1fbc3de84e10ea2)))) (q (q (q (w 0x2b6c2f344e19916 0x162e15e85570a36 0x1f8c2c585590eb5 0x236e1d984ca8ea3) (w 0x290e5148701029a 0x1f7c3f687e9088e 0x189c30b86110c2a 0xb8c07e82c90cea)) (q (w 0x90c3de84e10e76 0x1e9c3c980150fd6 0x19d43138a42975f 0x138439d80fd0592) (w 0x1f7c3f687e9088e 0x1e9c30b86110c2a 0x13865d7823b0f7a 0x4dc2ff814717e1))) (q (q (w 0x28c0b9826f0266 0x98412d8009015a 0x51c0fd8bf084b7 0x2b40518133026e) (w 0x16945f38b170012 0x1cec12d85fb0bfa 0x2ebc27082df05c6 0x1ef464587ef0f4e)) (q (w 0x90c00a87ea8147 0x563c987a70476 0x67c10c86610601 0x2b63c9871f054a) (w 0x1fa4032856906f1 0xa940568615136a 0x2b638f8793033e 0x96e07e874f18e1))))) (q (q (q (q (w 0x2b416f807b0fdd 0x322c00a80a30f7a 0x128c236407b8f4e 0x274430b80fb0fbe) (w 0x17ec2d9859f0776 0x189c49588490fba 0x1fac62486690cc6 0xa9405682df00f6)) (q (w 0x1e9c051871f033e 0x1ef464587ef0f26 0x3f4336407b802a 0x14645af875a8147) (w 0x229c223822b045e 0xa7445c87df0fd2 0x86418086170c2a 0x26da056c7bd0fc6))) (q (q (w 0x12342b482618a32 0x1f7c3f687e9114e 0x2b430b86110c2a 0x1f8c07c873b0146) (w 0x3e439d40a38f7a 0x28e3de80a305c6 0x3e439d82e304b5 0x5403d80a30e3e)) (q (w 0x322c3f787930f4e 0x230c45c40158f7a 0x10fc5db407b853a 0x17ea051c4c5098e) (w 0x2d6c54f40ad8b72 0x1fba07cc5191222 0x128c3ee425b9916 0xe1c18c4379820e)))) (q (q (q (w 0x6040be823c887f 0x2c2a270c1c1038e 0x19862248adb0aa2 0xf9e2ce83e70b41) (w 0x188432486e502ba 0x134c299415d8c3e 0x1be039806e8c3f 0x164a039c0b104b1)) (q (w 0xecc310c54b0aca 0x89411187e90e02 0x18443de46498432 0x133449a46638fda) (w 0x159449985f90cdb 0x6fc0e487e70a96 0x1b9644d892b059a 0x66c4cf837f12f1))) (q (q (w 0x1254251861b13a6 0x41c39d87dd18fe 0x16e42f587e301fa 0x2b424a873a8337) (w 0x28da30dc2df05c6 0xaec2f087510a32 0x16e43f184470246 0x138433482868e9f)) (q (w 0x67c09f83df0c4e 0x18543f480790e9e 0x1e4c3ac87e10fa6 0x1c7a3a8c61b0336) (w 0x1ef43c982a500f6 0x1fa43a7819e80f7 0x19c43118615050a 0x186c03d87510592)))))))) (q (q (q (q (q (q (q (w 0x1ee3de87930336 0x1f7424a814910fd 0x3ec07e81070e76 0x19b450a419b8fc6) (w 0x24643f288e518de 0x2324338817b0306 0x90c223819b1292 0x125443f461b8fd2)) (q (w 0x1c0439d87dd0296 0x1a407d80fd020e 0x1f8c0cf89b513a2 0x502336c7930486) (w 0xb7c372863f00f2 0x1fa4336819b0c36 0x186e3c982430c2a 0x80c03781c102cd))) (q (q (w 0x4fc0a082810192 0x19cc33a84390c4e 0x66c17e82ff1292 0xa8c14f82a50e3e) (w 0x1f4c03d87eb0c36 0x1e4c3d387590fc2 0x197c12d80150efa 0x131200ac7bd0cc6)) (q (w 0x217c102406f914e 0x3261ab8c8680f7 0x1d6a0cdc2310b25 0x1502140c2b3056e) (w 0x2b4a14fc1e903ea 0xa8e2c985950ab6 0xa8c17ec3ab17ad 0x19b60e482c68c37)))) (q (q (q (w 0x1b9611a82330eb5 0xa4c02580231701 0x17e2011c193170a 0x2ee23a7c27304e2) (w 0x8645824751953e 0x217e5568b368fc3 0x193c63083491651 0x2b41a4832690ff)) (q (w 0x255a45cc64f18c2 0x1b5428648c38762 0x145422485e68dab 0x253429748e58572) (w 0x274603c8864926b 0x290e13582710525 0x218a582c4a30ba1 0x147418c4b2980f2))) (q (q (w 0x25e414088d696bf 0x2ebe3f185570ab2 0x28dc26a83ad12ad 0x23de3f185b911ee) (w 0x252a5ebc1bf1869 0x1464581494b86ae 0x16e451b8a3f11ee 0x170c56948f78fc6)) (q (w 0x25e414085e50bce 0xa063f185570ab2 0x222a569c18917d9 0x2f7e2fb88a70962) (w 0x171449383390b25 0x1fa41408bdf0b86 0x1ef400a87e30c2a 0x198c301825b0cbe))))) (q (q (q (q (w 0x81c0bd8bec8673 0x164c2c782190bb6 0x2f7c2e185c5124e 0x1f8c30a87e911ee) (w 0x198c25187bd002a 0x504321843904b6 0xde419c877d00f2 0xce63d3865f0c06)) (q (w 0x198c19c8281191d 0x96c32f87bd002a 0xb2c44e88628503 0xce60e4810700f2) (w 0x27421bcc569191d 0x133c29786d10cba 0x23dc1ab81c90fd6 0x15945d787e50fce))) (q (q (w 0x180432f80150ace 0x1e9c3ee825b0502 0x198c1bc877d191e 0x24d24e8c2810f7a) (w 0x2ca43f5863f099e 0x7243f288f706ae 0x1fa43f38567175e 0xde43be82250c92)) (q (w 0x1e9c3ee89d10cc6 0x180432f87bd002a 0x28a1bcc25b0502 0x1b4429740a3829a) (w 0x2af42ee83511732 0x1fac2e184cf179a 0x274c2fb81c905be 0x1df43f287e70bfa)))) (q (q (q (w 0x15a42b38565175e 0x180400a87a70fc6 0x197c3de8c8f0906 0x198c1bc825b0502) (w 0x16042ec84c28c93 0x18045d78c650bee 0x198c3248219191e 0x1ef400a83790906)) (q (w 0xa0612d82810cbe 0xde60e48b8710c9 0x1e42324c02101e9 0xfec254477d967a) (w 0x23de18d85068f4f 0x34003800b0ea5 0x244c16e4753984e 0x7bc16c491385ae))) (q (q (w 0x10124e8c1f9126b 0x4ea5c3c303060e 0x5ec0ff8b99842a 0x11c20ffc21900ca) (w 0x60c09d4baf87c2 0x32c45889fc97bf 0x19de19086769163 0xbe2d385a9005d)) (q (w 0x16a60fc81f1177d 0x13d41a881bf13c5 0x60c19088430412 0xf94342842893c7) (w 0xe741cd8403080a 0x9ea1cecbad0642 0x141a077c5e501de 0x1e409d427b8a2e)))))) (q (q (q (q (q (w 0xfbc1a4844c87cb 0x822214c5e50bc6 0xabc38d468580f2 0xaac38e42af854e) (w 0x31463c42a7854e 0x8b40c482148557 0x1c6e0058c50845b 0x2fc62e282bb0bc9)) (q (w 0x77c09b855100c1 0x9740f78009016e 0x21a2030c0ad0bfa 0x267c6124bfd8b72) (w 0x31462dc88cd1893 0x3196006800b0235 0x2b6a638c8ad16a1 0xbc40054c7f8aa2))) (q (q (w 0x155c2fe4c8b918a 0x170c28c83270632 0x1372646c5e50bce 0x1d92647c2f105da) (w 0x20ca648c233046a 0x1d4a649c8390a96 0x30823a9c2b50562 0x212c2fc4c2185e2)) (q (w 0x1d4c14a484b85da 0x18603082d68ea7 0x122c179811315d6 0x2bb264ac1530f0a) (w 0x274a576c17303de 0x164245ec5b9117a 0x325e300851b046a 0x14fa1bbc81b06ed)))) (q (q (q (w 0x32663008c250e36 0x24d255fc2f1157d 0x1d44151493585e2 0xb6459081e90b86) (w 0x326e30082f1126a 0x325a64ec2f11839 0x117c64e4c978b16 0x112445d4c9f9936)) (q (w 0x1514650caeb17e2 0x1f143e58c97193e 0x1372651c6170c26 0x202c64b8c9f1942) (w 0x328c40287c10c2a 0x1e9e4cb87a7192a 0x23aa64ac5131421 0x14e455547a78f4e))) (q (q (w 0x17f44a8847100a6 0xbcc08985fb015a 0xa4a089c7850916 0x1c005853982be) (w 0x309c2e280ee8f0b 0x325c64f8c8f09ba 0x328c3e086151016 0xfec254811302a6)) (q (w 0xae4487890d132e 0x1b437f40ef8f4e 0x94c49a853a8f4f 0x24d646082d70eca) (w 0xc5418b849b0de9 0x3be07788ea9557 0x2fa652c0790729 0x23fa050c0a107ee))))) (q (q (q (q (w 0x3fc3fd4ca787ee 0x18643694ca98e8e 0xbae1758a988c33 0xb62369c6471675) (w 0x1512030c2f300c2 0x2bfc5a6897f03aa 0xd441ab87c90a96 0xaf401c80f49533)) (q (w 0x1842a2812b064e 0x50c07d80c11936 0xe4c34b86470282 0x54c45282f31532) (w 0x129c1d0806d17e2 0x1ef437f87cb0876 0x23ac30b86130f8a 0xe64cb813b01de))) (q (q (w 0x20142c5855909b9 0x4ae11b85e680c3 0xc9c28c8c9b153e 0x202c03085fd0252) (w 0x180421d8bf10c2a 0x54c17987c1100a 0x265c07780390fbe 0x8cc5df403991d6)) (q (w 0x164c1d5849a8253 0x156411985c31533 0x32ae3008c9d1642 0xb72656c01916dd) (w 0x32aa657c71b18ca 0x325c5f8854505e2 0x1f143de87cb0876 0x51c30b86131946)))) (q (q (q (w 0x13746478caa9947 0x2fc430a880b192e 0x20143e084a70876 0x328e0a38ca30fbe) (w 0x32ae300868d0bf9 0x156464e83f51531 0x2a6611986011642 0x265c01c8ca311d5)) (q (w 0x19240ce403981de 0x6c421d8af10176 0xae444180d30532 0x13f464685208c93) (w 0xbcc1f1841910de 0x94c14c81b10c92 0x10ec069888302a6 0x265c32f84a7182e))) (q (q (w 0xae4486890f01de 0x3bc32f486f8072 0x13f41f1841881df 0x3d401a819d15e2) (w 0x179414c81b1194e 0x10ec069888304a6 0x51c07784a7182e 0xe415c890f10de)) (q (w 0xe63238b6e806b 0xad411a89090531 0xd447540ef8c02 0x21f418d8c46806b) (w 0x219428785071012 0x60c21c888f100e 0x88c482864302f6 0x1c1463e880b167a))))))) (q (q (q (q (q (q (w 0x228430b86150f2e 0xa0430084a900f2 0x2f845d642b5932e 0x246c5c644fd8306) (w 0xad409d486f9292 0x8ec45e42b5806a 0x2524164854b101a 0x18fc0e4889b1012)) (q (w 0xb8c07e89c707be 0x1cfc63e880b00f2 0x228430b86150f2e 0xad40a384a9132e) (w 0xad647580350276 0x8840e3c1c70479 0x27141448209043a 0xc8c287850702f6))) (q (q (w 0x2fec1ca87c70636 0x190c3118439111e 0x18040658b3d0c82 0xe843dd87550f86) (w 0x2fc42a2421d80da 0x2c841c3858b15b6 0x8863e285fb0bf2 0x23ac309821d0f95)) (q (w 0x1f04140813b0dfe 0xd415a87a50f22 0x194c2ac8128843b 0x12b45f883950a8a) (w 0x184c3e58c97083e 0x69c0e341298f8a 0x2584144820903ca 0x143c283817b138a)))) (q (q (q (w 0x276418d83230ca6 0x184c3e580790252 0x10e4447899711d6 0x27f432086430c46) (w 0x51c39c80fd0196 0x1f043c887a5043a 0xad43e187550f76 0xd4140813b0c02)) (q (w 0x315417b87648253 0x146428d850f13f2 0x18042f385e517e2 0x22e20d3c2b9121a) (w 0xbdc60e41c7921a 0x18459a84dc83cb 0x31dc030421d8c02 0x23ac4cb85fb0bfa))) (q (q (w 0x2fb40d58590847b 0x18426e89d30a36 0x122c11e82f705ea 0x23ac15c89970c02) (w 0x3b459885e6856b 0xae414a8293148a 0xb8c07e89a6917b 0x12a403c82b50e7e)) (q (w 0x8ec01a88a10276 0x185c30a880b117a 0x193a15ac12911d6 0x93426b46618cc2) (w 0x292c119854503ba 0x2426300854b0c42 0x77464c8c3117d9 0x152c57b8a8b13a6))))) (q (q (q (q (w 0x2f9c238491b8c02 0xb3416f80fb0bf6 0x19541a8889b058e 0x72411d8865112a) (w 0x11c62ab8b68858f 0x69c2248adb18a6 0x246c3e482c70432 0x1bfc0a983a10916)) (q (w 0x265c3d287c50c02 0x184c3e588bd0572 0x1e409488eb0f82 0x12a401a813b056a) (w 0x24240478caa834f 0x72416f87c90a96 0x18fc44d82cd0592 0x325c39c80fd0282))) (q (q (w 0x1e425481a7028e 0xd43d287c50276 0x1f2c45e823b132e 0x23ac15a87c10c26) (w 0x2a7c5bf41298252 0x18042a585410c42 0xad63b28c50834f 0x187c170815d1019)) (q (w 0x5f427088070592 0x1d7c40187970306 0x20440e088090fae 0x34c50f415d8ba6) (w 0x182c475817b02ba 0x226c4958439040e 0x18fc3218c69129e 0x1c140838b290446)))) (q (q (q (w 0x1e430b87ab0fe2 0x4a425380350276 0x5f61cc839282bb 0x2bfc2a0821d06a2) (w 0x180421d8bf100c2 0x185440588eb0383 0x6fc0e48809132e 0x190c44d888f0596)) (q (w 0x1e459482e30c7e 0x1eac3f8873f1202 0x4ec0ae81470c2e 0x57609484a7006a) (w 0x151417b829f0c75 0x10ec5f887cb15fe 0x1f244cb88eb0c26 0xe841c9835106ae))) (q (q (w 0x1f1430086ff02a6 0x54e25387bf0f82 0x8cc48a87510c41 0x152c21d8bf10a8a) (w 0x1f2c4cb88eb192e 0x289c30987c906a2 0x51c39c8477137e 0x190c468888f02a6)) (q (w 0x1e43df88630c7e 0x5743e287c10f4a 0xd409d8129094e 0x143c2f340358c02) (w 0x1f7406587948253 0xb54610871a828f 0x54c576876482a7 0x754577415d9182)))))) (q (q (q (q (q (w 0x57630f815d1932 0xb1e00180050235 0x18044e881d50a7d 0x3c41f988fe85c3) (w 0x1d9465743f381ee 0xb640f6812e88ef 0x841f944e185de 0xfce0678a450532)) (q (w 0x3094005802d0c99 0x19363008007001a 0x2b6c01b8bf90bc9 0x8cc5424811961a) (w 0x12642fd48bd8c02 0xaec2e282f51022 0xc6428c85e69023 0x146c2f348ff95b6))) (q (q (w 0x147c3b289f89213 0x246e15c890d11ca 0x3da4b0c0b901e1 0x23941a689f90522) (w 0x179c2f285c30632 0xa4615c890d15b6 0x269e17b84991739 0x269c0e3829117d9)) (q (w 0xae40b9816d05ee 0x179448d8b32838f 0x243456d8bf10bce 0x6c45f6491b8572) (w 0x1124e3c5e70c9e 0x57a022c0b905ea 0x271c5f6800b000e 0x1e124ecc90d0c9e)))) (q (q (q (w 0x6c463047858eca 0x3a414a829904be 0x15240b4805d0262 0xae448689d90f0a) (w 0x6bc078405d8932 0x2dc066800d0532 0x844b0405d80ba 0x33c2a48299000e)) (q (w 0x4340b18538816f 0x243402e40cf8222 0x2044022405d8572 0x246c05b80cf00ba) (w 0x122c15c890d038e 0x2c2c0ce8bec808b 0x5b42ac8a9f177e 0x176486860102e6))) (q (q (w 0x17f42fb827705f1 0x17448d84890aae 0x24c4419405d8572 0x10640018332816f) (w 0x18ec54c40cf86ca 0x94c3a940e98c02 0x845d0841881e3 0xa6407b8be70362)) (q (w 0xae44418c170bca 0x305a086c0d30876 0x23ba098c2b1049a 0x1e0a0cec303060a) (w 0x23dc40341af8c02 0x107c0d5839d0806 0x325c2f385910e0a 0x13740e3c2bd0a36))))) (q (q (q (q (w 0x22ac4478061193e 0x19043218ca11016 0x1e459e89970c2a 0x18043cb80cb0952) (w 0x1f5c401813b01be 0x185c40787df100a 0xd7c5858bae84bf 0x45c18683130912)) (q (w 0x327c03087611236 0x3284089880b07e6 0x243c25489970c2a 0x201401a825f0572) (w 0x97e3088617101e 0xc02181c6650511 0x3e4171829d0432 0x121c45d873f11fe))) (q (q (w 0x2014300848b0912 0x137403081c681f3 0x37c30082f705ea 0x71e40287d71006) (w 0x7242dc89391011 0x3f44a483df101a 0x8f416f81c70e7e 0x22ac447867b01f2)) (q (w 0x190c31e880b1136 0x184430a863f0c82 0x1e459e899711d6 0x81a07cc7970196) (w 0x10e410c82c916b2 0x18fc321805d1136 0x3f430a81411016 0xae439f83f305c6)))) (w 0x1e44cb88eb008a 0x97c3d584a901f2 0xd409d86170fbe 0x1f3)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053941280395296874),(10,117660227911766),(12,1292591923102179357),(14,130868802688602808906743815),(15,70427603630808318149271692),(17,8781690611767021273263),(18,1049465169229701263),(19,8781690634858845749391),(22,616566986126441793164238241960),(23,9187573052623585460403),(26,1008928923755749529),(28,238050374557710),(31,35063091961364546388115530),(34,5132066190058988373586321666711705),(37,1071953480082833547),(38,1085496714558021771),(43,1040432681274515591),(46,2821383228899093974750041886240448542162493574),(48,626472924403071549562156163168),(55,76472970819354883301900448),(57,950361788171845811),(61,1292559484488859662),(62,11678122127),(63,8929066404873044705419),(72,594274089419844137426158207116),(76,1121530463808970936),(80,1103480875222524053),(81,8412728729588269785233),(85,73148203422957272563351750),(86,1139547611231649980),(91,9150639005139001606187),(100,32342160285461448380203034),(103,4665494015986939928317479913848982),(109,1121530463204548777),(110,3948017612969287565329),(116,344405802942306799791445107643028426039441),(119,596754504224666594391851450513),(120,73450656099160081095139478),(124,8265145765398205112385),(130,14942272563556993163270),(134,75263565208732508915761305),(137,76473745555579981345824914),(140,102265051635847),(142,119859250954395),(143,3383607),(145,1121530462734844057),(148,1121528813870317752),(149,75264192533135705326846096),(152,1094492919233421465),(157,1425454),(158,3948013103322144882702),(163,981902378725490711),(169,626469297145776663035477639336),(174,344407132312296784604771441700592019734696),(175,91819019944070),(176,94018043199622),(177,98416089710726),(178,124804368777350),(179,14905419600110310195234),(180,92918531571846),(181,95117554827398),(188,16242262243),(190,183632468197390),(195,10847144912192706764806),(204,71939609680754869359984774),(205,8892402629995650211985),(206,4496506894),(207,117659959230487),(210,7302553858654636807934968194465862),(211,626470506330012844074112204944),(212,163354646046384696539016463816118745096239),(215,9335137991416534663313),(224,30511668062511497754877976752795943396869663358990),(231,163425616307353245215308726278),(233,1085496717980590253),(238,71939794188743396533059756),(239,1053937981860438154),(240,76473745654671820283715801),(242,1139543211641249949),(255,130845172359183),(269,122105197422654854925770786),(270,344407132433973909554420756040684858908768),(271,819754099772031030),(272,76473745668184815504138304),(275,1080959577744613423),(276,196819561537571),(278,8781474434036165386382),(283,833263249520951440),(284,1099011913835569335),(288,136355885326525),(292,9187550532427431927977),(300,837769598330101906),(301,16913186902),(302,1089971177462849682),(304,616566986126428281817613803696),(317,9187550532425552830630),(320,14362820694),(321,1139543212648317098),(328,5132066185525405829031325292822681),(335,1071985917487882413),(337,616566986126428274670519582893),(339,136349642858551),(341,157236001628185),(343,1116992773347090489),(346,626472924476817989062301679784),(354,7505387856700126030729720984199195),(355,119857237680263),(368,8670987650767372263578),(370,1134992872366907451),(373,1103484725190959258),(382,1085492868750647441),(385,16624574905800796888285198),(388,16040878255),(389,14942313105852063088706),(392,9298280542513911234761),(403,1139536064882999453),(406,8523395679932774531207),(407,1008892084880891931),(412,481935191934722095),(421,1008923428546740368),(428,247615514129579596624601300998),(439,1630361895557636173),(440,31435871654542306642878486),(442,8966135553199758000274),(443,1089970077414260850),(444,32340979549718945017839630),(453,1067447680156934282),(463,767589927746594993310368456754),(474,837768498281513018),(483,2028466291749516060052333485178886),(490,391843957598208014),(491,8966167083895043580058),(492,8191340775807120490643),(498,1425423),(499,921139219441970303187357696050),(505,6789226065828324253831),(516,5111724360241326109880550195560603),(517,119861331779735),(526,68916963067816319242567830),(532,75264635291046463315312792),(535,1026940026482163865),(540,3481903),(543,1067478470845169864),(549,16107880534),(560,55012618834602977764950150),(561,133055739748507),(562,100954161410866409458188302),(563,190770636734478),(568,76473745654669620723523789),(569,68916963058805820916039834),(571,68916815340722098231640220),(575,1026944424931451080),(576,71939498793112749145948328),(590,1135030266232520860),(591,68916963040788673358667911),(616,130307833077937),(618,15705358563),(619,16242229475),(620,8929296118144344219787),(621,76473450497754493672431825),(622,1008905284121591904),(624,6899861494274374975636),(638,31133049948863736691679246),(646,13429788193594314162220),(656,1080992019110232232),(657,1117020816129196200),(658,74962256325246109491724454),(664,8781496958631842013354),(665,9335174031210683580598),(669,9335169527061367193780),(674,98967590600768),(676,100616656593031),(682,1085464278964977830),(687,1080994218401956012),(688,1135037413930541228),(689,76171219038350535755694252),(696,1080992568866226350),(709,76473745654671820283256985),(724,1121528813870096557),(730,8560262096448073392192),(731,8855450587357031080093),(741,9150688575525389566132),(742,1117027414004367540),(743,1135041812513849524),(744,16175128798),(772,8781690634858845749382),(780,13466420430076284846086),(781,616566986126428274668372074641),(782,14942159955973048975366),(783,9335174031210683621558),(784,1139543212648169648),(785,3449143),(786,166582118998030),(787,3514655),(788,3547451),(789,14647165183078376472610),(790,9335137998015349260457),(792,3481873),(793,3547409),(794,3449113),(795,3547417),(796,3416349),(797,626470506440711303673425535133),(798,3383583),(802,1121530462063755417),(803,3547423),(804,75263565330329698854740121),(805,14647165200672710262850),(806,41377109994088048840705673401535365222),(807,1139547611231617208),(809,126458199072832),(812,102816753819818),(814,3547439),(815,15034138710),(816,626472924476849520859380383897),(817,16644751446),(821,3547447),(822,11585037196439035723823),(823,2580783),(827,13208332681419566800943),(828,8781704123665549222057),(830,1445681871819423758),(831,3547457),(832,1080944184179867760),(833,2028448957264014187361744988487686),(834,166029410254886),(835,702641815480746012),(836,1135041812513890484),(837,15052993570294320398402),(838,626470506440747354463697330352),(841,43985431379982),(842,3514703),(846,23018553366),(848,3514711),(850,1071983720075149383),(851,2842911),(854,3514715),(857,1116991675178483832),(859,4908892835657731691631724427624587),(860,1544791853705740358),(862,1508763056686776390),(863,1616840650576674838),(867,13318846477486608433158),(868,32644945066125572801159182),(870,2974043),(873,29059407886),(874,2515296122368525333366585419956258),(875,1094498417932353582),(876,287236849347309189185243791398),(877,287236849716500806075570077743),(881,13761568335255637671942),(882,8892294512816187121750),(883,1630397080600928354),(885,12322906983029065572432),(887,12765561280206010277917),(888,1292563883072208918),(889,76171219038350535755956365),(890,16980418780),(892,5132066196709630097144900849672401),(907,810742502202212376),(908,1013428126947156118),(909,1026919682631098536),(914,824254950418882710),(921,76473487157030168680571050),(935,139104060121269),(936,626470506440747354462891770032),(937,68915671624574030218207382),(939,80273610948672),(941,963869287847886934),(942,981864992377716826),(945,837771247530205330),(946,1026919683100868776),(948,1558304301049856026),(950,8892402621749313249456),(952,1508769654561849426),(954,1135006073687965820),(955,9335151511563212128460),(956,626471413208890032881827225804),(958,1288129554825084942),(959,94018647244934),(960,1026944424931295389),(962,68915560944110687472648338),(963,133605831155925),(964,1058449279075868826),(966,1139544858761240749),(967,8892402596458196713614),(972,76473561178222231981219978),(979,79169132552207),(1008,1085498367649914929),(1042,747786514375139103323181146126),(1057,1504258906229653551),(1058,125359158403281),(1059,43985162911758),(1060,157236270161942),(1061,1139540460647669941),(1062,1094503917638443206),(1063,3579078225699868483609),(1064,3481959),(1065,69519986937908557633470598),(1066,614090803816416130059610947782),(1067,8966117539901095993546),(1068,1026940026280878283),(1069,29058351118),(1070,1094478076094898346),(1071,5132066196709925290091024949665992),(1072,133605831188693),(1073,157236270161934),(1074,11142315338119512449038),(1075,1094477525801844870),(1076,9003105606939157643476),(1077,109962371203209),(1078,999917328803635350),(1079,287236849089221411937397956634),(1080,20334198798),(1081,837771247731761298),(1082,139104596893867),(1083,31435871780642545983676430),(1084,725165861937872960),(1085,995363693812990016),(1086,1139543212648366288),(1087,76473745663680668939780273),(1088,12433555911827564068930),(1089,1121523864993988761),(1090,1139547611231568050),(1091,9335137999664885547210),(1092,851266649557827642),(1093,1121530463808848073),(1094,75264635367611505405755596),(1095,3481935),(1096,8892344075504450085024),(1097,15033630744),(1098,2951812344557387202574),(1099,10469777436),(1100,1562782060006162458),(1101,3416379),(1102,2580767),(1103,8264992611671437213754),(1104,15033909306),(1105,138553498271809),(1106,15034171482),(1107,1139536065151606984),(1108,139103590367388),(1109,3449175),(1110,2810143),(1111,396364600662245398),(1112,391843957598208026),(1113,139104597278893),(1114,1544761063621574670),(1115,2810191),(1116,76473745663674069051441309),(1117,1139536064883155144),(1118,8892389116998751461521),(1119,67707852753721205614714937),(1120,16980418748),(1121,1085497268072161425),(1122,103366643826827),(1123,1062978718233223343),(1124,18136064262251954405949466),(1125,18136064257745605194104854),(1126,1139547611231699122),(1127,1094504467595583658),(1128,3416411),(1129,2842967),(1130,2031741),(1131,76473745654665222811222200),(1132,9298280537558256320614),(1133,8892344074404938121361),(1134,1139547611231748312),(1135,2031729),(1136,2744607),(1137,157785287868430),(1138,1121523314298642585),(1139,16913465568),(1140,1139544860908757171),(1141,2031840),(1142,9187573055923462799573),(1143,40686628061198),(1144,396364600662212622),(1145,8412728729038447386824),(1146,539802914745270831757384581259),(1148,1044962120432017583),(1149,8929061886975671803965),(1150,999920078253801619),(1151,75264524628591471094071449),(1152,1008926173768187931),(1153,16309330130),(1154,216198623187353614),(1155,8892402627796627202221),(1156,1121528812863422633),(1157,614091106047893552814687125672),(1158,16711983288),(1159,842274297670213779),(1160,1085498366644265136),(1161,9298001285247925452954),(1162,1071985917487980717),(1163,94905289007684416478355482),(1164,3449203),(1165,76473745488008943632744601),(1166,2332704912893443004169322554933270),(1167,5050894460773731803735194545209366),(1168,9335124487216131694765),(1169,102816753819802),(1170,981878737481195666),(1171,1085492869623087313),(1172,2170465435547780508135207559380998),(1173,3416435),(1174,35063091988392191936053318),(1175,8781492448434943377550),(1177,9335137999664885547178),(1178,626472620216036571570293244058),(1179,61484137663793644405439341881795108962),(1180,1139544862318485724),(1181,76472970805842434749710536),(1182,1071985919098724522),(1183,8191345281055680061587),(1184,3481963),(1185,32644945066126123295170586),(1186,139104060407989),(1187,15772401839),(1188,11585073225236054728730),(1189,13355929156955450859567),(1190,3416427),(1191,3357573160184586780686),(1192,1103514963975757970),(1193,247615514018863101733507317766),(1194,35063092006408789468790858),(1195,1085497268072218825),(1196,833262149740863630),(1197,1080959577744744497),(1198,1080965627274182828),(1199,1062970470955974720),(1201,3449191),(1202,1099011915781652655),(1203,396364600662237198),(1204,8929282601297611768013),(1205,67708074128179588360618134),(1206,108207346875756003247783974),(1207,999919527894032538),(1208,614091106047893552814687387848),(1209,1026944424662982860),(1210,851282596235452572),(1211,564568668109027016408521334934),(1212,1121521666642092236),(1213,100615380688935),(1214,136351858401432),(1215,1090000867967975594),(1216,1026942225236975816),(1217,76171514204269013838266580),(1218,846774596815814714),(1219,1053905541636317248),(1220,833265998702715032),(1221,833265998635532440),(1222,75264635363109006095352008),(1223,8633918497494601515146),(1224,1094477526070509718),(1225,139104060383445),(1226,73148646126798443791212718),(1227,2064608),(1228,119311374540934),(1229,1139544861244612796),(1230,1121530462063894697),(1231,136905573990569),(1232,157236001456153),(1233,1094498968359362743),(1234,414381198463688726),(1235,139101979648157),(1236,131955959717953),(1237,34760417753075723381850138),(1238,1071983718934585510),(1239,1099011915513651410),(1240,3210003717241516040217),(1241,8634076146574324023500),(1242,252231819058135054),(1243,72846562326920966499369136),(1244,101167351906343),(1245,9187564047074940551344),(1246,1026944424662892697),(1247,1558304301117038621),(1248,623994626362167588914137374928),(1249,3948044635120968810538),(1250,26391433494550),(1251,626472923480504640305651679401),(1252,436896997308579865),(1253,9335124487216131956941),(1254,1099011914909311159),(1255,43985431347217),(1256,130304678666394),(1257,1139547611231781084),(1258,1071986469458231371),(1259,4243161012903637884942),(1261,8892402627248079167657),(1262,1035925232752582790),(1263,69521204589670402100478086),(1264,12618090917005437370455),(1265,59489727883970328455437354041996599310),(1266,9187577559523492823249),(1267,15503966383),(1268,183632468197446),(1269,8486502191785355919560),(1270,999917878962176135),(1271,1396163716999209010),(1272,8302025743848535466129),(1273,1950088878576943126),(1274,134706416558269),(1275,1121520017039089872),(1276,8486331036855090659496),(1277,16175161566),(1278,157236001693722),(1279,1067476821644869837),(1280,616567892931513989629069721816),(1281,1071986469457453099),(1282,75264524660127665212891353),(1283,34760417753075723381850126),(1284,71939609680746622754275463),(1285,9187550532427432263849),(1286,9187550532427431993513),(1287,15772475614),(1288,8781695141208057888968),(1289,1414180314800414762),(1290,1121530463808970968),(1291,75264524678133266622603473),(1292,71939757146616120445665436),(1293,9187514500331140169928),(1294,1414180314733232170),(1296,188571210792974),(1297,1085494518353567920),(1298,1612413468148555846),(1299,1558296054712582203),(1300,19193348113),(1301,1288079527045947421),(1302,5132063720829920483788770644697288),(1303,43985162944529),(1304,85217520435217),(1305,1094478076094660755),(1306,12765583798204147130397),(1307,9335151509363786260680),(1308,614091105974102072920221810888),(1309,69521536662591675915976904),(1310,8781713157805590659276),(1311,1139544312227045589),(1312,1013431975707648145),(1313,103916131229862),(1314,101167352135815),(1315,15973753051),(1316,183623811153937),(1317,1121528814205984976),(1318,1139543212648366256),(1319,5030639290387072949238621306814614),(1320,62127373238289),(1321,1288079527045734425),(1322,623997044324487282064988283088),(1323,1878060425422848074),(1324,828762948696940713),(1325,284756435538809090376894529542),(1326,9187573055923462873301),(1327,1562797455048327190),(1328,284758551638698846532672381015),(1329,1292583676697788442),(1330,7342218522535402225678),(1331,9335052420825128337562),(1332,1504261105521393734),(1333,75264635254997872939532440),(1334,968374537145409671),(1335,111834825837855774541103186),(1336,1035926881885814886),(1337,1878064824006230098),(1338,76473450493254742402875596),(1339,34760602292582301121052759),(1340,338961285294703048514827667893209276227788),(1341,626472924366164552817562976456),(1342,76473745632148873807495368),(1343,999920078252826699),(1344,6937411095498614461354096472932374),(1345,999917878961135639),(1347,1612345848116297815),(1348,1558314196654506013),(1349,1139543212648267957),(1350,9335169527061703000269),(1351,3039579),(1352,2744641),(1353,9335169527061367455961),(1354,999917878961135687),(1355,1085494518957662409),(1357,8892402629997193986217),(1358,1085498367919333575),(1359,1085498367919333552),(1360,12619077197077225750535),(1361,1058473471284658342),(1362,73146948904731627220058258),(1363,1139544311555875029),(1364,1139544311555596466),(1365,1139536614840287388),(1366,1085496717980950733),(1367,1071983720075436198),(1368,8966180598543021744346),(1369,1089975025887764626),(1370,76473487400253688167137481),(1371,76473450479736795956920521),(1372,1139543212648243401),(1373,5132051340522759500811255714250940),(1374,73148203431966121018425546),(1375,1139539910891774106),(1376,8929224050653896777929),(1377,73148535482366097423524041),(1378,599233709365916789913845137612),(1379,75264561522086766345658570),(1380,1094477526137757862),(1381,67708074123673789038526615),(1382,1414224295265525810),(1383,8191327264457543041159),(1384,1139544862318362829),(1385,73146875104243433854066857),(1386,1121521666105204940),(1387,8523395679932774801543),(1388,8781695141208057913558),(1389,1121521666105114777),(1390,76171514204269013838307544),(1391,9335174029561080512725),(1392,569521335034342743322931069128),(1393,72846451646456524242059469),(1394,9335124487215729164461),(1395,1139547610493149365),(1396,1139539913106481325),(1397,1139547609687875765),(1399,8929070911221921120426),(1400,9187518998433074962585),(1401,1121529912375042229),(1402,1085495067303846033),(1403,1139539913106366621),(1404,1121523865061089449),(1405,1121523315305275561),(1406,1121523865061040297),(1407,9335174030111171870889),(1408,1121529913046163637),(1409,76473450479742294387597524),(1410,132506655138011),(1411,8966176069101918019757),(1412,616566985868164856487181926553),(1415,16175194339),(1416,157233853972505),(1417,1067475172176052429),(1418,8117364624684741795988),(1419,8966135548799832473746),(1420,1094478076094898330),(1421,1121529911972421813),(1422,1544859473737998406),(1423,5132066197314388150353245138157755),(1424,1139544862318100653),(1425,626472924476876542457211945160),(1426,626472924476876542457144828104),(1427,73450729886136926427529384),(1428,157236270161967),(1429,13208386729564038815814),(1430,16175055023),(1431,851282596570955932),(1432,9187564044322335940742),(1435,76473745632148873740386504),(1436,8265136760399987286172),(1437,19194404878),(1438,157236001693710),(1439,1026942225639629000),(1440,9335137998015148269772),(1441,75264635367617004037603497),(1442,1094503367748329685),(1443,1288079527045980215),(1444,3039575),(1445,1666466560019677234),(1446,1139547611231781052),(1447,1121523315305160857),(1448,12618090910408166268950),(1449,12618090910408166268998),(1450,34760011924705551143452694),(1451,1080994218401956011),(1453,9335174027911947329752),(1454,8892402629995650326701),(1455,8892380107599735521449),(1456,3394610777814538313753),(1457,76473745668182069678473425),(1458,76473745596118427655340192),(1459,1139544861915709645),(1461,463918595743891473),(1462,252231819058159630),(1463,157236269916174),(1464,626472924403076050965243756749),(1465,2974031),(1466,70730351792736862870347980),(1467,76472970805842434749694106),(1468,1071983720075411495),(1469,1630433364417462314),(1470,1103514961828012178),(1471,1008921229120831632),(1472,98416425255046),(1473,1094498968963571890),(1474,1040432681274695830),(1475,188022327369750),(1476,76473561110659443088392348),(1477,13651113095330943262802),(1478,111829918476942290041921591),(1479,62127104802833),(1480,11437499272096421175334),(1481,1049460773398061206),(1482,9187577545776375971992),(1483,846779546162536602),(1484,1071953479478657070),(1485,9003020029747459407968),(1487,109412029912708484048576559),(1489,9335174031210079281335),(1490,9187564047075276095689),(1491,463919145969459214),(1492,9335151511563211866284),(1493,1540279456911474743),(1494,1504258906229702670),(1495,599229478014840648822615654546),(1496,1135028616763613340),(1497,1013432525933666450),(1498,67103352950441142543122578),(1499,1026944424327389329),(1500,9335115476167445512380),(1501,8744797145060078903469),(1502,3247018815225808371782),(1503,1121528814205984944),(1504,9335137998014611275949),(1505,1071985916615434315),(1506,1139547610761617589),(1507,8892393620597372297385),(1508,9334903784441749110928),(1509,42041886290874138732861956557236347024),(1510,72846193360510996046348500),(1511,596757225045819669482001039536),(1512,1139547610493419701),(1513,9335174027362191507637),(1514,1558304301117038618),(1515,1085463727195668523),(1516,4908912643605202259445476209877192),(1517,481935743770910742),(1518,1094503917571219657),(1519,95664424280103),(1521,139104060145757),(1522,7018260929841785696351109249458205),(1524,131955691233424),(1525,8597218688323234226386),(1526,8929061902373466046630),(1527,15828256725347812728861),(1528,1139547609419391129),(1529,34760233285634986286137366),(1530,1071984816164249742),(1531,589330189235921020824535269543),(1533,12322888965331752443921),(1534,76473745663672971553325268),(1535,614088687900872197106937569428),(1536,596759038582136557562831954065),(1537,71939831077705953421156518),(1538,1071953480082636839),(1539,8781708650907428405452),(1540,130857656164570),(1541,599232499111751435999570624679),(1542,132507124932784),(1543,1135033558256771143),(1544,61479147849322818512669790624962330630),(1545,1630361895557619754),(1546,981870491076845706),(1547,968375087236792473),(1548,15973753047),(1549,1562807901146923050),(1551,13651113095330339184727),(1553,73450729886136926427553966),(1554,124806650757288),(1555,8412557571359201657000),(1556,128658095980719),(1557,1080992019110305960),(1558,4969792058857104899106426718453906),(1559,8191345281055143190685),(1561,1932092074401251350),(1562,1085463728873414798),(1563,1094477526137757831),(1564,1139547609755197624),(1565,136903225057464),(1566,9298262511619103187123),(1567,1878064824006230066),(1568,968375087236792467),(1569,1040432681274720431),(1570,69823878640316744065187990),(1572,9187577551825501847724),(1573,1121521114201645228),(1574,1139513522210095258),(1575,75264635254996223537774744),(1579,119857236893723),(1580,1288149350664855566),(1581,287236849716500806075570118703),(1582,1292596872448065586),(1583,579421830598381365356782805006),(1584,1139547611231748280),(1585,1008926170479853643),(1586,68916815309192502525001883),(1587,3800277003555106373646),(1588,3948013091778749390865),(1589,9150674997644418801715),(1590,9150620988537844391975),(1591,1085495069049110694),(1592,10588949062300115591190),(1593,1139544311555645621),(1594,8781501455634198249638),(1595,16443506869),(1596,19193520150),(1597,19194372143),(1599,76473745636656322262540441),(1600,16711983320),(1601,100953940049925980071526414),(1602,16644964417),(1603,27808651491857247890653210),(1604,1288079525166833681),(1605,76472970648195005167239307),(1607,9335061411529963667552),(1608,8892357563211104788625),(1609,9335169524304802873450),(1610,72846562322416266622075049),(1611,626472924403031016615015817361),(1612,71335294353921087464898728),(1613,626472924403031016616223940762),(1615,626472924403031016618371539117),(1618,183623811121199),(1619,134702188167317),(1620,1080983767806246939),(1622,481935743770664974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1091260,get4 s1091260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1091260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23fa0e3c6990749 0x137424b8499057a 0x3ec44f8c9b0bfa 0x20145b781410e7e) (w 0x8f603085eb0f56 0x323c12fc9ad1771 0x60c4038b4f1496 0x190c21c820702f6)) (q (w 0x202c5f88061047a 0x180447586150876 0x1e425387f1100a 0x137211ec7970f56) (w 0x325c5f88c8f01d2 0x6bc21788eb100a 0x894111880b0e0a 0x20144cb823d0432))) (q (q (w 0x1eac09d80f9094e 0x30f460b40e98c2e 0x10ec15c86490bca 0xa640108b30847b) (w 0x220c405802181ee 0x23ac30a843b0572 0x3e4074830581a6 0x228a074c0350c2e)) (q (w 0x1894103439d8c2e 0x201c12f8a4a87bf 0x1841ef817b0306 0x185421d8bf11016) (w 0x1fc4402860111d6 0x97e3cb8079094e 0x69c5b788e10381 0xbdc0f881eb0e7e)))) (q (q (q (w 0x2fc44058aff09ba 0x202447586150876 0x1e412f82df06f2 0xc1425387f1020e) (w 0x3e4074813b006a 0x87212fc39d0c2e 0x2fc464b80610ea2 0x10bc47588050c02)) (q (w 0x864112880b035e 0x18640282230e0a 0x7041c98c631011 0x190c0f58399111e) (w 0x325c43184dd043a 0x10bc03088eb17e2 0x88c4058705035e 0xe7412f8219044a))) (q (q (w 0x129c3f8807901d2 0x4ec30b880501f2 0x3a656c8b0880c3 0x2fc2013c601004d) (w 0x312207ccbc518fe 0x154c2a88adb17e2 0x6be2dc8b4d0a66 0x1152078cb0701e1)) (q (w 0x305a0e0c45714b6 0x8f42f280f3194e 0x876069843b0572 0x1a1a112c2bd1211) (w 0x8f60058007001a 0x97e17b82f50769 0x2ee22080bb01e5 0x2c003800d0d01))))) (q (q (q (q (w 0x14fc0f581dc860b 0x2c4439439d8c02 0x16b21efc5ab0b5a 0x17f2039c5ab00e6) (w 0x3a2217c53d06fa 0x2b32074c50f0c02 0x21645dc897f05be 0x2d8c2e185e71876)) (q (w 0x18041ce842e8a73 0x18962668a10885f 0xaf411085a90a89 0x88663085b90576) (w 0x10be300842f1479 0x143c2a58b6310f9 0x199644487388c93 0x22f414f89ad16fd))) (q (q (w 0xaf45c8864d02f6 0x18041218539053a 0x2efc287861f09d6 0x57229cc54b1496) (w 0x576275864d05e2 0xa241dd8c330cd1 0x23342dc823b0b56 0x180403c89e28c9b)) (q (w 0x1a6630089208d0f 0x1a1a3a8c43b11b9 0x1a7c32e888f10a2 0xbc42a246878d46) (w 0x3e42dc81af133e 0x1bfa3b0c7c50876 0xe641d085930466 0xbc45dc43a18c02)))) (q (q (q (w 0x7242c98a9f0f4a 0x197410382090432 0x15641d083930d2e 0xd5c5f882250a8a) (w 0x180425487bf0876 0xe8603c87c10f8a 0x19dc36186471679 0x32c32687cd099e)) (q (w 0xe8425387bd0ca6 0x265c3e3818300f2 0x1f0430987cb11d6 0x1d92326c4d50f92) (w 0x19343c8478385e2 0x10be34c842e8c9b 0x41c442823b1191 0xa7416f89151302))) (q (q (w 0x6bc4e987a50a32 0x135c3b087510c9e 0x2fc457f8545085e 0x180422884a90876) (w 0x1e443e381830f8a 0x2cf20d7c54b0ef6 0x100c2568bad11c2 0x1ef432980cb0d0e)) (q (w 0x1e40d787bf094e 0x23ac4cb87910f8e 0x19343e086130f96 0x15120d7c0610ef6) (w 0xc6c423442f8d32 0x21f40d583990a0e 0x1804287815d149a 0x5ec35240f981f2)))))) (q (q (q (q (q (w 0x3a421d8b08895b 0x886287822081d3 0x14042c581ab177d 0xb62878601005a) (w 0x1b8433586290a71 0xb426682430b3a 0x3e229cc6490b66 0x2d3c21d87bd0196)) (q (w 0x1e429c87a502ba 0xb40bc864918ee 0x184c3e582210f9a 0x1e440d7899711d6) (w 0x1843bd87c10f8a 0x3e64dc83a0805b 0xd5c3de84a70f7d 0x6be22e85fc82bb))) (q (q (w 0xe76300853d073a 0x864321843910c9 0xfcc07e805d0282 0x1dec16180450e72) (w 0x45c5d740458572 0x1d5c189848906be 0x44c64f83f31236 0x12a402287a5121e)) (q (w 0x1dec3e2803500f2 0xb447582b9132e 0x1843e086130f96 0x16ac5928868808b) (w 0x193c2dc84490882 0xae44cb87c5008a 0x184c3e5802d11d6 0x135403087c90f82)))) (q (q (q (w 0x129c06980f8808b 0x265c3bd87c9008a 0x1f2c01688eb0572 0x11603087c10c26) (w 0xe744e581d51235 0x180433084d71266 0x220a02ec54b0572 0xae421d80d30042)) (q (w 0x11402e84a88043 0x1f2c01089970f8a 0x23ac03087c10c26 0x2872010c035005a) (w 0x269c05f40458392 0x2fc40798c45121e 0x10ec069810d0632 0x17647282b915e2))) (q (q (w 0x1f2c110817901d1 0x1843e089970c26 0x17410e40bf8042 0xa44304405d821a) (w 0x15c30089cb141a 0x9ac2fe40e98572 0x2b9448d85450aa2 0xa4c28b8b8106c2)) (q (w 0x15c30085070532 0x1f1447288bb0572 0x2b9c572854481f3 0x63c14884f906ba) (w 0x180445d80e901f2 0x23943e2805d0662 0x265c25482b900ae 0xb4010805d017e))))) (q (q (q (q (w 0x8601a80610f8a 0x23aa016c5571495 0x306c51340218042 0xe435740358392) (w 0xd5c07f8a508073 0x1d94006837480af 0x1ec4644870a80bb 0x2fe3b2837480c3)) (q (w 0x3a613582770b59 0x3e623b84a70eb5 0x57a086c00d0f09 0xa541498a45019a) (w 0x18603087f8819b 0x2fe0068c25017d 0x3400580070eb9 0x87640c83048227))) (q (q (w 0x2dba089c7f50225 0x1c0a110c74d00f2 0x290c5f6429180da 0xd763538bd4860b) (w 0x1d9446643618282 0xe763c3886886eb 0x7762b2854b03b9 0x59202dc05b026d)) (q (w 0x20ea1d0c0d501ae 0x72441a43f38c0a 0x1e345d444418f72 0x11762a98be28893) (w 0x13e64fc8c0b17d9 0x81229cc4cf126d 0x1d0411e458b90e2 0x19260368710847b)))) (q (q (q (w 0xe2a326c06d0e1d 0x9e4050438b83f6 0x89e0fe82268143 0x276a1ebc4e507ad) (w 0xbcc12f46618ace 0x1a1e18a8ae284bf 0x242a011c56f0045 0x12343bc46a5981a)) (q (w 0xc261848bf68e07 0x326a130c30f04c1 0xadc4e3470b82ea 0x54e27381528e83) (w 0xa8a26fc4df0da9 0x5d430d42a382ea 0x18ee0ba863a8c37 0x1d0236ac5bf0e05))) (q (q (w 0x8cc30d470382de 0x18ee17b863a8c37 0x1c6a1a5c30f0695 0x1f84044474183de) (w 0x3f45174087810e 0x1d340348b6e8113 0x28a3a8c7131002 0x216455e475d88ea)) (q (w 0xc843fb4761898e 0x1f4a3bcc40316a2 0x15bc2924785970e 0x1ac4b345258326) (w 0x1fbc3898731181e 0x4f607f813c8f1b 0x13e23e9c2d108dd 0x2b4a3f0cbed0356))))))) (q (q (q (q (q (q (w 0x229c2fe480f82de 0x211e52c89f89023 0x13d2022c23b0089 0xeec18d85a112f6) (w 0x1c6a42cc4170836 0x954620487183a2 0xf6606a83d89107 0x214e12988531321)) (q (w 0x31940c489591591 0xbb417881170092 0x94c0eb885d05ba 0xb5c128816083af) (w 0x122c236425185b2 0x1f243b487be913f 0x100c19088288ed3 0x28b418c48a396a2))) (q (q (w 0x2326596813a917b 0x77247bc9fb0f91 0x1f220eec28303d6 0x17d434645398a72) (w 0x23a613788e88d1b 0x14e63e385390f99 0x1f32443c565110d 0x1f243e387a5173e)) (q (w 0x1f242678c1291ff 0x21c2484c7cd0f7e 0x85610a82170366 0x95612a83db0b61) (w 0x1ade00481170d6d 0x2c08882f700b5 0x2b9c57c814f017a 0xdfc55e405b8012)))) (q (q (q (w 0x139c2c740bd8626 0xa3c2f3487189ca 0xd7c08b846e9217 0xd7e267892c822f) (w 0x14f2487c3ed0829 0x2ec248dc37d070e 0x24860a480eb0c9e 0x16541a781b50075)) (q (w 0x2d605a80e28077 0x17944cf898b0b59 0x5c415f890c9263 0x143c56c490d82ee) (w 0x1ecc30387b89267 0x23b41e78a1a92b3 0x2e5405643cf8866 0x27942ff48ed8b72))) (q (q (w 0x25ee55982dc92c3 0x1e424bfc8190631 0x18341f942a7854e 0xd8e1be836287e7) (w 0x1e42306cc030b25 0x271e03c87c718ce 0x181630286071071 0x1a9c4e5c10708a9)) (q (w 0x146446a49d99092 0x130443889c10f02 0x1ac2338bd493b7 0x2054383810706ae) (w 0xe6449383b30fea 0x3041dd89d888cf 0x2e4c40084150e0f 0x27044ed87810682))))) (q (q (q (q (w 0x11d423384c910e2 0x318c5b04871891e 0x27063cb88090e46 0x276e09d82310dfd) (w 0x278e1ab8107190d 0x128244ac06d1129 0x2ac4269838710c2 0x23240e489e293f3)) (q (w 0x1f2439c82e713c7 0x283623a84a50c16 0x1e448b889d18b1 0x1fe439e88c918ae) (w 0x278a44ec4a5141a 0x11d441a84a505ca 0x27ec44e88010fa2 0x1a9c51342e5894a))) (q (q (w 0x1f2244ec35710c6 0x227603c889d0c16 0x227448bc60b0f7d 0x1c4c111894e913b) (w 0x227440087d10882 0x132409d814b00f2 0x11d443884670ad2 0x88e24784a50586)) (q (w 0x88a220c4e3180d 0x88e17284a513f6 0xb9611a82330225 0x265a233c3810ed9) (w 0xe1c51c42238446 0xa7c233476d8702 0x146c57c487186fa 0x2a60548762913b)))) (q (q (q (w 0x263202ac07d00a9 0x182c3e5407d9902 0x253e11186078c0e 0x26361c08389003d) (w 0x278e2f084f70b55 0x133431480450b59 0xd5c5ea80350d5e 0x278c20a4035820e)) (q (w 0x278e2b784fe808b 0x283641d86150fa1 0x2102111c94f0446 0x10cc46a494f87e6) (w 0x4ea50ec9970446 0x18443e84a1f928e 0x88c21988419082 0x17e2111c997143a))) (q (q (w 0x30024bac59712ea 0x5342644a1d8ad2 0xb8c0644a2d875e 0x1d2c41980b70202) (w 0x1efa05bc2c30c22 0x1f2a064c7ff0c22 0x2faa46fc8df190a 0x1f22383cb930e0e)) (q (w 0x4ec05b8b2906ba 0xcae195849e86bb 0x237c0838b2d06b9 0x88c23a84950192) (w 0x19d43568a3486bb 0x321a24fc2cb0776 0x318c0e4810105c6 0x23aa51cc8090e7e)))))) (q (q (q (q (q (w 0x31d42fc435d86ba 0xa6c2d28bbb10ea 0x1c940c98525184a 0x1804010813101a6) (w 0x1bc409f4131894a 0x18041188a9e8a4b 0x296625288ea8e4b 0x1444383435d86ba)) (q (w 0x22a42468b03114e 0xb0c23a88eb11be 0x2a7a383c35d0446 0x23aa52dc54b0aca) (w 0x88c3838a85892a 0xe1c553849a8e0f 0x1c1a54ccab109a6 0x18543fd470794b2))) (q (q (w 0x1fc425289fb14b3 0xd761ae87070f7e 0x2ce2383c5651179 0x12ac4754ab3861a) (w 0x35c567435d86ba 0x16b41468930959b 0x2e4c26a8b651242 0x193c4538515068e)) (q (w 0x2b3e2dc85e11902 0x279c4c6805502d5 0xe240a882bf15ae 0x3044ec88a480ab) (w 0x21cc46684f70836 0x7c443a80550572 0x126c5c4827105f2 0x1141dd83db07d6)))) (q (q (q (w 0x17843278363133e 0x2b3c08e84750b72 0x156161822306ba 0x2cb409d807918bd) (w 0x16b45c4823b05be 0x15426a807d154e 0xd745678ab30b72 0xf6c3b140558446)) (q (w 0x2e4c26a8beb0b5a 0xb0c02a83270a2a 0x16e42f08c810c9e 0x1efa02ac22306ba) (w 0x3044ec811d94b2 0x11d445385191726 0xd8e2dc85e11902 0x260413885651431))) (q (q (w 0xd8c5598b8900fa 0x283c64085b90586 0xd8e1f583bb0c9e 0x13de3e086151015) (w 0x1d8e30986170f95 0x3043b189d90fe1 0x125419385191726 0x283c5f583bb06c6)) (q (w 0x1784640847500aa 0x156111835d0b72 0x2a620880a91109 0x143c1b1c76309ed) (w 0x13de25285b90bc2 0x9a43b281f108cd 0x2a9c2d6849b1712 0x2acc27b84d500fa))))) (q (q (q (q (w 0x16e44cf8c810c9e 0x1fc227bc4a50c02 0x4ec3b18809006a 0xbdc43a84490422) (w 0xf7c14582690eca 0x146428a84d50b5a 0xb0c23a84f7064e 0x1784327899f1902)) (q (w 0x1804111835d0b72 0x33a01ac055094a 0x326448a837d1302 0x1f42a58b4d0e9e) (w 0x32043278ab31532 0x129430085b9133e 0xc9c28c8362819f 0x12940548035019e))) (q (q (w 0x193c64085e100aa 0x88c161835d0b72 0x1840e482cc806b 0x115435786470c52) (w 0x270a02ac2c3020e 0xa40cc40618392 0x134c1948aaf0836 0x2adc18c40298ad6)) (q (w 0x152c2b284411576 0x33e08382c88153 0x1f020ccc431114d 0x66447542cd9472) (w 0x88c01a82c31152 0x1f22194c223150a 0x101c4f3435d8c2e 0x8ec46685af09aa)))) (q (q (q (w 0x724314813b0592 0x4045ea8c870d5e 0x10cc404873f18c6 0x25c02a43df8b72) (w 0x4ec14c886b02a2 0x9642ef81f1165a 0x102c1ed897505f2 0x16ac11d826b0776)) (q (w 0x11d452584d5119a 0x2e2421b843b0586 0xe1c1c082230b72 0x10cc1f7849b0712) (w 0xf7c3b180350652 0x16e41f78b8905be 0x88c01a83290866 0x292c3b1405588ea))) (q (q (w 0x15420385ab09aa 0xf7c24d83870702 0x16e41f78b8905be 0x88c01a83290866) (w 0x10cc452405588ea 0x229212cc0350652 0xd4194843300aa 0x201430b87c480ab)) (q (w 0x154218c32707bf 0xca421b84330446 0x2fbc33a4055806a 0x6fc13582cb0b5e) (w 0x146c2a0891509ba 0xb7c2dc887d0aca 0x1cfc3e089a90202 0x101c4fd44f78866)))))))) (q (q (q (q (q (q (q (w 0x2454612826b0b5e 0x21f42b2851b0a7a 0x96427b87630b72 0x126c1c0838706fa) (w 0x1542dc83ef1712 0xca421984750446 0x10cc21b8431006a 0x15611180350652)) (q (w 0x372111c8d51081 0x1ec439b86fd01fe 0x20d400c822081bb 0x25cc57040198e9a) (w 0x159460484a50eda 0x12941f58a3a8443 0xe601c8a8884b3 0x20d2194c605129d))) (q (q (w 0x2c42218c74d137e 0x1cbc3a587a101fe 0xd5c036839689ef 0xe2302c7c90dfe) (w 0x64305873900f2 0x245c40040398776 0x2cb436b80390edb 0x295450d84a508ea)) (q (w 0x10cc64083cf124e 0xe6111849d1762 0x1bfc1ab83a31129 0x210611387c90f96) (w 0x62435c0570dfd 0x11d44f386d70c0e 0x127401c84a51762 0x242c23048958eda)))) (q (q (q (w 0x7c40b6820f0a42 0x13c20d82d505f6 0xb1c08d83330092 0x10cc25289591226) (w 0x169c2de84a50ae2 0x286c1ed843300fa 0x88c5d88055112a 0x162a01cc039093a)) (q (w 0x12639c807901fe 0x127425289fb0071 0x76c08d8912841f 0x1e9430587b885f7) (w 0x150c02a82fb08c3 0x1f42de85a70b46 0x26042508387041e 0x27e450d825907b6))) (q (q (w 0x88c2198c810072 0x2cb201ccbb1093a 0x159c60c420f894a 0x1542304259932e) (w 0x1186433898e85f7 0x105c20d83bb14c9 0x65c06b8990893b 0x13c08581608a43)) (q (w 0xb5a085c85d1632 0x52458c8a33185a 0x224420485e1025a 0x32043c089270a32) (w 0x265c25284930866 0x218401c822305f6 0x2642096c25909aa 0x58611c818f0822))))) (q (q (q (q (w 0x62e2b7818b04f5 0xa4a124c56f0491 0x63e1298c4b031e 0x1e9412cc6150f65) (w 0xa4e3038a0c84f7 0x12944a3412d825a 0xdf446342fb825a 0x27ec0964409870e)) (q (w 0x27aa194c329094a 0x239a208c3eb07de 0xfd411c43298652 0x153c11b449387d6) (w 0x2e9413085e70296 0x159449385191122 0x32043c082931902 0xbec252848f0866))) (q (q (w 0x265c01c812d0652 0x2c6c4cf8c4e8073 0x21c2096c3eb07ea 0x18443db42378aca) (w 0xca603586fc85f7 0x96217dc2fb0f49 0xbec2dc85e10a32 0x1eb40cc88a70f4a)) (q (w 0x228412cc0550072 0x183c3db43f580aa 0x96602a82590f56 0x31e2014cbdd0051) (w 0x1e41b0448f8de2 0x32b43e445a381fe 0x32b4419460f8e72 0x1e430786110e96)))) (q (q (q (w 0x11d4107813b0192 0x1e843088790841f 0x23ac10788de8de3 0x279c0148318841f) (w 0x2a9c252849109ce 0xe42698a991562 0x2c0c28e8c248053 0x28f422082ed05e2)) (q (w 0x152c2b282210152 0xe42468491094a 0x886061848e8153 0xa41fa80a911bd) (w 0xe454288eb041e 0x83e32386d08153 0x126a110c1830441 0x1d3a37ecaa71236))) (q (q (w 0x2b3a3d6cc730a6e 0x6cc43f48678866 0x202c02b870490e3 0x1d8c3f8873f1012) (w 0x7c0dc8c6090ff 0x544438887f012e 0xe041c4843b0eca 0x126c03e82f1062a)) (q (w 0x25945538b011712 0x2cb44f3860309aa 0x219c55985b907ea 0x4b200fc0390152) (w 0x2f1c630412d87de 0x135446687650a36 0x25c43f48719496 0x145c630895d0372)))))) (q (q (q (q (q (w 0x185c647415182a2 0x6e617882ed0a8a 0x21c40dc81510ae1 0xbb417883810712) (w 0x4b45c4849b0bea 0x219c2dc83f5121a 0x7e00f80390152 0x104446687831711)) (q (w 0x2a42dc83f509aa 0xdd20dccab30072 0xfac5c482f1184a 0x267c15d81b9008a) (w 0x7c21d8c810c9e 0x2a42dc83f510ce 0x62c0a8401f8072 0x101c20685ab09aa))) (q (q (w 0xe2407c8871133e 0x17d417682f10702 0xfec0968b890936 0x1162528aab0b72) (w 0x7445a681f50a61 0x844cf847705e2 0x2aac022843b17e2 0xfd400f8601094a)) (q (w 0x7e01c80a90b72 0x36429b82c705b5 0x2d944908b95169a 0xd1c5c983db005e) (w 0x10cc45385e117d6 0x138c01485b907ea 0xe4054801f0a66 0x1164d487c0805f)))) (q (q (q (w 0x3662b2851b0b1d 0x267c06c87630089 0xbb41788381184a 0x10445c4849b0bea) (w 0x16e41fa802f1566 0x2a400f85330052 0x101c442402f8072 0x150407c82cf133e)) (q (w 0x17d417682f106fa 0x16e41fd8b890936 0x2c82022c4a50c02 0x267c03e847705e2) (w 0x1141f583ef1636 0x138c01784a51566 0xfd400f80290a66 0x7e01c80a90b72))) (q (q (w 0x3ac0b1810f025d 0xa65c9832b01ce 0xa430085310041 0x7ec466893104ae) (w 0x2ea42248b5709aa 0x178428a85191172 0x16e417988c115aa 0x14dc32c8c248053)) (q (w 0x267401485330aa6 0x16e424c84951172 0x2c7c17988c1064e 0x7c24c8497092a) (w 0x7e01c83f50152 0x2c6442e8acd0efd 0x13a412088a70332 0x237a014c255139a))))) (q (q (q (q (w 0x180c01c8029161e 0x2172014c259003e 0x27341208b19124a 0x13c42e402f84aa) (w 0xa447540459632 0x310c3a780f88053 0x220c0b5404f8456 0x212c07c8c8b0582)) (q (w 0x1484289804f0042 0xfec23388bd0b1e 0x1294300849304a6 0x2152027c3870702) (w 0x75c4c884130742 0x582054c6010326 0x94c4628c8b0be6 0x43e1298a4e81cf))) (q (q (w 0x118408780d50235 0x4c4054884b01ce 0xe1c5598aab0a42 0x2a624984a50936) (w 0x13c05484d5005d 0x12945558ab30936 0x96424980390052 0x84195402f803e)) (q (w 0x30dc18c81df12fa 0x2174460804514da 0x126424a82f30216 0x9641298493005e) (w 0x2c1a017c01f0072 0x634429404f85e2 0x76c07c83a11322 0xdf420485411096)))) (q (q (q (w 0x1bf454c849b070e 0x13c24983fb1556 0x12943008039003e 0x6343d682c08153) (w 0x35c61b899101e2 0xbcc220810b10ba 0xa430080a90932 0x7c01c802f04b2)) (q (w 0xbc40c78c248053 0x14840b2804505da 0x16e411c83db1746 0x193c2058294805f) (w 0xbc26a804f1896 0x16e45d182530472 0xe400f802907ea 0x27ac2088bd8803f))) (q (q (w 0x2dc44bc4029803e 0x20fc30587cc805f 0x17140d98376808b 0x14640fa85e10bce) (w 0x206c2218261174a 0x17ec1388376809f 0xc642e1899f0bca 0x2a640d85570ab2)) (q (w 0x146c0f8827706ed 0x163c2c985fd0bee 0x35640d88a70152 0x352073c0c5115d) (w 0x206c02788a7005e 0x35623f8028809f 0x17da027c04f0089 0x4ea054c5c30152))))))) (q (q (q (q (q (q (w 0x84c09d40f1842a 0x17da07cc06500da 0xeb445385c313ca 0x13c40d8927087a) (w 0xeb40374045808a 0x13e3008b6509b6 0x1ed447d810106f1 0x137c294410b8e92)) (q (w 0xba4276817f0736 0xc0410383970726 0x19fc32e888f1282 0x3ec5ea86af0d56) (w 0x1c3c326810b05b2 0xddc0f181e90466 0x17bc2cb82190366 0xd5c14e827313ea))) (q (q (w 0x1ff43a488d70bc2 0x125425f84c10a32 0x15cc23a88a70906 0x159441886010ed6) (w 0x15a43c585671052 0x1f34305883f009e 0x259a027c81b008a 0xc841bb82350c9a)) (q (w 0x111c3f581f10e5a 0x27dc5e985fd083e 0x16142c1857f0986 0x1e2c2b388290c02) (w 0x1f34305883f0ad2 0x165a085c04f008a 0x43e4938bcf03c2 0x2a6187843d0151)))) (q (q (q (w 0x2f34087847112f1 0x20fc027810b0152 0x11430087cd0c16 0x1bd459140459036) (w 0x312c0d9898a809f 0x135428780990b2a 0x2a6587855b0a9a 0x60c06389f30d85)) (q (w 0x1ef43c887c709de 0xdc2085c6530e3a 0x1e8c41680c7054a 0x182c3f78731181e) (w 0x259c38e410b8216 0x1e43c6860b0ca6 0x1b5c0858b270502 0x107c6128c910456))) (q (q (w 0x110c02784470866 0x1afa08dc4cd0476 0x1e443e384ef018e 0x1e32096c6530e3a) (w 0x4ec118812d0c16 0x93c12680150216 0x111c219841f0236 0x133411d8443009e)) (q (w 0x163c285851b0bbe 0x2c3c05485931496 0x16bc2d5892712f2 0xffa00ac4471206) (w 0x303c41680a98d72 0x194c05487c68217 0x142c12d810b0c16 0x10cc20f84d5140a))))) (q (q (q (q (w 0x1db2054c4e3099a 0x25042948357160a 0x46e06384010d3e 0x4b638e87c90f22) (w 0x20d4398811b0f45 0x96c08dc12d0c16 0x134c2a3855b1896 0x25e40548a4b0132)) (q (w 0x107c26684e3124e 0x110c02784470866 0x24ca054c0150776 0x21a2096c4330ace) (w 0x4c621980a9148e 0x5463d1860b0f21 0x58638e860b0e61 0x58e416860b0f8d))) (q (q (w 0x1a8c0b2c6470555 0x303c0bfc3ff02d7 0x1c720c6c60b0e62 0x96c0c6865302fe) (w 0x4b409885690dae 0x107c00a83bb0152 0x110c02784470866 0x2a62718926802b)) (q (w 0x4c6411860b0f89 0x1e943b683570d91 0x8bc36b80790f92 0x17442518ad9184a) (w 0x158c10c85bd0866 0x163c2a38443009e 0x542ec84e9124e 0xa5c3d1417f8ace)))) (q (q (q (w 0x22ac20180c1018e 0x169418d852b0d96 0x140428381c9099a 0x1dd411781ab0dae) (w 0x96c41a87310f72 0x10cc20f817f0c16 0x158c2ee85bd088e 0x163c2a38443009e)) (q (w 0x542ec84e9124e 0x26c494417f8ace 0x14ac1328031031b 0xc0407280e3050a) (w 0x19fc31b866b1282 0xa9420186a30d3e 0x133418d8151018e 0x14042838ac90e26))) (q (q (w 0x8bc0d582350dae 0x20d439887750342 0x182c12d87db1042 0x63e2b385630432) (w 0xa1401882670319 0x46a071c0e501c6 0xcc30e830b0782 0x80404340318062)) (q (w 0x2cc04d80590512 0x19c0c0801c8067 0xc407080331252 0xa8431581670c5e) (w 0x19ac31b863301c6 0x14ac0e181cb0d46 0x31c201869f1282 0x159c493858f0a8e)))))) (q (q (q (q (q (w 0x1bfc266831b0f22 0x1d543dd871d0f92 0x141c564825b0f86 0x6ac11a86d70a02) (w 0x762b381a1045e 0x63c00e8c250259 0x163c1b5854702fe 0x10cc20f892712f2)) (q (w 0x17742de84e9088e 0x13c00a85d90ac6 0x25e448385670886 0x17642748567124e) (w 0x22d4201401d802a 0x259a018c0c70306 0x1c7432986ff00da 0x8bc11a86d704b6))) (q (q (w 0x8d43c640338a8a 0x156c019860b0eea 0x249c4bc89b70b1e 0x111c2218433083e) (w 0x2194337866c8067 0x19e03c896680b3 0x194c0334087981e 0x96c0b080870c16)) (q (w 0x7401985690dae 0x13c2238433083e 0x17642de84e90886 0x13a42ec8a05002a) (w 0x16f402e4015802a 0x3204493401d90d2 0x13a04dc0150067 0x2fa059c5b91116)))) (q (q (q (w 0x17842f385bd0366 0x9845d2851903ea 0x309400e40e19902 0x179c2c781b30ab6) (w 0x128c0708319179e 0x32044fb84c30c02 0x1e443b815081c7 0x864115813b108e)) (q (w 0x133461285a50546 0x46e0b185bd0c02 0x30463c88e11085 0x27745d98b170532) (w 0x144001800905b2 0x4ec1c6835106d2 0x7c411581f3127a 0x742ad82a303d2))) (q (q (w 0x143c2ed81630236 0x16f4071850b0a36 0x38418c80b304b6 0x27dc26186010946) (w 0xe00a8c810136 0x38e19086bd072d 0x16bc0cf83bb0809 0x46e62582690576)) (q (w 0x1e4071412d9932 0x8ac14f813b06a2 0x13bc36086a1025a 0x13542a685930642) (w 0x21a40b1850b099a 0x28542f0899f0bca 0x320407083190006 0x96c26184a30c02))))) (q (q (q (q (w 0x54059809b13ee 0x4b402683e48007 0xd4429a836501c6 0x133427786c10d42) (w 0xa7c2c940158642 0x46c612404d8a9e 0x1b043508015009a 0x180426684d509de)) (q (w 0xae40b040158642 0x13606580c502a2 0x8ac49781d30c19 0x19407d813b02f6) (w 0x50c09f8c7909e6 0x1a8c34f864710a2 0xeec3b2804d080a 0x542d685ab04d2))) (q (q (w 0x180412d81630642 0x156413882b48137 0x128c04d89d3015a 0x297418983170986) (w 0x17942f0850b133e 0xc3c21e83cf0b76 0x2124194409b8006 0x1604301411b8286)) (q (w 0x10f42dd809b0bc2 0x46a0b3c0450006 0x133427786c30c8e 0x16ec2f0850b0b56) (w 0x1e40bd8b988237 0x21445d684f300ca 0x5fe1908399111e 0x8ec11c89ef02a1)))) (q (q (q (w 0x10141dd85af0236 0x1340bf86670d3e 0xc840b384a30eda 0x16344e9825b02c6) (w 0x26c1d989e50b02 0x1794285829d079e 0x16ec52e843d0bc2 0xe0228003061e)) (q (w 0x21842dd80150bc9 0x8dc09640158942 0xc4c2f2886909aa 0x26fc39c411b870e) (w 0x4b6218860b0f92 0x14f461285bd0235 0xe1c1be823701b2 0x16ec4cf411b8c02))) (q (q (w 0x1d4200ac4a1002a 0x223c09d86050c16 0x1aac30d822b0c8e 0x1354096801d0d5e) (w 0x58c190876d0262 0x2c7408d401d84b6 0x163c28d801d0a7a 0xc4c1c3837d08ce)) (q (w 0x18040988475002a 0x5612d81630642 0x17842c785bb087d 0x142c2878014803b) (w 0x12c40708781003a 0x180425284a30966 0x560988003008a 0x26242cb401d8c06))))))))) (q (q (q (q (q (q (q (q (w 0x1e94173866c8237 0x4b63e887c90e72 0x6403c860b0c1d 0x742b285690276) (w 0x4c43c0876d08ea 0x182c41a401d8006 0xe5c302835702cf 0xaac03c8643111e)) (q (w 0x15a40b1813b0642 0x58407085650ace 0x745d8814b0292 0x5400180450992) (w 0x6200ec25b0eda 0x6609d876d0c16 0x17657a823500b9 0x211c611823b0259))) (q (q (w 0xc434b81510c52 0x6402e87a70c0a 0x17642ee85970432 0x21a409d83210b7a) (w 0x4c42b28b0f0ad2 0x58c20f825b0eda 0x111c0b086031496 0x5421e84430f02)) (q (w 0x25e41c3804508ea 0x660018131003a 0x6200ec101190d 0x6602280030072) (w 0x2d1201cc9631449 0x644938a5d13f6 0x540988003008a 0xe9441088808033)))) (q (q (q (w 0x20c305842106da 0x100c3c28397072a 0x223c0b0814f025a 0x190c15c889b1156) (w 0x31e40a8863f0c82 0x96c026832107aa 0xa7411d85a7082e 0x22b4202405d80f2)) (q (w 0xc840bfcc79025b 0x2e0c1dd825b009a 0x58c09d805d0b62 0x17444fd8b0f0ad2) (w 0x1dd202ec5730c06 0x6cc0fa85450c16 0xeb40988261174a 0xf5420b87ee8303))) (q (q (w 0xb540a8823b0b4e 0x1d040fc818d90ba 0x6320c7c7750262 0x63c2cb81f103d2) (w 0x15842cb418d8eea 0x1ef20c7c16d0366 0x169c0a883d5082e 0x54616a885d0476)) (q (w 0x5420dcc1f103d2 0x6e42cb874103f2 0x1740c6860b0a8a 0xa742f085bd0262) (w 0xc84202405d8bce 0x2e0c1dd825b02a3 0x190414688ab0b62 0x3040758143057e))))) (q (q (q (q (w 0x16f42f3807900ba 0x58c09d818f0bc2 0x159458785670ad2 0x17842f385bd0302) (w 0x110c1d685191122 0x64242847f066e 0x1142558131002a 0x25e407040158006)) (q (w 0x138c58780a9114e 0x1234248848310d2 0x146445340198b72 0x10cc640805d8bc2) (w 0x1e6a00cc5b90032 0x52054c7e507aa 0x6602280030032 0x2f34261831314f1))) (q (q (w 0x38625185651902 0x23c20c0ca210805 0x90c054418d8642 0x28f20c7c79b0f5e) (w 0x17920dcc3a70b0e 0x320c3f341d38972 0x2a243a141d786ae 0x7861e28c0f0642)) (q (w 0x18fa100c06b0285 0x191c100421594e6 0xafc0d989b68483 0xb2126c2730b86) (w 0x15a43c7402d874e 0x1ee03d8142849f 0x159c4dd406980d2 0x9562ac8b5c84a7)))) (q (q (q (w 0x94a12bc5c31429 0x115a12cca4b03ea 0x26f4265426586b2 0x7c40d74267829a) (w 0x6be3008553053e 0xe5a142c0c1115d 0x23e4329428980d6 0x2a3c22c42978636)) (q (w 0x278215ac5a10547 0x1422167cbad116e 0xb6e18d86530326 0x12cc46180630121) (w 0x12544538491096a 0x12442fe40638f8a 0x2462518601147a 0x21e40e982a707a9))) (q (q (w 0x1f1c55787810266 0x2a94136817b0306 0xb4c5be825d0606 0x12ac30087c50476) (w 0x32c0df813b00f2 0x4ce25287bd0f22 0x82418d8b790ca5 0x190c4558439080a)) (q (w 0xb5c07d81450c82 0x18043c880cb0266 0x1f3425287bd078a 0x4ec03c84a30f7e) (w 0x65c5044133837e 0x4b40a241d38c02 0x14ec35283f284bb 0xac40f781e90f9e)))))) (q (q (q (q (q (w 0x1c740d687530572 0x97406080c50536 0x29140e980fb0ca6 0xf1430087c505ae) (w 0x1efc3e684a50f7a 0x11d44e141d38946 0x7b43e48135099e 0x5242a4854503aa)) (q (w 0x1efc25287bd078a 0x5fa0f7c1bf0946 0x194c0f7871d018a 0x12943de83c50f8e) (w 0xb4c3e684a30f7e 0x4ec03c81d30496 0x21020bfc0050266 0x12ec0a582c104a6))) (q (q (w 0x7b40f4813510f2 0xa640dd854503aa 0x2abc280802b0f02 0x92c0bf81970a12) (w 0x1f1409981d305a6 0x1efc25580050c02 0x6fc09d80790946 0xae449a82228267)) (q (w 0xa6406281bb0e3a 0x140418d802b04ba 0x180412581970a12 0xc0a015c3c505ae) (w 0x1e44065825d095a 0x4cc39c80ff0056 0x6fc16b823b0c02 0x12943de83c505b2)))) (q (q (q (w 0x1e425187bf0f9a 0x4a4111402b8276 0x2eac2fc841f0526 0xb5c3c88aa516fa) (w 0x1f3425287bd078a 0x51209ac4a30f7e 0x194438e8105018a 0x9f461381870a92)) (q (w 0x82410281a3026a 0x1b7c32e86470d42 0x14dc2d081d50dc2 0x1e401584cd02f2) (w 0x1eec3aa87c50276 0x6fc16b823b09d6 0xf14008800505b2 0x128c3df84a50f7a))) (q (q (w 0x17b43e8402b8f9a 0x11d44a085fb0a5a 0x32c2028b550d3e 0x1514613826f0f22) (w 0x9c1ab8bf50636 0x1f240bc85010a12 0xac0ec819503a2 0x128c3de87bf078a)) (q (w 0x18043e687c5094a 0x9e16c81bf05ae 0xae3b1809911d5 0x1f1c2c884cf16f5) (w 0x5e40ef8249045e 0x6fc30087cd0f92 0x296c40841058a36 0x18c2fe41358a96))))) (q (q (q (q (w 0x9c28480810a6e 0x2eb41ca87c70636 0x4d43e582270af2 0x12943de86010f8a) (w 0x1e416c81db03aa 0x9e10c87890276 0x16442c984d70371 0x18e2518601177e)) (q (w 0x18243c881830f8d 0x18c29b813304a2 0xa4c1118a890e72 0x8640bd80270fa2) (w 0x4ec03c82050412 0x195c300878903b6 0xb640df86a90d22 0x1f3425187bf078a))) (q (q (w 0x257a013c4a50f7a 0x114c2a384750bda 0x9c3e483570a5a 0x128c3de87bf078a) (w 0x1aa436587cd094a 0x13e2013c2d9037e 0x146c2ed85450456 0x18042c98a4b0b1e)) (q (w 0x1e9c43240818b8a 0x8642a2822b0276 0x2ee44228a9f113a 0x1f14300808105fa) (w 0x17142fe87c10ec6 0x23ac4cb85f90b86 0x8ac01041338f4a 0x30ec0d98545057e)))) (q (q (q (w 0x1f143008bb9153e 0x137a09ac5f90b8a 0x51638e82a10552 0x4ec01081a911fe) (w 0x8dc0f1822b0f92 0x146c18c854506d6 0x292c2c78ba50f8e 0x18043c881350b26)) (q (w 0x1f0c3e285eb0ba6 0x184c3e687bb0eaa 0x17142fe87c10ec6 0x23ac4cb85f90b86) (w 0x2fec3de417f8f4a 0x196c4848695094e 0x13fc09981c90f8e 0xcf43d281790f92))) (q (q (w 0x170c1a382fd0dfe 0x22742a2822b0276 0x2a7c2e285fd108a 0x17e40bf80811772) (w 0x1d8c3e2899711d6 0x1ef20c3c6010f82 0xa3c1dd83c50832 0x1efc1a88507007e)) (q (w 0x6bc14f84cd09ae 0x15140f481870506 0x2a7c1a38c3b113a 0x2045dc833d108a) (w 0x1f343e2860102fe 0x17142d987c10ec6 0x17f423a88eb0bf2 0x1e9c1c9417f932e))))))) (q (q (q (q (q (q (w 0x8ac14f813b06a2 0x227409985450f92 0x211432e8695153e 0x1b3c1cc82fd1772) (w 0x18040bf80810da2 0x2d343e087630f8a 0x17e42e185c50bfa 0xd92040c8eb132e)) (q (w 0x1a640d7829f09b2 0x2a7c44e8545157e 0x18045dc8381108a 0x17142fe8b4d0f8a) (w 0x135c21741338bf2 0x2d340998a4b01b2 0x2f52099c5f90b8a 0x167436f817f8d5a))) (q (q (w 0x1c2c16a80fb0476 0x133c2a287bf03d2 0x2e943e3851b1176 0x18042c98a4b0b1e) (w 0x16cc5a687cd0f8a 0x17f423a85f90b8a 0x1d8c04081330f92 0x4ce47589970f82)) (q (w 0x118c22f828d12d5 0x15140f4870b05aa 0x211454f8c3b113a 0x2040998bb9067a) (w 0x1f043b187c50c02 0x17e42e285fd169a 0x316a040c8eb132e 0x1f243d281a9028a)))) (q (q (q (w 0x8dc577813b0042 0xdac0f181e90456 0x1f1c28d83190a8a 0x164c525858f174a) (w 0x170c0408791026a 0x17f43e685b30b8a 0x174c3008b4d0bf2 0x1f144cb85eb11d6)) (q (w 0x184c3dd87550f86 0x1b8a040c7c10ec6 0xf9c0c283cb06b6 0x24642788a3508ae) (w 0x19d433888510d5a 0x90c4a484cf0ce6 0x1f2426a80e90f9a 0x1d542f588eb0ba6))) (q (q (w 0x1f1c16f87c10f76 0xbd439c810104c6 0x127c2d74133932e 0x14f42a084d7037e) (w 0x2cfc3df81010266 0x179439c84751176 0x9c417a826b128a 0x142c28d854504ee)) (q (w 0x292c2c78ba504aa 0x1f144cb88eb0c02 0x20416f87c10ec6 0x251442285e48267) (w 0x271a09ac27704e2 0x113420685070186 0x842f38c3b0e3a 0x8bc0d985c30276))))) (q (q (q (q (w 0x16445b182190356 0x265c47586010a36 0x1e443e087630f8a 0x18a407e8948828b) (w 0x1f24267859d0dc2 0xbf43e681a70486 0x23ac2d985c30b72 0x1f043b187c5132e)) (q (w 0x93c0128210830f 0x21142f282bf0042 0xb7c13e81870bee 0x7ac0b687c5026a) (w 0x1e9430081f10b22 0x1d8c2d487c705e2 0xbdc39c88eb0f82 0x25aa012c9970102))) (q (q (w 0x8440c8828f0666 0x77430741878c02 0x1ef401a807909ae 0x1c740c3813b109e) (w 0xc642f283eb0572 0x22ec1c088450f7e 0xe643e285f708ea 0x18040f88a9f03d6)) (q (w 0x1d8c2d482f10f4a 0xbdc39c88eb0f82 0x943c889970102 0x2eb40ae8392830f) (w 0x133c27886c10d2a 0x69c0bd80f90f92 0xbf43e68bed0dfe 0x61c2e185b90bb6)))) (q (q (q (w 0x1f1c28580250f22 0x7c417885a90b22 0x1f043b1860103d6 0x1f1404081350732) (w 0x2b2a012c8eb132e 0x170c61d82990042 0xadc44e81ab045e 0x146c0a2859116c6)) (q (w 0x180409a80250a8a 0x1d8c3e2899711d6 0x12a2012c0810f82 0x4cc3c88295081e) (w 0x25143d285e51176 0xbb413b827104d6 0x2e9412a851b0a8a 0x1d8c04080250b1e))) (q (q (w 0x23ac30087c50f82 0x82c47a4025932e 0x9c452180cd041a 0xf145cd408184d6) (w 0x9fc20040cd8776 0x18a445583010592 0x1bbc35786a90cfe 0x840408797019a)) (q (w 0xb7c10c87df0852 0x1fc4080826b08ea 0x179420f86170e7e 0x14f44e0408184e2) (w 0x103c00f829509ae 0xc641c480810c8a 0x9ac2f28c39167e 0x228426e87f104e2)))))) (q (q (q (q (q (w 0x95423a88bb064e 0x20142fc85f7191e 0x2e9452589970b26 0x202c300858f0a36) (w 0x23ac01286170c2a 0x22ec2d187f08103 0x4ec39f880908ea 0x8ac4d3893d0bfa)) (q (w 0xc6426b81e903e2 0x17142e185b909ba 0x163c5d2851b0102 0x23ac30085931496) (w 0x18544058805132e 0x1132040c0250c2e 0x6cc01085e71876 0x180428d8591045e))) (q (q (w 0x1cfc04488a0819b 0x201c31d82f10642 0x1464287858d1772 0x20144cb88eb0c02) (w 0x2041cc86151016 0x9430b87050fbe 0x3e60e4807a8113 0x1c8c38580c51142)) (q (w 0x4ec010880908be 0x7c411581af0bfa 0x1ac04485910432 0x265c47586010e0a) (w 0x12a43ef86151016 0x2cda044c0250c2e 0x17e2099c3b10756 0x265c4758c77026a)))) (q (q (q (w 0x2040128617100a 0x22fc1108806826b 0x103414c85070f2e 0x179c0668723081e) (w 0x6cc2e1813b0042 0x16445b181ab045e 0x202c40286010a36 0x3042066c6170c2a)) (q (w 0xe4c403801309da 0x223c4d6808b194a 0x190c0bd892b0c62 0x180463c89050c7e) (w 0x1ac1cc875f1006 0x2940974013866e 0x30420c846307c6 0x2a7455981550026))) (q (q (w 0x2ee409d8021108a 0x7c40f9822b0bfa 0x20342d986010432 0x129c3f887050b72) (w 0x4d406684dd0112 0x23ac4cb85c305fa 0x201430a880b0102 0xe4a009c0250c2e)) (q (w 0x190c404888f18c6 0x2ee45bf8b6f122a 0x4c31d8a9f0e7e 0x22425387f100d6) (w 0x18042e182fd0e0a 0xe6430a880b100a 0x265c04080cd09ba 0x9430b813511d6))))) (q (q (q (q (w 0x4ec032824e8027 0xa0c40482cd06c2 0x12a4080803509ae 0x1a34450873f0fe2) (w 0x16a417b8475108a 0x17dc43a81f105e2 0x33426e80130bf2 0x20144058081026a)) (q (w 0x180401286170c2a 0x3c2009c99711d6 0x86300806500f2 0xc6c1908507100d) (w 0x1e45cc40258c02 0xd6300896700ca 0xa1c1ca81ff0601 0x1a7c33f866b111e))) (q (q (w 0x180401284030d46 0xb7c14e841f0732 0xadc3cb80c7035a 0x21142fd827109ba) (w 0x1f7c2c385e30ab2 0x279456d872315aa 0x1f0430a880b0aae 0x23ac00984e7132e)) (q (w 0x25343738aee804b 0x50c121863f0f56 0x203403580c316da 0x201c39184cf0f2e) (w 0x13fc44e8225053a 0x1c144888c3b067a 0xbf418c880d02f2 0x17142e185b909ba)))) (q (q (q (w 0x13442c380250be2 0x151c27388eb0c02 0x152c40485570ab2 0x4c3e086151016) (w 0x146c5a14025932e 0x2fc426e40818c02 0x2c42044cadb044a 0x1cfc48089bf0d4e)) (q (w 0x22ec19384750fe2 0xacc28c85fb0f2e 0x22e2f285e104e2 0x33612180fd1161) (w 0xb5c2d788a1101a 0x122c22f845b0e7e 0x9a415985fb0f2e 0x23ac4cb829d04e2))) (q (q (w 0xcbc07340f198ee 0x2bac19082f51142 0x26421488070bf6 0x2b543ef84a901e2) (w 0x202463b808b083e 0x155c04487230a96 0x139c30a880b0ab2 0x1f0447589970026)) (q (w 0x107c5d387de8117 0x1c1421b880700da 0x5e4280813b0bce 0x8bc0d982350632) (w 0x16542e185b90356 0x22c26e851b0102 0x1c8c012854b0c02 0x202c2ac85570112)))))))) (q (q (q (q (q (w 0x4c27387c10c2a 0xf1a012c8eb132e 0x12bc1aa835b0676 0x1ad422b845501ca) (w 0x18f400d88d10c6a 0x14944e4863f0c82 0x6e21180c31342 0x6c07d81071309)) (q (w 0x152c3e487550f86 0x185c4cb80130ec6 0x3343e6401b804a 0x1ce416b85af0f4a) (w 0x1efc245845f08b6 0x11d401286170036 0x277a00dc9970bf6 0x23141f582c7182a))) (q (q (w 0x1e9418c8327189a 0x28542f08bdb0a32 0x1ef42538ad50f7e 0x155c27380c30036) (w 0x4c3b1854b0f92 0xaec38e8269053a 0x185c47582b30f22 0x9c42fd8475004a)) (q (w 0x1f3200dcc77132e 0x14a45a884cd1552 0x1aac35489411156 0x194c07e89c88113) (w 0x2bac17a87a50e72 0x1ef438e84290bf6 0x17940158ad515b6 0x139c4758c770036)))) (q (q (q (w 0x265c00987630aae 0x194a00dc0250c2e 0xae300831b09fe 0x300c124817b12d9) (w 0x1f2447586010276 0x156400d85450a96 0x185c00989970ec6 0x1fc082408b804a)) (q (w 0x22c3bd822d0426 0x1bfc4288941046a 0x19403580790d3e 0x27244b3840301f6) (w 0x18043e681790056 0x6c2a2851b0a96 0x1d8c00989970ab2 0x1ef4062842311d6))) (q (q (w 0x194a03fc0250c2e 0xd4045c31b0a0e 0x1fc63081b3035a 0x6c2a2851b0c02) (w 0x1d8c00989970ab2 0x185c3de842311d6 0x2b6c1124035804a 0x804107852880ff)) (q (w 0xec43e386ff099e 0x1f340bc859518de 0x6cc0d680c30632 0xd5c3c885c30b72) (w 0x1efc57c85e10bce 0x1c7401a84a715aa 0x6c2a2851b00fe 0x15642ab854b0f92))))) (w 0x151c01287630c2e 0x23ac4cb801309ce 0x138c02 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(1,1121528813467697266),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053941280395296874),(9,1835231),(10,1135044011470102642),(12,136905372737650),(14,27808651491857247890653213),(15,133605495619799),(16,68916999808165584643080207),(17,1040432681274704047),(19,1039942781313845355233179549760),(20,69521425977625283500105928),(21,8560307186326926057536),(22,9335174030110903509197),(23,5132066196709999045540472726167760),(24,2089306092919755649107823954173966),(25,9187564039927108370641),(28,1896140244672897094),(29,40047821160975727666214591715507044486),(31,35063091961364546388115530),(34,1121529364297293938),(36,5755794013751064518698),(37,1071953480082833547),(38,1135044007710875671),(39,76473745663681218024734920),(42,1094496220117393467),(43,508965587872096273),(44,32340979549720044596748302),(45,23112771398892043419860047641031556920497897865355),(46,626472924513770030604966666456),(48,32342381650910976496066607),(49,616567288468599684212614488240),(51,396364600662417433),(52,216198623455789073),(55,76472970819354883301900448),(57,9003105606937009897652),(61,216198623455789070),(62,9187577558973267247304),(63,9187564041575570153625),(64,9187577559522553233577),(67,76170812696490282544652313),(68,3869523687777781045752034286211925744992911382),(69,8781695131858181349440),(72,76473266012298258555855036),(76,1121530463808970936),(77,9187573055923060179152),(80,134700644655253),(81,8412728729588269785233),(84,69521130654015936266649614),(85,73148203422957272563351750),(86,1139547611231649980),(89,76473745663681218024767700),(90,84628054252211733247762454),(91,614088988066165621933122003003),(93,75263491412736369298186390),(94,73148756843296081651089613),(95,73450656238788712510881960),(100,16644784218),(103,1414180314800414770),(106,569521335145027714113662017736),(108,9187564045975697359017),(109,1121530463204548777),(110,70729023338891939555270714),(112,75264524678138214894756056),(113,3837386691975114735630),(115,396364600662245401),(116,133605830926517),(119,596754504224666594391851450513),(124,3947868970543292268558),(133,623991297609720458249895600210),(134,8412544060560386654376),(135,5132066196709777684611588211507376),(137,981883686357368922),(139,8191345281055344517259),(140,102265051635847),(141,596758434119136656263451410584),(142,16107913306),(143,3383607),(145,1121530462734844057),(148,1121528813870317752),(149,75264192533135705326846096),(150,1292580927314640918),(152,2064613),(153,626472924403067048164169752721),(157,1425454),(158,3948013103322346209294),(163,981902378725490711),(168,1540287703248683030),(169,76473302694095779991535784),(175,91819019944070),(176,16912678936),(177,16913317990),(178,238050106269721),(179,138554169442369),(180,92918531571846),(181,188572083019801),(188,16242262243),(190,183632468197390),(191,1932103070188789786),(192,3247018810827090345998),(197,1121523314097250473),(198,463919145969434638),(199,569517102465632822895342714894),(204,9335079445721964552407),(205,8892402629995650211985),(206,4496506894),(207,117659959230487),(210,7302553858654636807934968194465862),(212,163354646046384696539016463816118745096239),(224,7017998479299053705291418459914246),(227,119687788644910898784829456),(231,163425616307353245215308726278),(235,827014676889547573699134709774),(238,76473450479738993235148974),(239,1053937981860438154),(240,856730677998323770544490209351),(242,1139543211641249949),(256,19193315345),(266,1292596872448065618),(269,122105197422654854925770786),(270,1080962878159519856),(271,819754099772031030),(273,2064632),(274,1121528812863299737),(276,196819561537571),(283,1085496717645291693),(284,1099011913835569335),(286,810742502202245148),(288,29058318353),(294,344407132515145642464720624140338240864408),(298,9335137999663073304749),(299,9335174030110903435477),(300,1121528813870252205),(301,16913186902),(302,3210102802479558344718),(303,1139514620849135674),(304,75264524673636264870224048),(306,57491139286466450171145560656651173894),(307,68917073743773313178738833),(317,16107651130),(320,14362820694),(322,680091928083611674),(324,183623408467985),(328,981863889644150799),(329,2064624),(331,8560253121138547810368),(335,1071985917487882413),(337,1670885495037050906),(339,1116992773347082297),(341,157236001628185),(343,1116992773347090489),(346,34760233285631686878838810),(354,7505387856700126030729720984199195),(358,4746638510284303715111246880006191),(359,34760417753075723381899278),(365,71939425159262689928208448),(368,8670987650767372263578),(370,8892312527214696603738),(373,1103484725190959258),(381,16644522042),(382,1085492868750647441),(386,8929075414271926919334),(388,70730536080009972552138919),(389,14942313105852063088706),(392,9298280542513911234761),(403,1139536064882999453),(406,8523395679932774531207),(412,481935191934722095),(421,123159598211216),(428,247615514129579596624601300998),(430,15704342625),(431,35063092001903540909523014),(432,481935743770640398),(433,1966304),(439,1630361895557636173),(453,130302598029450),(462,9003105606939157668054),(463,767589927746594993310368456754),(474,837768498281513018),(483,2028466291749516060052333485178886),(491,1094502817254269082),(492,8191340775807120760979),(495,1876192),(526,68916963067816319242567830),(540,3481903),(549,16107880534),(558,1139539910958882909),(562,100954161410866409458188302),(568,76473745654669620723523789),(569,68916963058805820916039834),(571,68916815340722098231640220),(575,1026944424931451080),(576,71939498793112749145948328),(583,252231818856939542),(590,549710667369743574253500448782),(618,15705358563),(619,16242229475),(621,76473450497754493672431825),(622,1008905284121591904),(623,307042983687456028022492430370),(624,6899861494274374975636),(635,86447346507247450219020379),(636,599232499111769452597506064552),(638,31133049948863736691679246),(646,13429788193594314162220),(657,1117020816129196200),(658,252231818252861462),(664,8781496958631842013354),(668,503678055741847056802577007229991757496384),(674,98967590600768),(682,1085464278964977830),(687,1080994218401956012),(709,216198623455821838),(724,1121528813870096557),(730,8560262096448073392192),(731,8855450587357031080093),(741,9150688575525389566132),(742,1117027414004367540),(743,1135041812513849524),(744,16175128798),(771,1966205),(775,8633778838621582262286),(780,13466420430076284846086),(783,9335174031210683621558),(784,1139543212648169648),(785,3449143),(786,8781695141207252467811),(787,3514655),(788,3547451),(790,9335137998015349260457),(794,3449113),(796,3416349),(798,3383583),(803,3547423),(804,1116971880478531599),(805,14647165200672710262850),(807,1139547611231617208),(809,126458199072832),(812,102816753819818),(814,3547439),(815,15034138710),(816,1085494518957400233),(817,16644751446),(818,851248503589388316),(821,3547447),(827,13208332681419566800943),(828,8781704123665549222057),(830,1445681871819423758),(831,3547457),(832,1080944184179867760),(833,2028448957264014187361744988487686),(834,166029410254886),(835,8892389116998885998797),(836,1135041812513890484),(837,15052993570294320398402),(841,43985431379982),(842,3514703),(846,23018553366),(848,3514711),(851,2842911),(854,3514715),(857,1116991675178483832),(859,73148203427459771806474379),(867,13318846477486608433158),(868,32644945066125572801159182),(870,2974043),(873,29059407886),(874,76473524289237686672859340),(876,287236849347309189185243791398),(877,287236849716500806075570077743),(882,8892294512816187121750),(885,12322906983029065572432),(887,12765561280206010277917),(888,16644489270),(889,76171219038350535755956365),(890,16980418780),(892,5132066196709630097144900849672401),(897,9335174016363987919017),(899,5132063720829809803324328655847624),(907,810742502202212376),(908,1013428126947156118),(909,1026919682631098536),(914,8892393615649100128401),(921,76473487157030168680571050),(928,1067478468093370536),(935,139104060121269),(939,80273610948672),(941,963869287847886934),(942,8412728729583773425757),(944,40213771819023458915160359232547225760),(945,1966177),(946,1026919683100868776),(948,12766200861172085293082),(950,16913219674),(952,1508769654561849426),(954,1135006073687965820),(955,9335151511563212128460),(956,103371644061172647422779414),(958,1288129554825084942),(960,1026944424931295389),(963,133605831155925),(966,76170813101849437205921880),(972,76473561178222231981219978),(979,79169132552207),(1001,67103500542403733152555187),(1008,599232499111769452597506089134),(1031,8929061902373466005673),(1042,747786514375139103323181146126),(1057,1504258906229653551),(1058,125359158403281),(1059,8486331036855090684078),(1060,157236270161942),(1062,1094503917638443206),(1064,3481959),(1067,8966117539901095993546),(1068,61484056457401133789705074582578061410),(1069,29058351118),(1071,5132066196709925290091024949665992),(1073,157236270161934),(1074,11142315338119512449038),(1076,9003105606939157643476),(1077,5313171258816223248413),(1078,999917328803635350),(1079,287236849089221411937397956634),(1081,837771247731761298),(1084,725165861937872960),(1085,995363693812990016),(1086,1139543212648366288),(1091,1139543212648317130),(1092,851266649557827642),(1094,75264635367611505405755596),(1095,3481935),(1096,8892344075504450085024),(1097,15033630744),(1099,10469777436),(1100,1562782060006162458),(1101,3416379),(1102,1121528812863414441),(1103,9335052420824926757018),(1104,15033909306),(1105,103372086837060417840930838),(1106,15034171482),(1107,1139536065151606984),(1109,3449175),(1110,2810143),(1111,396364600662245398),(1113,139104597278893),(1117,1139536064883155144),(1118,5132063720829920483788770913157320),(1120,16980418748),(1124,16175054894),(1125,18136064257745605194104854),(1126,1139547611231699122),(1127,1094504467595583658),(1128,3416411),(1129,2842967),(1130,2031741),(1131,76473745654665222811222200),(1132,9298280537558256320614),(1133,8892344074404938121361),(1134,1139547611231748312),(1135,2031856),(1136,2744607),(1137,157785287868430),(1138,1121523314298642585),(1140,139102986346675),(1141,2031840),(1142,76473745663669672883962008),(1143,40686628061198),(1145,8412728729038447386824),(1147,132506050183232),(1150,999920078253801619),(1151,896341737088814160764230697007),(1152,1008926173768187931),(1156,109416715953217782218752042),(1159,9039904513996642492614),(1162,1071985917487980717),(1164,3449203),(1166,2332704912893443004169322554933270),(1167,5050894460773731803735194545209366),(1169,102816753819802),(1171,1085492869623087313),(1172,2170465435547780508135207559380998),(1173,3416435),(1174,35063091988392191936053318),(1177,75264524673637914204905686),(1179,61484137663793644405439341881795108962),(1180,1139544862318485724),(1181,76472970805842434749710536),(1182,1071985919098724522),(1183,8191345281055680061587),(1184,3481963),(1185,32644945066126123295170586),(1186,139104060407989),(1187,15772401839),(1188,11585073225236054728730),(1189,13355929156955450859567),(1190,3416427),(1192,1103514963975757970),(1193,247615514018863101733507317766),(1194,35063092006408789468790858),(1195,1085497268072218825),(1197,1080959577744744497),(1200,626472924513770026206316077244),(1201,3449191),(1203,396364600662237198),(1204,8929282601297611768013),(1207,999919527894032538),(1208,614091106047893552814687387848),(1209,1026944424662982860),(1211,564568668109027016408521334934),(1212,1121521666642092236),(1213,73146985798218124566413458),(1215,1080980472493310064),(1217,76171514204269013838266580),(1219,1053905541636317248),(1223,8633918497494601515146),(1225,139104060383445),(1226,73148646126798443791212718),(1227,2064608),(1228,119311374540934),(1229,1139544861244612796),(1231,136905573990569),(1232,157236001456153),(1233,1094498968359362743),(1234,414381198463688726),(1235,139101979648157),(1237,34760417753075723381850138),(1239,1099011915513651410),(1240,3210003717241516040217),(1241,8634076146574324023500),(1242,252231819058135054),(1243,72846562326920966499369136),(1244,101167351906343),(1246,1026944424662892697),(1247,1558304301117038621),(1250,26391433494550),(1251,8486321964226168872982),(1253,1558296054712647739),(1254,1099011914909311159),(1255,43985431347217),(1256,130304678666394),(1257,1139547611231781084),(1258,1071986469458231371),(1259,4243161012903637884942),(1261,1085464821270691856),(1264,12618090917005437370455),(1265,1044962122311188655),(1268,183632468197446),(1269,8486502191785355919560),(1270,999917878962176135),(1272,8302025743848535466129),(1277,16175161566),(1278,157236001693722),(1279,1067476821644869837),(1280,616567892931513989629069721816),(1281,1071986469457453099),(1282,75264524660127665212891353),(1283,34760417753075723381850126),(1285,9187550532427432263849),(1287,15772475614),(1288,8781695141208057888968),(1289,1414180314800414762),(1290,1121530463808970968),(1291,75264524678133266622603473),(1293,9187514500331140169928),(1294,72846340947976033335107729),(1295,15772401710),(1297,1085494518353567920),(1299,1558296054712582203),(1300,19193348113),(1301,1288079527045947421),(1302,8302034751047320412305),(1303,43985162944529),(1304,85217520435217),(1307,9335151509363786260680),(1310,8781713157805590659276),(1311,1139544312227045589),(1312,1013431975707648145),(1316,183623811153937),(1317,1121528814205984976),(1318,1139543212648366256),(1320,62127373238289),(1321,1288079527045734425),(1323,1878060425422848074),(1325,1139543212648112304),(1327,1562797455048327190),(1328,284758551638698846532672381015),(1329,1292583676697788442),(1331,9335052420825128337562),(1332,1504261105521393734),(1333,75264635254997872939532440),(1335,111834825837855774541103186),(1336,1035926881885814886),(1338,76473450493254742402875596),(1339,34760602292582301121052759),(1341,626472924366164552817562976456),(1342,76473745632148873807495368),(1343,999920078252826699),(1344,6937411095498614461354096472932374),(1345,999917878961135639),(1347,1612345848116297815),(1348,1558314196654506013),(1349,1139543212648267957),(1350,9335169527061703000269),(1352,2744641),(1353,9335169527061367455961),(1354,999917878961135687),(1355,1085494518957662409),(1357,8892402629997193986217),(1358,1085498367919333575),(1359,1085498367919333552),(1360,12619077197077225750535),(1361,1058473471284658342),(1364,1139544311555596466),(1366,1085496717980950733),(1367,1071983720075436198),(1368,8966180598543021744346),(1370,76473487400253688167137481),(1372,1139543212648243401),(1374,73148203431966121018425546),(1376,8929224050653896777929),(1377,73148535482366097423524041),(1378,599233709365916789913845137612),(1379,75264561522086766345658570),(1380,1094477526137757862),(1384,1139544862318362829),(1386,1121521666105204940),(1388,8781695141208057913558),(1390,76171514204269013838307544),(1391,9335174029561080512725),(1394,9335124487215729164461),(1395,1139547610493149365),(1396,1139539913106481325),(1397,1139547609687875765),(1399,8929070911221921120426),(1401,1121529912375042229),(1402,1085495067303846033),(1403,1139539913106366621),(1404,1121523865061089449),(1405,1121523315305275561),(1406,1121523865061040297),(1407,9335174030111171870889),(1409,76473450479742294387597524),(1415,16175194339),(1416,157233853972505),(1417,1067475172176052429),(1418,8117364624684741795988),(1421,1121529911972421813),(1424,1139544862318100653),(1426,626472924476876542457144828104),(1429,13208386729564038815814),(1430,16175055023),(1431,851282596570955932),(1437,19194404878),(1438,157236001693710),(1440,9335137998015148269772),(1443,1288079527045980215),(1444,3039575),(1445,1666466560019677234),(1446,1139547611231781052),(1447,1121523315305160857),(1448,12618090910408166268950),(1449,12618090910408166268998),(1450,34760011924705551143452694),(1453,9335174027911947329752),(1455,8892380107599735521449),(1458,76473745596118427655340192),(1459,1139544861915709645),(1461,463918595743891473),(1462,252231819058159630),(1463,157236269916174),(1464,626472924403076050965243756749),(1465,2974031),(1466,70730351792736862870347980),(1467,76472970805842434749694106),(1471,1008921229120831632),(1473,1094498968963571890),(1474,1040432681274695830),(1477,13651113095330943262802),(1478,111829918476942290041921591),(1479,62127104802833),(1482,9187577545776375971992),(1483,846779546162536602),(1490,9187564047075276095689),(1494,1504258906229702670),(1498,67103352950441142543122578),(1499,1026944424327389329),(1501,8744797145060078903469),(1502,3247018815225808371782),(1503,1121528814205984944),(1504,9335137998014611275949),(1505,1071985916615434315),(1506,1139547610761617589),(1508,9334903784441749110928),(1509,42041886290874138732861956557236347024),(1510,72846193360510996046348500),(1512,1139547610493419701),(1513,9335174027362191507637),(1514,1558304301117038618),(1515,1085463727195668523),(1516,4908912643605202259445476209877192),(1517,481935743770910742),(1519,95664424280103),(1522,7018260929841785696351109249458205),(1524,131955691233424),(1525,8597218688323234226386),(1526,8929061902373466046630),(1528,1139547609419391129),(1529,34760233285634986286137366),(1534,76473745663672971553325268),(1535,614088687900872197106937569428),(1537,71939831077705953421156518),(1538,1071953480082636839),(1543,1135033558256771143),(1545,1630361895557619754),(1551,13651113095330339184727),(1553,73450729886136926427553966),(1554,124806650757288),(1556,128658095980719),(1557,1080992019110305960),(1559,8191345281055143190685),(1562,1085463728873414798),(1565,136903225057464),(1567,1878064824006230066),(1569,1040432681274720431),(1579,119857236893723),(1580,1288149350664855566),(1581,287236849716500806075570118703),(1582,1292596872448065586),(1584,1139547611231748280),(1588,3948013091778749390865),(1589,9150674997644418801715),(1590,9150620988537844391975),(1592,10588949062300115591190),(1595,16443506869),(1596,19193520150),(1597,19194372143),(1600,16711983320),(1601,100953940049925980071526414),(1607,9335061411529963667552),(1608,8892357563211104788625),(1609,9335169524304802873450),(1610,72846562322416266622075049),(1618,183623811121199),(1619,134702188167317),(1620,1080983767806246939)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1091260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2be42f0824d0bcd 0x12dc017401b8a36 0x6e300801b0962 0x5bc25b86890101) (w 0x1014266802a804b 0x24ac455859b005f 0x1ac0a1863f0c82 0x6cc2ca83b30dfe)) (q (w 0x1f4401285e70b6a 0x146c2cc83c50036 0x1efc3e286010032 0x1ef406280df0946) (w 0x194a012c013094a 0x166c20284cd1416 0x18fc320892b1156 0xf144cf85b30c02))) (q (q (w 0x128c3df84a50f7a 0x2edc4f840358026 0x1ce424a82010dfe 0x16e43e6803514a6) (w 0x1efc3e2899f0b86 0x12943de80c50946 0xd601282930026 0x151c26685290f91)) (q (w 0x16e443489af06b2 0x194c191831d13a6 0x2d4420183bb0f9a 0x19044a688ab0802) (w 0x1ef43aa87c30c7e 0x4c25187bf094a 0x318433c877a819b 0x41c28b83571286)))) (q (q (q (w 0x222417984d50f92 0x21a42a3855105be 0x1efc4e985b9015a 0x2224083876881bf) (w 0x1efc2fb85fb0aa2 0x2222072c0130946 0x2440df82df1426 0x133c3e48551127a)) (q (w 0x166c2668ad90f8e 0x24ac07285b30bb2 0x1a8c34d862911a2 0x37c3e683c516a2) (w 0x10f40668a530e72 0xd420f84b112f2 0x31401282930c0e 0x12943de87c50c02))) (q (q (w 0x9600984a30f7e 0x1ce437f80ff171d 0xdec2658879029a 0x133c3e485510a7a) (w 0x229c18c83c5125a 0x142c28f87cd09ae 0x194c56f85b30b72 0x179c3e582930f8e)) (q (w 0xaf41128b4f133e 0x1804012871d088e 0x12943de87c50956 0x9600984a30f7e) (w 0xe9c34385130e0d 0x2c0a01ac30d0626 0xc6c652409196be 0x141c09d8399111e))))) (q (q (q (q (w 0x6ac117887d0dba 0xf1431685130b36 0x24451f87cd09ae 0x152c01a8a3d099a) (w 0x12943de87c50c02 0x88c00984a30f7e 0x2d4a01ac02511be 0x24b436f85d50d42)) (q (w 0xac3e384cf0b36 0x1ef41e286011422 0x4c25187bf094a 0x1f1c329835e81bf) (w 0x37c285851301cb 0x16fc3e68179078a 0x1efc25287bd061e 0x88c3e780130946))) (q (q (w 0xd43e4802511be 0x191c3be40df8b66 0xa243d286971592 0x1bfc0368c690636) (w 0x6cc11a813b069e 0x8640d5822f036a 0x1ef4300851d136e 0xd43e48357094a)) (q (w 0x173425187bf0b66 0x237c06f892702de 0xd600987c5004a 0xc6445e85571535) (w 0x180406f8927006a 0x237c11187c50026 0x22c4774035804a 0x31a4444873901fe)))) (q (q (q (w 0x8d409d86ff00da 0x165410c81ab045e 0x17ec46a84a50c02 0xd449c87c906ae) (w 0x1efc012822311be 0x199206fc0130946 0x27a2078c10701fe 0x223c25280df0056)) (q (w 0x151c4a08529099a 0x24e43e483570bee 0x9411188df006a 0x41600984a30f7e) (w 0x1f1c2aa88430275 0x41428981b70362 0x223c4a0852d037e 0x17dc2a384a50f7a))) (q (q (w 0xd449c87c906ae 0x1efc012822311be 0x1bfa082c0130946 0x1a541cc83b31492) (w 0x14a428986cf01be 0x1f342d584cd09aa 0x1aac22c83bb078a 0x1f241ab80f1020a)) (q (w 0x17dc49c85fb0a8e 0x1efc25287bd006a 0x235411180130946 0xd8201ac02511be) (w 0x8d409d86ff00da 0x165407f87c9045e 0x12cc39c851d0122 0x125424688a70922)))))) (q (q (q (q (q (w 0x1f14300803508ea 0x88c00984a30f7e 0x259a01ac02511be 0x1bfc38e806d0116) (w 0x8bc11a89bd0276 0x163c2ca85570356 0x12943de87c50c02 0x107c01288df0446)) (q (w 0x22e0098035096e 0x135453b87870f99 0x22f431085470f92 0x14740db87c712e2) (w 0x107c25b808b0a26 0x9411188df006a 0x12943de87c50c02 0x9600984a30f7e))) (q (q (w 0x2243e683c508b1 0x17ec13580f10b5e 0x1c741f883e9018a 0xd5c4de83190a8a) (w 0x1f242a385570ab2 0x1f1430086210b26 0x128c3df84a50f7a 0x12dc258841f004a)) (q (w 0x151201ac5eb0026 0x16242fe894504aa 0x12c40128601006a 0xd61a48013096e) (w 0x281c421806b13b5 0x1534031853d06a2 0x214427784cf0f92 0x135c1ff869f111e)))) (q (q (q (w 0x26c1e287c70ca6 0x88c00a850f12f2 0x1ef43e28601006a 0x142c25187bf094a) (w 0x4c25b84b1083e 0xbd45298738806b 0x15740628545019a 0x10f42fb85fb0e3a)) (q (w 0xa4c2ec844712f2 0x107c258803511be 0x1efc25287bd0f8a 0xd601280130946) (w 0x17142f282710bf5 0x14541e280e480c7 0x1f2453d87cd0b66 0x154c2ae80ad0bf6))) (q (q (w 0x1f14031854503f2 0x128c3df84a50f7a 0xd428580250026 0x21aa044c29311be) (w 0x154c0fd87c9012e 0x99422a408b83ea 0x149431f818511a2 0x1e4404dc19f14a6)) (q (w 0x15145f882b30e3a 0x3fc3e3829d0116 0xcdc28a834d0bca 0x12d425985ef0e72) (w 0x22423a8495114e 0x1ef43aa87c30f8a 0x4c25187bf094a 0x237c3e58035004a))))) (q (q (q (q (w 0x1d3c2f240898526 0x7dc04b408b8b8a 0x261c49640df83e2 0x1f3426b83c5147a) (w 0x37c2fc8b4d0b66 0x1f1c3298b8f0dfe 0x1ce428a834d01fe 0x229c24884b50966)) (q (w 0x1ef43e28601092a 0x4c25187bf094a 0x22c2a287cb0a16 0xd446f82930112) (w 0x2f0c22c40e5804a 0x1dea082c7bf0ed2 0x1f2420281c905b6 0x133414a853f0182))) (q (q (w 0xb2c2cd87910476 0x22ac48c8949019e 0x41435786a90c52 0x176c3e687a5078a) (w 0xbc40f580f10b66 0x17f42fb89d305be 0x224045854501ca 0x180446f82930c0e)) (q (w 0x128c3df84a50f7a 0x22601a80250026 0xf1431f88d10209 0x1bfc2df87cd1452) (w 0x151412a83b3124e 0x17f42fb894501e2 0x12943de87c50c02 0x9400984a30f7e)))) (q (q (q (w 0xe451e40cf8bd6 0x1ac514860f0c82 0x1efc39c80ff0c02 0x23ba01cc0130946) (w 0x1804307858b1406 0x128c3df873901fe 0x1c9409d801300f2 0x194c10c80390dfe)) (q (w 0x12442888a9f0f8e 0x33c23a8495114e 0x1f1400984a50c02 0x1f3201cc0890a16) (w 0x1aac43488511656 0x26fc3e3865309aa 0x229c2f787390a22 0x129423a8495091a))) (q (q (w 0x4c25187bf0f8a 0xe42a587c90a16 0x109c07340e58112 0x1ac37f82670e3a) (w 0x1e42097c7c511de 0x1abc0118647168e 0xeec4a187690ef6 0x9d417683f90f4a)) (q (w 0x17242fd82df04e2 0x4bc32985110632 0x151c25287bd0f8a 0x1f241ab85890aae) (w 0x4c25187bf0a96 0x39403187cf0b0e 0x22401c85590a8a 0x17ea011c035004a))))))) (q (q (q (q (q (q (w 0x3c43d2873905d6 0x8c07d810701fe 0xe42ac854501ca 0x4c25187bf0bd6) (w 0x1f22011c089004a 0x24b42a284cf05c2 0x142c01285b305d6 0x194c3e387bd078a)) (q (w 0x542cc84d7094a 0x22401182230a1e 0x1efc08387a501f6 0x9a01cc0130946) (w 0x10142a288ab05de 0xe42f2804d1246 0x9407d81070f4a 0x541e28599006a))) (q (q (w 0x194c25187bf0f7a 0x22401182230a1e 0x3012013c013094a 0x1bfc3bd84f30462) (w 0x194035807910a2 0x1804202825d0d3e 0x1ef400a83c50a16 0x194c3e384a30f7e)) (q (w 0x22401182230a1e 0x173a01cc013094a 0x21e407980bb0172 0x314026871d0bca) (w 0x12ac01380390182 0x166401a84a50f7a 0x8c1118089002a 0x26e43c840278026)))) (q (q (q (w 0x304065804d09e6 0x3fc355803910a2 0x194c01387391512 0x5428783c50f8e) (w 0x22401187d10446 0x1efc25287bd0a16 0xba011c0130946 0x16d42f3859b009a)) (q (w 0x2464529871d088e 0x1abc35486471156 0x5423d83c508aa 0x1ef43e882930446) (w 0x4c25187bf094a 0x191c52940278046 0x166c15c86e10e3a 0x178448f85b30f22))) (q (q (w 0x25e42ee8b66805f 0x16640bc802f0962 0x128c3df87bd0f8a 0x141c0bd802b099a) (w 0x129432980230636 0x297a017c6010026 0x21342f08769083e 0x128c01787cd0b72)) (q (w 0xc6c01380230f7a 0xbe00984a50ca6 0x9a41458447057d 0x1f342dc85af0bc2) (w 0x141c01783bb078a 0x1ef4300831b0ca6 0x4c25187bf094a 0xbe0138023004a))))) (q (q (q (q (w 0x12943de841f115d 0x41422e40358026 0x1a6c468876908aa 0x15143e683c5080a) (w 0xd42f085c50b72 0x12943de8601005e 0x9400984a30f7e 0xbe39c80270046)) (q (w 0xd638e82b90f21 0xbc01cc0c50196 0xbe00984a50f7a 0x18042c784b3019d) (w 0x2472044c0230026 0x1e443e687a50196 0x6fc15888690cb2 0x14a4296871d099a))) (q (q (w 0x1aac323894114a6 0x11d424684570d5e 0xd5c13882730bf6 0x152c2ac87c90a8a) (w 0xbc46f80890a8e 0x1efc25287bd053a 0x9c01280130946 0x2e143c8402f8e72)) (q (w 0x30406587c70ef6 0xe5c5aa84cf00f2 0x1334434802b0f9a 0x1aac44789410a52) (w 0x11d424685ef08ae 0xbc01184a50f7a 0x152c3e483570a8e 0x1efc39c80270112)))) (q (q (q (w 0x1da205cc0130946 0xf14067c40511a6 0x310c26a80e90f9a 0x1e944a1877b052e) (w 0x12943de82df05da 0x1f241ab85470046 0x4c25187bf0a96 0x23a401782950182)) (q (w 0x2242ac85450172 0x39639c8027004a 0x5e41e2802b019d 0x17ec2e0802b8f9a) (w 0x1ef414a80c101ca 0x4c25187bf094a 0x23a42a5802f0046 0x2242ac85450172))) (q (q (w 0x33e39c8027004a 0x1efc252802b0f79 0xae01180130946 0x13343b486cd0a51) (w 0x17042d78aa90776 0x33c3c880cb0056 0x15141ab80b911d2 0x151c2a585590f92)) (q (w 0x1efc25287bd0112 0x9c01280130946 0x33452940b98e72 0x111c21e871d018a) (w 0x237c2f3841f0962 0x1ce4013802f0172 0x128c3df84a50f7a 0x1512013c0230026)))))) (q (q (q (q (q (w 0x178c4bc85c5134e 0x1512017c7c50bce 0x17744d385fb04e2 0x2e624a87c512f2) (w 0x151457b80390055 0x2e42f080630b72 0x9425287bd005e 0x9c00984950046)) (q (w 0x32c14a8790805f 0x1704139802b0182 0x151417a88e90bf6 0x237c044854b0ab2) (w 0x12943de8495005e 0xbe01380250026 0x9dc13c86f30271 0x12c425b8a050d12))) (q (q (w 0x18042f385e30972 0x164425d8b148073 0xfdc2a2854f0b1e 0x17844c18add04e6) (w 0xe4026802b140a 0xa4c11180150b32 0x1f143008027005e 0x9400984a50f7a)) (q (w 0x7a42c840278046 0x151417789d105b2 0x542cc80391246 0x1f1430082930446) (w 0x1e9407d8023004a 0x9c07f8739020e 0x8e00984a30f7e 0x17ec16c82eb0e81)))) (q (q (q (w 0x8c24a825f0bfa 0x41c07f87a50e72 0x1efc012802701f6 0x8e00984a30f8a) (w 0x20dc1e282a30b3d 0x1fec3f48357015a 0x2bdc2ac882f11be 0x54c07d823b0eca)) (q (w 0x185425184a505b2 0x1d042fd85b30046 0x4c24a85fd0dea 0x1e7c5dd8826804b) (w 0x252c5c684cf0276 0x1aa44a089190a52 0xd5c1e284590d56 0x2bdc056882f106e))) (q (q (w 0x185410e88df0f66 0x16cc2fe85470046 0x9414084950bf6 0x1ecc0838013094a) (w 0x185400984a30ff6 0xea012c0250046 0x146419a81490296 0x249c18c8aaf0996)) (q (w 0x2c2e1897902be 0x3094359800d000e 0x180401285570ab2 0x1bd40118611094a) (w 0x4c24a85fb0bfa 0x2e03f801a800f 0x3254415400d8dea 0x17344aa830f099e))))) (q (q (q (q (w 0x16cc2cc83c502f2 0x20aa012c3570fda 0x16944778aaf0642 0x9e16c82d501f6) (w 0x32c01381bf00f5 0x1b243db8ac90f42 0x8bc0d9813b00f2 0x14744db82190356)) (q (w 0x9441e85bf0632 0x1fb464987ff06ae 0x18042ab854b001a 0x185430884a3094a) (w 0x17ec2fe85470dea 0x209c28b8a10804b 0xc341ab8955099e 0x151c2af882f02f2))) (q (q (w 0x1fa441b83c502da 0x166c5a48404804f 0x282c28384cd0636 0xae2f381ad0c02) (w 0x2cf442480210f65 0xc8420286a30c8e 0x6b4065802b104e 0x147c57c85e70f3e)) (q (w 0x9c2a8897912fe 0x2b42e18837078a 0x9446f87fb0fd2 0x17f42fd85b3000e) (w 0x185425184a50c02 0x4c24a86f50046 0x1cac03c89d6800f 0x203c20f84470276)))) (q (q (q (w 0x21bc3cf82b70e06 0x41c2d985b9106e 0x8625187fb0f66 0xc8409d818b104d) (w 0x22bc1ab89430636 0x1cac2a880c5105e 0x107c22389790a8e 0x41c010899f0bee)) (q (w 0x87446f87fb0f66 0x1bd401186150946 0x8600984a50502 0xbe04084b7133d) (w 0x178409d85890901 0x3c4bc83571286 0xee2a38601005e 0x1cc0658c6b1195))) (q (q (w 0x5ec0c483090f42 0x250c09d822f1806 0xec3598c9306ae 0xee2a38601020e) (w 0x1ce1da800b0f6d 0xec089800b0191 0x24e456885f700e6 0xa0437a86150946)) (q (w 0x8c3088021094a 0x111c112400b8026 0x128c089801b8036 0x164425b8afc8077) (w 0x1ce300851b0b1e 0x163c10f85db0219 0x97c083892710de 0xc2e1803b00e6)))))))) (q (q (q (q (q (q (q (w 0xb7c24a86f50c02 0xe2f885b305ee 0xecc1908a2f0e21 0x144c2c9882b0732) (w 0x1e8203dc611036e 0x16fc41e8bed10de 0x164449381ab0366 0x1edc083807b0b1e)) (q (w 0x17c400186b30ffe 0xa04010800b0b66 0x1c16f82f305ee 0x184425184a50c02) (w 0x4c24a86f50046 0x101445682008007 0x52c3978711018a 0x2b6418d84cb0292))) (q (q (w 0x133c415851109fe 0xc641e2817912aa 0x20f4493852706ae 0x324c41c87ff151a) (w 0x17142e085c90fda 0xbd42a385fb0b66 0x125437a8003128a 0x4c25184a50c02)) (q (w 0xe01186150c22 0x132c397814d0e21 0x144456c8a531452 0x133c357882b0c8e) (w 0xc641e2895508b2 0x172441e8179124e 0x1fb440f85b30b82 0x1e1ab8a8b01fe)))) (q (q (q (w 0xb2c22c81cd078d 0xc7423c889b11a2 0x23bc1b0863f0646 0xd5c07f806b1452) (w 0x13342d5883c8017 0x116429483bb078a 0x18fc010c8d1129a 0xecc133872f14a6)) (q (w 0xbb43db800b0e22 0xd5c00385fb05be 0x25142a385571926 0x20743b787ed103e) (w 0x2754419400781fe 0x26c45ed89a5037e 0x1edc5ff872f018a 0x9d4176858f12ae))) (q (q (w 0x5bc16f82710bea 0x133c419400b88ea 0x2ad419083c5125a 0x1704285882b107a) (w 0x17e42c789570b66 0x2f5c296407b8ffe 0x1e44a087110276 0xd84355806500d6)) (q (w 0x151c6498357137e 0x12d4259800b00f6 0x18040038475114e 0x3fc25287ed103e) (w 0x4ea003c4a30ffe 0x147403c8595045e 0x11d445384b306c2 0x156464986b3004a))))) (q (q (q (q (w 0x1ffc40f86150c02 0x20ca005c6110946 0x23bc1b08351053e 0xc84115813b00f2) (w 0x255c28e882b017e 0x229c2598a9f0b1e 0x17e42fe85cb08ea 0x1fb440f86010016)) (q (w 0x184425187ff094a 0x95405f8ab48017 0x229c24884b30122 0x128c2528601091a) (w 0x164c0db86b2804b 0x20f203dc2550b1e 0x28f42df84cd183e 0x1fb401285f70b66))) (q (q (w 0xe9c25187ff094a 0x207c300807b124e 0xe4c1ab8832804b 0x190c495888f004a) (w 0x1c440358a290c7e 0x180403d83990766 0x3ba012c4a30ffe 0x1c4406087a10766)) (q (w 0x28a409f8a2b0e5e 0xd5c010863f14a6 0x7e464985f10d66 0x1c00580250a8e) (w 0x1d2c3f687ff01fe 0x185430884a3094a 0x1bec0c98708800f 0x133c0df8c35042e)))) (q (q (q (w 0x1aac4a085290a5a 0x18041e28a2b08b2 0x4ec514835700ca 0x1d6a005c14100f2) (w 0x1162010c28115d6 0xd5c00580258d4e 0x25e4031400b878a 0x206251811300f7)) (q (w 0x204005807b001d 0x17d42f8802f0042 0x151c0fc85570a96 0x1c00c84a509ce) (w 0x1ee00980230006 0x2514044c47705f1 0x22c04440918dea 0x128c04884b11902))) (q (q (w 0xe9c1d68a7c8113 0x2240ba82550966 0xc003860100e6 0x202048c0130046) (w 0x17c403d802f01fe 0x139c0fc85570bea 0x8c00180070122 0x17c4039407b8026)) (q (w 0x29dc3a14073805e 0x18c138841f0132 0x17d42f8823d0e8a 0x2462a381f90a96) (w 0x1d0c37b8c5716d5 0x16a41cc83b30e6e 0x244044825505e2 0x1ec39e873b00e6)))))) (q (q (q (q (q (w 0x6425184a50c02 0x4c0118003000e 0x12cc5d288a680e7 0x1ee46086010bfa) (w 0x22625885ef00b9 0x8f400780ff0015 0x151c2fd85c5001a 0x1ec2ac854b0aae)) (q (w 0x230404480070032 0x172005c00700f6 0x25e423b80210b8a 0x128c25282810036) (w 0x171402e8080801b 0x2c01d801b12f2 0x1ec2ac8557001a 0x4c00380731182))) (q (q (w 0x1e7a003c0030046 0x2fc4159872b0136 0xa743f488170ece 0xd84035870c8017) (w 0x7d40fd882f012e 0x209c005821d0aa6 0x179419b8515069a 0x17bc453899f0bc2)) (q (w 0x11d425884b50966 0x206425187fb094a 0x18c4cf821c8017 0x13342d58836801b) (w 0x11642948b510776 0xd5c468894d1156 0x294c417863f0c82 0x25e43958551018a)))) (q (q (q (w 0x7e4006841f088e 0x206425187fb0bf6 0x362a384a50fd2 0x15442ae80270439) (w 0x209c45581508037 0x32c4fe802b0c82 0x9e28f8af90f3e 0x1c341a1833d0125)) (q (w 0x50451484ff00ca 0x1abc41386470a2a 0xd5c4aa8459099e 0x7d40fd882f02f2) (w 0x25e4013821d0aa6 0x20dc1e2801b12fe 0x16cc2e285c30b72 0x18042a3800b001a))) (q (q (w 0x1fa440c84a30ff6 0xae407b400b894a 0x1e7c386814d006e 0x28ac51480c10e56) (w 0x20ba006c13f14a6 0xd441ab847515ca 0x132a00dc45908aa 0x229c4bf814d0752)) (q (w 0x28a4006872b0e1a 0x20ba006c81914a6 0xd441ab84cd0a7a 0x234449584590b36) (w 0x34223872a804f 0xf14013863f14a6 0x16cc2e185b9106e 0xc040428a2e804f))))) (q (q (q (q (w 0x19ec190870d024a 0x18f441380df0c72 0x14541a6829d0c7e 0x17842f2800d043a) (w 0x229c16f899f0116 0x123425884b50966 0x9c2fb85f908ea 0x1fec40c87e90016)) (q (w 0x1c654874711be 0x128c25286010006 0xe01186150026 0x1e2878a051429) (w 0x101420f804d0bc9 0x1c41681e113c2 0x20ec00a83c50262 0x12943f782230c2a))) (q (q (w 0x4c25180031002 0x1012003c0230c16 0x2274505819f03c2 0xc642e3877500fe) (w 0x153c2a689790622 0x16cc2cd84cd0a7a 0xd441ab8835000e 0x234449588ab08b2)) (q (w 0x4c4300863f0c82 0x20ec00a83c50b32 0x12943f782230c2a 0x4c25180031002) (w 0x3ca003c0230c16 0x48c0a68295194e 0x1cc43d18713088e 0x28ac51480c1009a)))) (q (q (q (w 0x1d34003813f14a6 0x128c40084a50fde 0x88c011860b0026 0x249c26540078006) (w 0x31439881490176 0x12943f780c1009a 0x542cc83110f02 0x182c30a883b0446)) (q (w 0x4c00181310046 0x2364312859a8017 0x18fc1908c0f1256 0xecc3898a29145e) (w 0x1fbc30a883b0732 0x236427f40278c16 0xc6c1908c0f099a 0x1ac495825d0b36))) (q (q (w 0x52c09f87130c7e 0x1e0400580270996 0x166409886010622 0x185441d8015078a) (w 0x200425287ef0446 0x182c00984a30006 0xe2013c0070046 0x16cc01385d90bba)) (q (w 0x20ec00a85990262 0x88c011860b0c2a 0x9e00380130006 0x31401bcc711341) (w 0xe620f84470e62 0x1ac389814b11b5 0x2c3c08c0f04ba 0x9c01c8311142a))))))) (q (q (q (q (q (q (w 0xf142cc8131000e 0x88c30a883b002a 0xc40084a50fde 0x8c30580130946) (w 0x20d44288b2a800f 0x1dd420282e10d3e 0x23644918c0f09ae 0x17842f28a150a16)) (q (w 0xf142cc883b005e 0x128c40084a50fde 0x76463c813a804f 0x8ec26782dd106a) (w 0x191c495859f0b36 0x303c20286a30d36 0x1382017c60b105a 0xac3ba82590976))) (q (q (w 0x173c1fb802f0a1e 0x2c01385b305d6 0x20ec00a83c50b32 0x12943f782230c2a) (w 0x1ee407f874d01f6 0x128c4008007020e 0xc011860b0026 0x17c11880948017)) (q (w 0x1ac03c87130276 0x25e439889d700ca 0x107c25c84b7088e 0x1c07f874d0016) (w 0x20041118131002a 0x1854001883b0fde 0x129425180230c16 0x5e456c40038026)))) (q (q (q (w 0x143c2b38007940a 0x111c219841f0f1a 0x542cc80031482 0xa4c098822312f2) (w 0x14f441a400b932e 0x135c285810b099e 0x292c2c783c5105a 0x166447983870eda)) (q (w 0x96c221841f002a 0x88c4bc83a70866 0x4e4cb82930262 0x164c1c6808d029d) (w 0xe9c00184c7088e 0xa4c098822312f2 0x2b1c3b64023932e 0x151c2a6883514ee))) (q (q (w 0x542cc882d0046 0x2c219825b083e 0x4c411189790026 0x1a009c9970526) (w 0x166409880130a1e 0x88c2198293002a 0x21c09d4007932e 0x1c2b485670027)) (q (w 0x10cc12d841f0526 0x265c111844702c2 0x107c2b48012800f 0xdfc525844702c2) (w 0x4c44bc83a7000e 0x88c219825b0526 0x18642864013932e 0x14bc0f380430047))))) (q (q (q (q (w 0x1a844a68aa10a52 0xf2436086bb0d2a 0x142c08584ef01c6 0x20d426780130b1e) (w 0xdac20f8573002a 0x20b41a887db0ee6 0x1c1bf8a4b181e 0xa4c0988979074e)) (q (w 0x265c111843304b6 0x1db407f89aa8027 0x292c416801312d2 0x1d34003835106fe) (w 0x107c00a85990016 0x25e41d3843304b6 0x265c14981310446 0x290410086fe800f))) (q (q (w 0x1a8c3238a530e72 0x5400180c516a2 0x584219825b083e 0x4c41118979088e) (w 0x1c30589970526 0x1bfc2b4819a8017 0x259c03c806b0ef6 0x1c3058a4b0ca6)) (q (w 0x96c2238161074e 0x4c411189790866 0x2f44cb8293083e 0x11fc00a85990866) (w 0xc221800b0eda 0xa4c098822312f2 0xc3014007932e 0x4e0b387c88017)))) (q (q (q (w 0x19a444786a11501 0x1dc453440278cce 0x16cc3b68399078a 0x2b742f080e10986) (w 0x1c2cc81310006 0x58c267825b0642 0x2c2b280130ace 0x265c1118293002a)) (q (w 0x11fc530876c8057 0x142c2c084c308ea 0x58c00984cf0056 0x2c2b385650622) (w 0x1664098800304b6 0x265c1118293002a 0x285c2614013800e 0x159c4f580d5179a))) (q (q (w 0x1ac47182008057 0xc440158602805f 0x1c00980150b32 0xa4c09880030446) (w 0x185c26e4007932e 0x178463b80138a8a 0x1f340d48790802b 0x1f0c3dd87c70f92)) (q (w 0x20340d487968057 0x200c3eb88071012 0xe430b802a8073 0x17e417880128057) (w 0x20f201cc007178a 0x1bba01dc7cd0c22 0xf1417181011132 0x10e30b880d0e7e)))))) (q (q (q (q (q (w 0x1f1a026c51b0071 0x1f3202fc8070c2e 0x21ea031c8370c2a 0x1fea039c7bd078a) (w 0x1cc30a87e9078a 0x1ce3b180070bd6 0x267c2f282710e35 0x10c00e873880f7)) (q (w 0x10e1ae8808803b 0x203203fcc770bc1 0x14ac47f84cf0c2e 0x228402181c900be) (w 0x1e5c30b87908103 0x251412a8012810b 0x1512043c0070bfa 0x1b52044c21d0c2a))) (q (q (w 0xeec1e28063135e 0x222045c363000e 0x2b942fd808d84e2 0xaec2f44091800e) (w 0x185c3e6409598ee 0x110c1b14097901a 0x18443e4409991be 0x18442a2409b9066)) (q (w 0x184438e40b98d66 0xc2e840bb8e5e 0x3364568400817f 0xac15b82b30025) (w 0x18543e28318819f 0x184439c40d592fe 0x19844bd40df8e96 0x17ec2ac82ed0172)))) (q (q (q (w 0x38646f80070bee 0x3963a386150e71 0x3a639586150e39 0x193c58d823914d5) (w 0xeec03980630b72 0x268431f88d108aa 0x237c23a80070896 0x1b3a077c0e9023a)) (q (w 0x1ce4484810102fe 0x15424c82cd0c2e 0xf7c475800715aa 0x10c0e48475114a) (w 0xf2c12382b480ab 0x7340e2802281e7 0x200c30b87c28047 0x3ce08480f281ef))) (q (q (w 0x55c18383c90d8d 0xffc0d28071002e 0x22ac4b188650406 0x20436886cb0cba) (w 0x15cc47585d30392 0x133c16180f706c6 0x17c1908043012e 0x25c2dc839c80e3)) (q (w 0x107c00388a514ee 0x1ada040c65f11d6 0x4160ef810180a6 0x4262dc85ef1589) (w 0x2c400982b710e5 0x1c46685ab04d2 0xadc00940b191d6 0xa7405880ce8217))))) (q (q (q (q (w 0x15cc47585d30bc6 0x4ec58785650ace 0x33e45083630ad2 0x2bba080c1010f31) (w 0x17d408086590216 0x15940848559158a 0xc00388eb06c6 0x19ac1cf80848203)) (q (w 0x8ec1dd83ff0d46 0x40446685ab139a 0x4242f180cf053a 0x107c00380030ab2) (w 0x15a4587856511d6 0x159c02f865f0642 0x36c01c410186c6 0xa1414c403991d6))) (q (q (w 0x41416c8aef01f6 0x15a42b2816d0356 0x159c02f865f0642 0x50206dc00306c6) (w 0x41611d80fb18ba 0x7a416a82d900f2 0x133c2f980db0026 0x16e42ee8097158a)) (q (w 0xc5e280390b66 0x17c475841f000e 0x4ec2b280430ace 0x36e08083630ad2) (w 0x2d34085c1f1019d 0x36c45080710b72 0x20408085970432 0xcdc1a484370cbe)))) (q (q (q (w 0x107c003830d061e 0x159c02f8b0f11d6 0x15a409d85650086 0x33a038c3630016) (w 0x22ec2fb88b30af6 0x33e1ef8363000e 0x20456a805515a1 0xf7c4758007019e)) (q (w 0x10c2b3805f161e 0xd8c2b4813b0aca 0x211c04240cf9142 0x316c36d85970476) (w 0x177418c80970aae 0x16cc2e185b90bb2 0x23ac00388a1019e 0x10c2b3805f07be))) (q (q (w 0x2c2b4813b0aca 0x1a0a067c07106c6 0x13d40e58077063e 0x19744b18203040e) (w 0x255436886cb0786 0x36e26783570a52 0x462c580111251 0x4c03c87570342)) (q (w 0x263c0f880fb022a 0x1efc45d81170bfa 0xf7c00187bb01b6 0x10c2b3805f01ee) (w 0xdac2b4813b0aca 0x86400383630aae 0x5a403c80108203 0x323c07d81150342))))))))) (q (q (q (q (q (q (q (w 0x22ec08b85fd131e 0x185c3eb80db114a 0x56c122823f0202 0x10c07b83df0006) (w 0x1c2ab836b0aca 0x159c02f81830432 0x461b185690276 0x81c27a838f0a51)) (q (w 0x1b7432e88511282 0x60c008859d0dc2 0x15a409d8847010a 0x10c2b3805f099e) (w 0x4610c83630aca 0x229445d87d30bf9 0x2504294835106ae 0x4411d859d0dba))) (q (q (w 0x25c2ab84cf0b2e 0x16e42ec85dd0632 0xc2d985c50b86 0x17c1ef88eb000e) (w 0x2c2b280430ace 0x46067807106c6 0xd8c2c1857f0071 0x23ac02685968073)) (q (w 0xfbc5ba404d86c6 0x155c56a83190102 0x33c0088039009a 0x23ac003800300e2) (w 0x159c02f8b0f07be 0xd8c00585650086 0x197c5fe801c8023 0x22940e4805506ae)))) (q (q (q (w 0x11d424c84891142 0x17dc026831905be 0x165c2ec83490bf2 0x17c58783df11d6) (w 0x4ec2b280430ace 0x151c4c983630ad2 0x76003800b0022 0x1c01c810b0bf1)) (q (w 0x1b6201cc3630b06 0x212026c1830486 0x22840e4804d0fc2 0x25c26782190276) (w 0x185c382404d80be 0x81402ac06d0f4e 0x32442ce86e10cba 0x8641ef83630476))) (q (q (w 0x197c21b893a80e3 0x19dc1a888a50776 0x258c2978c130b36 0x195432b894d1256) (w 0x211c04281830406 0x4ec1ef800300e2 0x17142d982190ad2 0x16e404b84cf0bba)) (q (w 0x442a3801d0072 0x159c02f88eb000e 0xd8c00585650086 0x2b5427e865e80e3) (w 0x24a41b5837300ee 0xc1c04f823f09be 0xf7c2f5859b0b3a 0x133c10c80f70ae6))))) (q (q (q (q (w 0x70c0ac805f012e 0x4c0d080850276 0x13403881bf0e66 0x10c2d985b90bba) (w 0xd8c2b385690aca 0x151c00e80390b8a 0x1c475800b0022 0x197402a820680ef)) (q (w 0x4c11a80770dc2 0x17c04287330306 0x177402682190276 0x1c47585c50b72) (w 0x442a380390b66 0x15a42b28043003a 0x6fc00583630ace 0x31ec14c404d80e2))) (q (q (w 0x191c02a820702f6 0x32442ce86e10cba 0x133c02688470476 0x17142dc85dd012e) (w 0x7410c80390b66 0x10c09d80110a8e 0x159c2b2856900be 0xd8c47580070016)) (q (w 0x1614005401187be 0x229200ec01106c6 0x4cc02f8097059e 0x23ac0038bbf13a6) (w 0xe61cc83df06c6 0x204026c93300bd 0x1a3c4a68529099a 0xe6445283570726)))) (q (q (q (w 0x1c1d58b410086 0x197c01c857d0a8e 0x7447582fd085a 0xd8c20f83df108a) (w 0xfa45a089b30022 0x1c00182fd0756 0xf7c008884506c6 0x166c42d86e08073)) (q (w 0xeec07d85b3099e 0x11ac23985f70086 0x2dfc1ef8003155a 0x13c04b83b70706) (w 0x23ac00383630696 0xe4c5b9852e80e3 0x10c26783570392 0xd8c00388a103ba))) (q (q (w 0x2cec16e407783fa 0x14bc2ce81bf0476 0x1a3c323894d1256 0x133c1ab83930d2e) (w 0x16cc2ec8a4d0086 0x22942fe80770bee 0x2efc02f84d700e2 0xedc0278383012e)) (q (w 0x1c00e80390696 0x21141cc836311d6 0x76008834507be 0x151c2be8a770099) (w 0x10c216865f083e 0xeac5a089b3114a 0x16ac04b8003108a 0x4417e83e907e2)))))) (q (q (q (q (q (w 0x1c47583df06c6 0xf7c00882fd1326 0x135201cc363000e 0xeac5a08039017e) (w 0x1c00e80550073 0x761ef801106c6 0x441ef8039000d 0x2f4c009403986c6)) (q (w 0x1c2c6822b045e 0x1642026c36311d6 0xedc1c1804d08e2 0x7409d85690072) (w 0xf7c0088845068a 0x4600388eb06c6 0x7600889790135 0x20aa01cc0450075))) (q (q (w 0x443e3861112f2 0x11637a80068077 0x12f402284db0c05 0x11600880070006) (w 0xc3c38b0f0c05 0x1c740638790809b 0x1cbc06387a0809f 0xcc2027c04f0c22)) (q (w 0x6ac0708503000a 0x6fc2b385130b2a 0x29dc29680b90076 0x17ec2a3855905da) (w 0x3ec08382fb1526 0x1a6c4a088d108b2 0xfc4187841f0d3e 0x5e400e8357008a)))) (q (q (q (w 0x198c0268039078a 0x2d044d980c90856 0xfbc18983e9062e 0x4421e8003000e) (w 0x2062e8803a80ef 0x10ac331807713c2 0x3240268039083e 0xfbc1f48b411366)) (q (w 0x4421e8003000e 0x1c42026c313062e 0xa9a03bc6ff0c22 0xd2456c409f855e) (w 0x2b12067c31912e6 0x11d422940db8906 0x1a6c2a388d11526 0xd5c4f08a77078a))) (q (q (w 0xec33180db0192 0x107c003800312e6 0x2e201dc09b0022 0x3860bb817102ea) (w 0x33a07bc4911519 0x2d0401d81790ace 0x13400380e101ee 0x25e401dc0110072)) (q (w 0x234c4f040cf8022 0xd5c1e2881308a6 0x20543fa8a4b08ea 0x33c27386f50fc6) (w 0x107c003800301b6 0x10cc01c804d008a 0xc02067c0110076 0x1c9c3cd80db854a))))) (q (q (q (q (w 0x36c3ce40f78f8e 0x3dc26788f70e52 0x166c2cf823b108e 0x1a8c34d867f1256) (w 0x1e6a06dc2190006 0x1c9c0d580c70532 0x228c06089e114e2 0x36e2b483c501b6)) (q (w 0xa940c1867d0601 0xab40f384de81ef 0x250418082050a52 0x1b8436e867f0cba) (w 0x1e4c423823b0b3a 0x684267806d01ee 0x1c043f3875906ae 0x1c7c3f286e50f7a))) (q (q (w 0x1c2f580db0042 0x8642b4813b0ae6 0x133c61f869a81b7 0x25bc3ee87f90ef2) (w 0xa644ca82d10182 0x8ec3b281ab060a 0x4060f88315108e 0x1c8414880310f29)) (q (w 0x42e5e480068063 0xd4403c819f0301 0x86409d8031157a 0xb7c0f880db0202) (w 0x1764087844706d6 0x2b442d985dd062a 0x17f40228b710ad2 0xb42ab8491128a)))) (q (q (q (w 0xec21980cf000e 0x107c02680110072 0x19c38b40318006 0x107c1908031046a) (w 0x15a409d8945088e 0x43c0f8804516e2 0xec18a8ad10bb2 0x4424885fd009a)) (q (w 0xc600380cf0aae 0xc414086e50215 0x17f456885d9021e 0xc545b28557128a) (w 0x33c24880450006 0xec2198447000e 0x2a2018c04d0022 0x1ebc3cd8243054a))) (q (q (w 0x1c24085806d17da 0x1f1c39382350356 0x43c0f8803114e2 0x15a42ec85dd0276) (w 0x2b445b289450bfa 0xb4248855716e2 0x1c00180cf062a 0x10cc01c804d008a)) (q (w 0xb6008803b088e 0x13942ec88a71271 0x114003802d10fa 0xb6008803b0886) (w 0xc616f833905f5 0x47c37485d709ed 0x16cc001841f073e 0x1bc404f80070bee))))))) (q (q (q (q (q (q (w 0x4401685990032 0x11c029838c8077 0x116407d898f05ba 0xec11d85b10776) (w 0xc6428586270d5a 0x6ec564835709aa 0x4ec01882f30362 0x38402688bd0ad2)) (q (w 0x26c1a484eb0a46 0x4402285990032 0xee003802d0bfa 0x175c14380c30e5d) (w 0x60c01d86ed0cd2 0xc4564809f0de2 0x17dc2d9809b083e 0x6c40dd850b0bfa))) (q (q (w 0x22f42b4813b0a46 0x384026804509d6 0xb42cc80190692 0xbe2018c0070022) (w 0x2e0c1eb82d1024e 0x13422780310192 0x25140228003098e 0x5b426a80070bfa)) (q (w 0x166400c84eb0a46 0xc61a48011005a 0xa6437880cb0319 0x10d4076866300f2) (w 0x6ec0d8813b0062 0x13ac45e85230ad2 0x384026841f000e 0x131c01685990032)))) (q (q (q (w 0xd2400880450006 0x20ac30887c68063 0x144c12a80b88077 0x114018803b0ace) (w 0x251400885990032 0xc6003802d0bfa 0xa6437880cb138d 0x4421a80ed0cc6)) (q (w 0x188c061828680a7 0x1bc40c182070cae 0x8d43d3803b013e 0x6ac0d980530e3a) (w 0x25142fe81f10172 0x8642b4813b000e 0xc42c785670b2e 0x640228003098e))) (q (q (w 0x14e008802d0b32 0xa6417d80c101f1 0x159c04d80531846 0x1e9c0d981ab0432) (w 0x17f40f880b9046a 0x251400885990032 0x4ec2cb8007005a 0x114018858f0ad2)) (q (w 0x19e329896680a7 0x308c11d805905f5 0x16609d8219108e 0x10d43138b3d0cc5) (w 0x3dc103872f0cb6 0x192402c86f118da 0x8d40d980530c22 0x7c401d813b0172))))) (q (q (q (q (w 0x165c2b385690432 0x17f416f80310b1e 0x26c0228007128a 0x4401685990032) (w 0x259c19080808063 0x25cc331841f0006 0x6407089bd0e5e 0x1e4008802d0b32)) (q (w 0x4ec00380310aae 0x194c2b3850680a7 0x3144e2896702f6 0xd244b98663083e) (w 0x4ec0268319067e 0x26f402986110e3a 0x38400380310aae 0x4401685990032))) (q (q (w 0x864511806680b3 0x184438e807900b2 0x26f420f813b00a6 0x25cc331804d0632) (w 0x38400380310aae 0x4401685990032 0x1c6a018c003165a 0x2a2c28985fd03e2)) (q (w 0x152c43e8621119e 0x1140188ab90e0e 0x640708007009a 0xc6008802d0b32) (w 0xd5c34f888f1085 0x165c10c804880a7 0x268c17d81c9016e 0xffc20183bb009e)))) (q (q (q (w 0x163c2b4813b00a6 0xec19088690bde 0x7433180bf09aa 0x111455c83490192) (w 0x120c24884950332 0x3840188475114e 0x13401685990032 0x4420f8007008a)) (q (w 0xc6148bfc803b 0x7446f843d0866 0x114429380070022 0x2e2b7800a805b) (w 0x194c018c615104d 0x112c20f8bbd0dd6 0x7400888df0866 0x2740e7404586ae))) (q (q (w 0x14bc16281e7002e 0x29dc27a804117e6 0x209c23284cf0642 0x2504428888f0fb2) (w 0x234422c892b0d3e 0xd5c1e284010d36 0x15d453b87c6802f 0x2c02280170c2a)) (q (w 0x107c200869f111e 0xb403183c503fa 0x4446f84330896 0xc43e3400b803a) (w 0x112c062800a802f 0x237c22380e90866 0x3a2005c01d0022 0x10cc2258447018a)))))) (q (q (q (q (w 0xb600e801111be 0xf14016816b0801 0x3a4219844b083e 0x4400e88df088e) (w 0x1b42016c00b0276 0x151c266852902ca 0xb403189d317fa 0x111c07484330896)) (q (w 0x237c21e80d50922 0x1c008801d0132 0x2c09d835708a2 0x3ec34e84008017) (w 0xdfc589846f0776 0x133c4f18016805b 0x24ac155859b0276 0x1a8c34d89990c8e))) (q (q (w 0xeec1f08401000a 0x149c4e9817900c6 0xb42fb85d90b66 0x112c22380e9018a) (w 0x474001841f0866 0x10f406a84910016 0x237c00380110132 0x2d410d4031803a)) (q (w 0x4ec4e2830b05fe 0x10042b7817b077e 0x18d445584ff0a0a 0xc8418e8641002e) (w 0x39c09f80e50636 0xc44b780fb024e 0x18c0bc87610bb2 0xb44e985f70bfa)))) (q (w 0x1d9c3ec8817018a 0x112c20f80030c2a 0xc5422380e90866 0x10f406a849106d6) (w 0x149c008809911be 0x1c00e800b023a 0x63 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(1,223),(3,252),(5,14563500123),(6,3189350970522292803213323087728432861092749338),(7,1053941280395296874),(8,1835225),(9,123157383315624),(10,9187523506980705894568),(11,16108011622),(12,136905372737650),(13,7018340193067686975345998424588314),(14,1974489),(15,133605495619799),(16,76473745560083579966652502),(17,168798665395774055638519414805783537401862),(18,1292583126337929242),(19,770065807936048871491173400598),(20,69521425977625283500105928),(21,40213893525861084278548049279834325039),(22,586850682121812655677826064406),(23,43985162911761),(24,14563500097),(25,9187564039927108370641),(26,1121498016336232472),(27,34759975017706601620643862),(28,133057082040434),(29,16644882534),(31,35063091961364546388115530),(33,15705309290),(37,1071953480082833547),(42,123154966372367),(43,508965587872096273),(45,23112771398892043419860047641031556920497897865355),(46,626472924513770030604966666456),(47,15436873830),(48,32342381650910976496066607),(49,16242311282),(52,216198623455789073),(55,76472970819354883301900448),(56,4584379234061878060246405938470926),(57,8855432570759363321939),(59,16644177936),(61,75264635309058111367905451),(62,9187577558973267247304),(63,1121523865598230709),(66,15033876534),(67,72846562344933165650018472),(68,131953476337832),(69,604187283243797592831991406675),(70,1080967826834292904),(72,604187283502151097859270189224),(74,9187523506980705968281),(75,16242180210),(76,16107905225),(77,16644915306),(80,134700644655253),(81,8412728729588269785233),(85,73148203422957272563351750),(86,1139547611231649980),(88,73753441132048876070969516),(89,76473745663681218024767700),(93,16644243480),(94,73148756843296081651089613),(100,16644784218),(102,1292581477406097430),(106,131955624083656),(108,9187564045975697359017),(110,70729023338891939555270714),(111,16644276252),(112,2031845),(113,3837386691975114735630),(114,16107405340),(115,396364600662245401),(116,16107372568),(119,594278020052269551530653450266),(120,851248505401376795),(121,4243192539749424783379),(130,6604632500109654638606),(132,42041886293351530485243108650341007564),(137,981883686357368922),(139,8191345281055344517259),(140,102265051635847),(141,596758434119136656263451410584),(142,16107913306),(148,1121528813870317752),(149,75264192533135705326846096),(150,1292580927314640918),(153,626472924403067048164169752721),(157,1425454),(158,3948013103322346209294),(163,981902378725490711),(180,92918531571846),(188,16242262243),(190,183632468197390),(199,569517102465632822895342714894),(206,4496506894),(207,117659959230487),(210,7302553858654636807934968194465862),(212,163354646046384696539016463816118745096239),(224,7017998479299053705291418459914246),(227,119687788644910898784829456),(235,827014676889547573699134709774),(242,1139543211641249949),(256,19193315345),(266,1292596872448065618),(276,196819561537571),(283,1085496717645291693),(286,810742502202245148),(288,29058318353),(299,9335174030110903435477),(300,1121528813870252205),(303,1139514620849135674),(304,75264524673636264870224048),(317,16107651130),(320,14362820694),(335,1071985917487882413),(341,157236001628185),(359,34760417753075723381899278),(370,8892312527214696603738),(381,16644522042),(389,14942313105852063088706),(403,1139536064882999453),(406,8523395679932774531207),(428,247615514129579596624601300998),(432,481935743770640398),(433,1966304),(439,1630361895557636173),(453,130302598029450),(492,8191340775807120760979),(495,1876192),(526,68916963067816319242567830),(540,3481903),(549,16107880534),(583,252231818856939542),(590,549710667369743574253500448782),(618,15705358563),(619,16242229475),(636,599232499111769452597506064552),(664,8781496958631842013354),(668,503678055741847056802577007229991757496384),(674,98967590600768),(709,216198623455821838),(724,1121528813870096557),(731,8855450587357031080093),(744,16175128798),(775,8633778838621582262286),(783,9335174031210683621558),(784,1139543212648169648),(787,3514655),(803,3547423),(805,14647165200672710262850),(807,1139547611231617208),(809,126458199072832),(815,15034138710),(817,16644751446),(832,1080944184179867760),(834,166029410254886),(837,15052993570294320398402),(841,43985431379982),(873,29059407886),(890,16980418780),(892,5132066196709630097144900849672401),(908,1013428126947156118),(909,1026919682631098536),(921,76473487157030168680571050),(935,139104060121269),(939,80273610948672),(942,8412728729583773425757),(945,1966177),(948,12766200861172085293082),(955,9335151511563212128460),(1042,747786514375139103323181146126),(1067,8966117539901095993546),(1068,61484056457401133789705074582578061410),(1071,5132066196709925290091024949665992),(1073,157236270161934),(1074,11142315338119512449038),(1078,999917328803635350),(1085,995363693812990016),(1086,1139543212648366288),(1091,1139543212648317130),(1094,75264635367611505405755596),(1095,3481935),(1096,8892344075504450085024),(1097,15033630744),(1099,10469777436),(1101,3416379),(1102,1121528812863414441),(1103,9335052420824926757018),(1104,15033909306),(1106,15034171482),(1107,1139536065151606984),(1109,3449175),(1113,139104597278893),(1124,16175054894),(1128,3416411),(1131,76473745654665222811222200),(1134,1139547611231748312),(1135,2031856),(1136,2744607),(1138,1121523314298642585),(1141,2031840),(1142,76473745663669672883962008),(1143,40686628061198),(1150,999920078253801619),(1152,1008926173768187931),(1159,9039904513996642492614),(1162,1071985917487980717),(1164,3449203),(1171,1085492869623087313),(1173,3416435),(1179,61484137663793644405439341881795108962),(1180,1139544862318485724),(1183,8191345281055680061587),(1184,3481963),(1186,139104060407989),(1187,15772401839),(1188,11585073225236054728730),(1190,3416427),(1192,1103514963975757970),(1193,247615514018863101733507317766),(1194,35063092006408789468790858),(1197,1080959577744744497),(1200,626472924513770026206316077244),(1201,3449191),(1204,8929282601297611768013),(1207,999919527894032538),(1211,564568668109027016408521334934),(1215,1080980472493310064),(1228,119311374540934),(1229,1139544861244612796),(1231,136905573990569),(1239,1099011915513651410),(1241,8634076146574324023500),(1242,252231819058135054),(1247,1558304301117038621),(1253,1558296054712647739),(1255,43985431347217),(1257,1139547611231781084),(1259,4243161012903637884942),(1265,1044962122311188655),(1269,8486502191785355919560),(1270,999917878962176135),(1277,16175161566),(1279,1067476821644869837),(1280,616567892931513989629069721816),(1285,9187550532427432263849),(1287,15772475614),(1288,8781695141208057888968),(1290,1121530463808970968),(1293,9187514500331140169928),(1294,72846340947976033335107729),(1295,15772401710),(1299,1558296054712582203),(1300,19193348113),(1302,8302034751047320412305),(1303,43985162944529),(1304,85217520435217),(1307,9335151509363786260680),(1310,8781713157805590659276),(1311,1139544312227045589),(1317,1121528814205984976),(1318,1139543212648366256),(1320,62127373238289),(1321,1288079527045734425),(1323,1878060425422848074),(1325,1139543212648112304),(1329,1292583676697788442),(1331,9335052420825128337562),(1332,1504261105521393734),(1335,111834825837855774541103186),(1336,1035926881885814886),(1338,76473450493254742402875596),(1341,626472924366164552817562976456),(1343,999920078252826699),(1345,999917878961135639),(1347,1612345848116297815),(1349,1139543212648267957),(1352,2744641),(1354,999917878961135687),(1355,1085494518957662409),(1358,1085498367919333575),(1361,1058473471284658342),(1368,8966180598543021744346),(1370,76473487400253688167137481),(1374,73148203431966121018425546),(1376,8929224050653896777929),(1377,73148535482366097423524041),(1378,599233709365916789913845137612),(1384,1139544862318362829),(1391,9335174029561080512725),(1394,9335124487215729164461),(1395,1139547610493149365),(1396,1139539913106481325),(1397,1139547609687875765),(1399,8929070911221921120426),(1401,1121529912375042229),(1402,1085495067303846033),(1403,1139539913106366621),(1404,1121523865061089449),(1405,1121523315305275561),(1407,9335174030111171870889),(1409,76473450479742294387597524),(1416,157233853972505),(1424,1139544862318100653),(1426,626472924476876542457144828104),(1430,16175055023),(1431,851282596570955932),(1438,157236001693710),(1445,1666466560019677234),(1447,1121523315305160857),(1448,12618090910408166268950),(1453,9335174027911947329752),(1458,76473745596118427655340192),(1462,252231819058159630),(1463,157236269916174),(1467,76472970805842434749694106),(1477,13651113095330943262802),(1479,62127104802833),(1482,9187577545776375971992),(1483,846779546162536602),(1490,9187564047075276095689),(1494,1504258906229702670),(1498,67103352950441142543122578),(1499,1026944424327389329),(1503,1121528814205984944),(1504,9335137998014611275949),(1506,1139547610761617589),(1509,42041886290874138732861956557236347024),(1510,72846193360510996046348500),(1512,1139547610493419701),(1514,1558304301117038618),(1516,4908912643605202259445476209877192),(1517,481935743770910742),(1519,95664424280103),(1522,7018260929841785696351109249458205),(1524,131955691233424),(1525,8597218688323234226386),(1528,1139547609419391129),(1534,76473745663672971553325268),(1551,13651113095330339184727),(1557,1080992019110305960),(1559,8191345281055143190685),(1565,136903225057464),(1580,1288149350664855566),(1595,16443506869),(1600,16711983320),(1601,100953940049925980071526414),(1620,1080983767806246939)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1091260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5ec09d81cb0d09 0x141421c80010ade 0x194c321868b09fe 0x4fc18d8323063a) (w 0x3a420f80c501ce 0x1d543e1836b088e 0x149c0bc80310f76 0xc05e85f70bb2)) (q (w 0x354248800b023a 0xf240038099087a 0x10cc2258063077e 0x33400e801111be) (w 0x25bc07d80c5027e 0x111c074844b083e 0x10f4001809901aa 0x237c219800b023a))) (q (q (w 0x4ea000c011003a 0x24ac155853913c6 0x1a7c34d86471282 0x107c06284010d46) (w 0x5e422380e90896 0x10cc05e85f70bb2 0x10f406a84910006 0x237c00380110132)) (q (w 0xf840028999003a 0x2af400083bb08d2 0x35424884330006 0x4404c88df087a) (w 0x1c005811d0a4e 0xb2000c01d0062 0x47400089d3018a 0x112c20f80030016)))) (q (q (q (w 0x124422380e90866 0x26446f843d01aa 0x60038011003a 0x4744eb8079143d) (w 0x15444e9806312d2 0x107c0018615105e 0x111c07484330896 0x237c21e80d50922)) (q (w 0x400380110132 0x3c401b4005803a 0x18c4b487bf018a 0x1f242a889d30bfa) (w 0x3542488001000a 0x111c21e844b01d2 0x7446f80990866 0x1c2f5841f0022))) (q (q (w 0x12540a584c48003 0x1c743ae8454800b 0x1a6c32388d114a6 0xc1e28b510d46) (w 0x39a005c0ff0f8a 0x28b428a80e90ca6 0x41b183fb11be 0x283c3bb40118006)) (q (w 0x229c51b807d13fe 0x18c46e85b90022 0x1407280ff0016 0x237c00080070006) (w 0xe4a005c7c506c6 0x22ac447840106b2 0x19043218323063a 0x460358143005e))))) (q (q (q (q (w 0x1f0c00586ff0746 0x2b92005c7cb0eaa 0x39402b87c90ad6 0x130c262837b0292) (w 0x2d3c45380d50a8a 0x1ac167801711ca 0x1f141b180030746 0x193c0318bf10f96)) (q (w 0x1c7415c85e50b86 0x32c3c88001018a 0x7646f80070016 0x1bfc0518a2d114d) (w 0x2c062871d003a 0xd8c00080070006 0x13bc00b400b8f8a 0x2ff42bb8a0f099a))) (q (q (w 0x1f240318075072a 0x2f6c5f2835907fa 0x258c4478a271396 0x1904321827b11a2) (w 0x31452980ef0c7e 0x123419b8a2d01d2 0x1d8c2f58475114e 0x1d543e187c511be)) (q (w 0x2c1fd84510f96 0xd8c00280e501fe 0x7600180070002 0xb62f2899f0121) (w 0xd4400b80318ad6 0x4f41c98bad0f92 0x130c5db85c30732 0x190c44780c511be)))) (q (q (q (w 0x7405180e914a6 0xd8c00280e50f8a 0xde00180070002 0x1da422c83510121) (w 0x22c2b785e5133e 0x1c2e184510002 0x1e409d8adf11be 0x294c31f88d1006e)) (q (w 0x28c1d48bb701d2 0x39407f801d0986 0x40038003000a 0x763e2836311be) (w 0x2d3c5728bf10111 0x1f2432983510ad6 0x15c5c7814f14a2 0x237c003812101fe))) (q (q (w 0x7437f83fb0f96 0xd8c0018001098a 0x1ac423e8454806f 0xd4c4a9864b0206) (w 0x106468888f0726 0x18fc32183fd0646 0x10942108143005e 0x3940a480e9018a)) (q (w 0x17ac00184c5006e 0xd8c3b18001000e 0x2c3dd87550f86 0x1bfc03587cb0746) (w 0xff45314037803a 0x39407f8b8f16de 0x1ac01b8475092a 0x1c005801d0dfe)))))) (q (q (q (q (q (w 0x1f22005c7cb06c6 0x1e4267813b128e 0x191c48c81410b36 0xc22a86af0d52) (w 0x162c09d401d81fe 0xe540df856d0af2 0xd4403a8543147a 0x2f5422b81c10f92)) (q (w 0x18fc32188d1111e 0xeec20b80c1027e 0x17842d985ef003a 0x5c18d834101fe) (w 0x2ac072806309ae 0x125400f83371586 0x11d4453848d0922 0xd8c00080070006))) (q (q (w 0x1f2c3aa87c30f8a 0x237c005844b08a2 0xde2b58090803b 0x170c3e483510061) (w 0x223c5db8a690722 0x4fc5c786430dfe 0x30418d833d0666 0x1c20b841513da)) (q (w 0x2c22587cb0f8a 0x74261839911be 0x3fc1b180030002 0x237c000802c8063) (w 0x2edc5a7814e805b 0xb42e285c30a8a 0x237c003856b15ca 0x426284c30f8a)))) (q (q (q (w 0x193a016c3630006 0x2ac38c804581d6 0x1bfc0a78b8f0636 0x1f2c3e28007176e) (w 0x237c005844b08a2 0x400e84c50986 0x3fc09083630006 0x11641a8802c8093)) (q (w 0x1d5a026c4510ed2 0x4ec0c984fb0096 0x1e43c8841b065a 0x4fc0a08b110182) (w 0x3a402686af0c8e 0xf442f0808f029a 0x1242e18be915be 0x48407f80310776))) (q (q (w 0x237c005844b000e 0x400e84c50986 0x30aa018c3630006 0x193c46e8a0f0376) (w 0xd5c18d87c90156 0x1f2c0038a51145e 0x237c005844b08a2 0x1bfc2db84c30732)) (q (w 0x131401880e50296 0xd8c0018001003a 0x17f44ff80d48093 0x12407880ad1582) (w 0x130c01880e50b6e 0x1144005844b003a 0x400385eb0006 0x273a005c36311be))))) (q (q (q (q (w 0x2edc4bb86ff0182 0x130c1cc87c5079a 0x11bc1a8846d0002 0x31401a401d8006) (w 0x1a5c3238201167a 0x1bfc61d806b0726 0x1f1446f8bb701aa 0x130c1bd83510732)) (q (w 0x17ac3b1800b10f6 0x40018363000e 0x17944cf808c8063 0xc42e18a671166) (w 0x237c000801d0896 0x1d8c43d846f06c6 0x1c005811d0bd6 0xb453d401d8006))) (q (q (w 0x1c00283af0752 0xd8c26187c511be 0x29ea016c0010006 0x274c30f834713fe) (w 0xb45f483e111ba 0x11a405784050ca6 0x1c3e288df0776 0x400183630986)) (q (w 0x5345ca40358896 0xc42e18be91336 0x47446f803508d6 0x1904455844b0986) (w 0x2c43d84c5027e 0x400385eb0ec6 0x7407d83630006 0xd9c5078ade806b)))) (q (q (q (w 0x237c028837b0062 0x1d8c005887b0986 0xc1b180070bd6 0x1512024c01d0002) (w 0xf842dc8af31166 0x194c0168afb17d2 0x11ac47e83bb080a 0x190445580350092)) (q (w 0x130c08e88df027e 0x17ac3b1800b10f6 0xd8c0018001000e 0xb6225801d01f6) (w 0x2fa432780311579 0x1c743c880a30572 0x112c01680c50196 0x130c08e87c511be))) (q (q (w 0x17ac3b1800b10f6 0x40018363000e 0x53c0888756805b 0x2d2a018c0d301ae) (w 0x49c13d85fb0486 0xd8c00084c5185e 0x1c001846b0776 0x167c121827a806b)) (q (w 0x1d5c2d980d5022e 0x3ac06885e51876 0xc43c88035029e 0x18fc18d892b0836) (w 0x2edc37f8a29145e 0x215c1dd83cd00c6 0x1f1446f846b11fa 0x13142618399023a))))))) (q (q (q (q (q (q (w 0x17ac3b1800b10f6 0xd8c0018001000e 0xc6016801d01f6 0x105c4f680a70ead) (w 0xb4018805108d2 0xc005811d003a 0x11420d400b8002 0x6c044401d8156)) (q (w 0x5c1ac856b169e 0x112c1908323063a 0xe4c1ab882f003a 0x190c18d88d1111e) (w 0x1ac5b78a2f0c7e 0x1c345f480e51952 0x1c051814917e2 0x206440b876711be))) (q (q (w 0x130c1cc800b0c2a 0xd8c0018001098a 0x1084020401b823a 0x4431f864307fa) (w 0x31403581210402 0x1d8c00385eb029e 0xe6440b87d90ece 0xc00084c50986)) (q (w 0x6c074811d06c6 0x1854386831d0646 0xdc41740118016 0x234422c835106ae) (w 0x294c2f2899f0c7e 0x39465485c30116 0x4400283a9176e 0x237c0038321002e)))) (q (q (q (w 0x130c00586151032 0x4741b180030002 0x294a008c01b01d2 0x2b7c04580c5025a) (w 0xea45db80e50b86 0x130c46f8007000a 0x761b180030002 0x1c34016c0c5005d)) (q (w 0x185440c8011003a 0x426183990016 0x3a408e83630006 0xbcc13d40118036) (w 0x53c5178137020e 0x274c1f180a5015e 0x105c1dc89ff070a 0xe6446f800710da))) (q (q (w 0x1fa400d811d098a 0x2c30a870d0022 0xc1b184c317d2 0x304017401d8002) (w 0x130c1cc870d003a 0x18541b180030002 0xbc4044401d8016 0x237c0038aeb0bf6)) (q (w 0x9c42a98088805f 0x1c2fd85f714f6 0x170c2f2899f11be 0x1c1d783a9176e) (w 0x4261881911be 0x222018c3630006 0x23b457982b703f2 0x2ac32789d3015a))))) (q (q (q (q (w 0xc45f4801d0636 0x1c00d80110fd2 0x130c005861511be 0x461b180030002) (w 0x1a0445985db00b5 0x1c15980d70112 0x130c40c8bb711be 0xc00084c501d6)) (q (w 0x9c44cd401b86c6 0x28c4237401d8b8a 0x106c018c9770636 0x1c341cc83d90036) (w 0xc2618819176e 0xd8c00586150002 0xc438c401b8022 0xe6400d82bf01d6))) (q (q (w 0x20645db870d098a 0x185400080030986 0xd8c008801d0016 0x2eb200dc00711be) (w 0x5c03683011522 0x251c507813b12b6 0x2ba4072827b05c6 0x2af41bd8ac515ee)) (q (w 0x22cc2dc801b0896 0x237c14e801d0112 0x1c3400380110732 0xc2618819176e) (w 0x2c30a83630002 0x34c4a4879e8037 0xf431f80f51136 0x9ec0a781191452)))) (q (q (q (w 0xbdc17880fb0142 0x17f42378abd05be 0xee404489ff06f6 0x179461d80630b8a) (w 0x131446f801b0c9e 0x2edc38680070022 0x400184c31032 0x6e005861506c6)) (q (w 0x45c07a80d102d1 0x23f455e82f90142 0x27fc1bd85fd08de 0x179c61d81bd0772) (w 0x13142618149057a 0x5b40b783630006 0x1c000899f0b72 0x53c262401d91be))) (q (q (w 0x130c40c8bb7003a 0xc61b180010006 0xe4c06082410d2d 0xde035835112ee) (w 0x24ac06b80350f3d 0x5a418d863f0836 0x3ec0888a2f1452 0xc401b846f11fa)) (q (w 0x2edc38680110732 0xd8c00184c31032 0x16e4031800b0c2a 0x1c000801b133e) (w 0x251c5ef403191be 0x5c1908027050e 0x6b43cf8aa3018e 0xd1c61d8af9053a)))))) (q (q (q (q (q (w 0xdec4bf8ac5067a 0x3a4018844b157a 0x6c4cf85b9003a 0x185440c88df176e) (w 0x426183990016 0x1c00883630006 0x267c0178b2e8037 0x170c4cd88b30bca)) (q (w 0x1c001801b0b6e 0x441b188df0002 0x5c26681a48023 0x16e44d785ab0d8a) (w 0xd4c031830b0646 0xeec03983bd06b2 0x26fc22a8457105e 0x18fc32088d112c6))) (q (q (w 0x42258ca9001a 0x1f643b388df0ba6 0xcdc2468475102e 0x2c30a8819114e) (w 0x12540728483023a 0x3600383630022 0x1d432581c70729 0x223c22b81c106a6)) (q (w 0x18fc321808311a2 0x304075813f029e 0x1d8c1dd83c3083a 0x11d440b87d90ece) (w 0x18c08e83370922 0x2ac1a085e70636 0x2b045b28001091a 0x206400688a7003e)))) (q (q (q (w 0x120c65488df0006 0x4424a800b0c2a 0x28f200dc00706c6 0x133c09d882f0ada) (w 0x24645b7859b00f2 0x115435786a90c8e 0x124423a8ca90036 0x18c24a80e5023a)) (q (w 0x16cc56184d7002e 0x2ac1a085e10bde 0xc2468483003e 0x185440c8363114e) (w 0x446f800d0016 0x46a005c0070022 0x2fac2f0400d8bde 0x22440374011942a))) (q (q (w 0x2f342ed800c802f 0x320400188d7124e 0x1c2e185c50002 0x6cc134871a801b) (w 0x98416c82d70bd2 0x156445385f50a32 0x155c2a589b28037 0x16cc2678954803b)) (q (w 0xf8454b85e100be 0x25c0218547061e 0x23ac00088dd02f2 0x155c1b3800906a2) (w 0x1c2004c0070a96 0x16442b4813b00aa 0x7c426b805f0b2e 0x122457a85fd0b52))))) (q (q (q (q (w 0x23ac00088dd061a 0x17cc2f04027800e 0x170c5ec83dc805f 0x193a01ac5f70063) (w 0x23ac00080070162 0xdf406c8086806f 0x159429e8a7506f6 0x249a01ec8eb000e)) (q (w 0x2ad2020ca4b09d2 0x11624188a70982 0x21ec00f8ab50c1d 0x11d424188a70982) (w 0x38400b84ab0bd6 0x1c000800b11d6 0x243c49c40498006 0xe4c1ab804b8136))) (q (q (w 0x28bc321831b111e 0x1c06480ff16de 0xe640708bcd00d6 0x2c00080030986) (w 0x2384514404d91d6 0x2ddc1a880fb0726 0xeb402683cd08d6 0x1362618bcd0732)) (q (w 0x1bfc39c806b0092 0x38400b814d0292 0xc00380010016 0x1343a5404f91d6) (w 0x1844388806b0292 0x38400b814d009e 0xc00380010016 0xd8404d404d91d6)))) (q (q (q (w 0x32400f8ab501fe 0x11d424188a70982 0x1c443a5806b009a 0x5240a6804f0c22) (w 0x2c47580e1002e 0x13600180070002 0xd8430880ff0e95 0x287409d80790092)) (q (w 0x2ad4055809b0682 0x1304064801f029e 0x120c2468495114e 0x23ac070801708ea) (w 0xc00380010016 0x15f42fe401f809a 0x12a024c2f30c06 0xe4c1ca83570636))) (q (q (w 0x2f344318643111e 0x53c02482fb0732 0x130c07080170766 0x23ac026801f0002) (w 0x12600180070016 0x227c00e81270bf9 0x1ac02480c9079a 0x2f341d9814f00ee)) (q (w 0x5c026801f0986 0x400588eb01c2 0x1a4a00fc003000e 0x11ac5bb835101f6) (w 0x12e508803a8093 0x198c07d8a2f0642 0x5e41d98077003e 0x161c2be893907a6)))))))) (q (q (q (q (q (q (q (w 0xeb402483ed0bee 0x5c26089270732 0x1c00088eb01c2 0x12a026c00b0006) (w 0x25344958937099e 0x11bc1a883930d1e 0x26c2be8587009a 0x24e42fb803902f2)) (q (w 0x7c02483ed07a6 0x5c26083ad0732 0x249c00180070002 0x12e47580e10016) (w 0x31405d814901bd 0x136475814316de 0x16cc2668c1f0071 0x152c49c8a75147e))) (q (q (w 0xd5c01d809b0ace 0x24ac4478393175a 0x324026863f0c86 0xe9c26089270096) (w 0x23ac07080170732 0xc00380010016 0xea01cc01f0cc6 0x2ac428584cd150e)) (q (w 0x15940228b0314ea 0x258c248848d0a96 0x120c064804d0c82 0x7c33180390986) (w 0x2c47580e1002e 0xee00180070002 0x183c4df86110e95 0x18fc468803b0136)))) (q (q (q (w 0x120c24a80c9009a 0x5c01c84c308ea 0x400588eb01c2 0x7c3318003000e) (w 0xe2c02385308073 0x3245ed809305f6 0x3141a685f50136 0x188423a8483114e)) (q (w 0x130c05d85950b26 0xecc002814d0462 0x1ac09d80770ad2 0x198c01c806500f2) (w 0x23ac0708017003e 0x2c00080070006 0x1c1430b86fe800b 0xc03c88c8803f))) (q (q (w 0x2d6c2cb40398016 0x8cc11a80148077 0x121c18c85190076 0x1424183df0912) (w 0x5600380010016 0xc6428c812b0075 0x120c1ef8489090e 0x1c000800b000a)) (q (w 0xac4504047802a 0x174c005857315de 0xaac38a402b800a 0x258c31388590e76) (w 0x196c06080fd1256 0x1a42c586550cae 0x400181c910ca 0xb62025c4cf0072))))) (q (q (q (q (w 0x12c45082d5020a 0x179c14e802b0572 0xbc0f48b210b66 0x17c267804702e6) (w 0xe4001813b0ba2 0x21f402180970916 0x146401d821911ba 0xf7c24484870632)) (q (w 0x7c000800b000a 0x560038483002a 0x542b48b5b1749 0x122424383190a32) (w 0x14000800b07be 0x197a00ac0070906 0x123c06080cb10da 0x30ec14e80030306))) (q (q (w 0xc84016402b800a 0xeec10a8200805b 0x197c20d84150182 0x21415c8893005a) (w 0x17c09d84cf0056 0x16445df80430ad2 0x237404b800314b6 0x16cc61d833d000e)) (q (w 0xe641d8801f0bc2 0x4002800b0a32 0x7c2c28602803f 0x146400a85e10bde) (w 0x122424383df0632 0x2c00080030906 0x2b1200ac007000a 0xc3418780b313f6)))) (q (q (q (w 0x1400a80070006 0xc62015c00b0002 0x4c2e18559004e 0x5437a8ae70bc2) (w 0x4002889d000e 0x4cc03840278016 0x143c2c3805f09ae 0xac0248b25004e)) (q (w 0xc01c80050016 0xe6400380150dea 0x28542dc8950805b 0xd4402f88fd08d6) (w 0x190c4478393175a 0xe640168085167a 0x1400580010006 0xfec00a80070072))) (q (q (w 0x21f42ab8108805b 0x285412b850f1496 0x101453f8396805f 0x190432188ab111e) (w 0x23ba023cb3d0196 0x11ac5bb835101f6 0x12e2a5885e8093 0xd4436186d308dd)) (q (w 0x10c26780e309de 0x2c9404b84d70096 0xac013850b0092 0x17c1908047010a) (w 0x41fd802d005e 0xc01c80050016 0xae00380150dea 0x176c00982f109f1)))))) (q (q (q (q (q (w 0x155c56885fd128a 0x2fac1e68b250632 0x5437a80270a1e 0x2c5968001113a) (w 0x9e0038003000a 0x17f40f8801f0b2d 0x146457380130ab2 0x2c000889d004e)) (q (w 0x197c00a8007000a 0xd441cb401f8056 0x3ec20d846f0636 0x223c0a181410182) (w 0x9e37086dd0c8e 0x1c459899f0025 0x221c021402d8002 0x13342e8805f099e))) (q (q (w 0x2c00380030b36 0x1794138802c805f 0xb600080070bf6 0x17c57f84cf0085) (w 0xc17885d10026 0x140058001000e 0x26d4541859e808f 0xeec49f8bb48093)) (q (w 0x11c009859b057a 0x12412188a105e2 0x9c00f8085053a 0x16cc00180010072) (w 0xb42dc80970b8a 0x1c00a802b0cbe 0x2e2c021401f800a 0x17c26b804b0776)))) (q (q (q (w 0x179c094851917d6 0xe401386f50016 0x25c2d980030002 0xac32f802d0b72) (w 0x11e0028007002a 0xc641dd8009005d 0x7c2fe8557003a 0x16e404b80470bb6)) (q (w 0x9c01685b30b86 0x2c000802b0cbe 0x1bd40018039000a 0x2f32004c007002a) (w 0x1bd400484c30df2 0x40038003002a 0x320a004c0050016 0x170c3218939111e))) (q (q (w 0x130c5e68b3d0732 0x17c3fb87e50f36 0x5c400480390006 0x2c0038001113a) (w 0x52439a4015800a 0x67c04280ff098a 0x50c59e8141028e 0x227400480390006)) (q (w 0x76002800b0002 0x21f445283570085 0x2eb41cb83990986 0xc8400e8643111e) (w 0xe400080070006 0x14005851b0012 0x170c1d98bca803b 0xa045e684c3098a))))) (q (q (q (q (w 0x400380030cbe 0x14005851b02e2 0x282c57f8178803f 0x9e28d88dd0ace) (w 0x9c00f801d0029 0x1c000800b000a 0x50c4708396802b 0x21402180c306ae)) (q (w 0x2f34449831b114a 0x179c2e182bd0156 0xc00a8aff133e 0x22740b880090072) (w 0x4005851b11ba 0xea00ac007000a 0xa42f38ac10366 0x76013851b11ba))) (q (q (w 0xe4c0eb800d1149 0xe640a18643111e 0x6cc15e8597033e 0x2bfc4cf85e70bde) (w 0x9c44e851b0072 0x140048015003a 0xc00380010016 0x560f28012801b)) (q (w 0x151c31f84cf14ad 0x17fc1ab8863012e 0xbd402188a1015a 0x4c63b8a8b15d6) (w 0x1c28781e500be 0x3401c80050016 0x1fa00ec009114a 0x1c00e80150002)))) (q (q (q (w 0x5600680050016 0x14bc1b782290045 0x258c19280f30a52 0xd8447784cf129a) (w 0x25c31f8641033a 0xd5c01b8c59020e 0x2bac02184d51142 0x17ac0b98c771516)) (q (w 0x229401c8573000e 0x17c28580150012 0x76002800b0a1e 0x38c32f803513d5) (w 0xf40218357099e 0x15644e9809709ae 0x143c02f801d0026 0x1c001850b0a32))) (q (q (w 0xe4002800b0002 0x7600488a5001a 0x229407f88971201 0xf14055865e803f) (w 0x23bc18d84590047 0x237404b88a50006 0x1c0028001003a 0x7c0a0863f11a2)) (q (w 0x5601c8009002a 0xd441ab8bc10085 0x1c2f085c3002a 0x2294002800b0002) (w 0x2db200ac01d0012 0x214450829d0486 0x2b9c57585e91126 0x540098c77012a))))))) (q (q (q (q (q (q (w 0x1c00e88dd012e 0x3401c80050002 0x1400085e0802b 0x150448a807a803b) (w 0x159422b85f906a2 0x18fc02188d10a96 0xc9c00f814106c2 0x4003801d0a32)) (q (w 0xf7c01c80050016 0x5423a8009114a 0x8dc1b08042803b 0x2c1938319003e) (w 0x2445283df0072 0x4c00a85c308ea 0x1c002801d0b8a 0x8c01f401f801a))) (q (q (w 0x2a7414f84cd06a2 0xc2b28a4d007a 0x11d400488a50002 0x542f785c30b66) (w 0x25c00685c50026 0x1464003801d0b72 0x8e0058005003e 0x197c5608b970075)) (q (w 0x17c267803f078a 0x16cc00080030ba2 0x342e280130be6 0x2c00f8519012e) (w 0x14003801d0b72 0x41c45080fb06ae 0x11d4011804306c2 0x244528039002a)))) (q (q (q (w 0x133c1e280608027 0x1ccc0c7828101ba 0x3ac15c829d093a 0x8ac0a7813b0bce) (w 0x11d424a823303d2 0x22445e6803b04b2 0xc1878519075a 0x642cc80390002)) (q (w 0x5d40b980050026 0xd5c293800b000e 0xd8408380dc802b 0x17f40f283b305e2) (w 0x400188a70986 0x15640ba80130072 0x54293800b000e 0x17dc2e18bcc802b))) (q (q (w 0xc00a8475003b 0x5d400280130002 0x5600580070ab2 0x10e439988250f61) (w 0x4ec321814f0572 0x86411981e911ae 0x1d1401d856916de 0x11428c8259174a)) (q (w 0x123424a88a7124e 0x1400c85990072 0x156400a801702e6 0x4005801302ea) (w 0x156400e8003000e 0x4003800302ea 0x5600580050026 0x3c00fc27111ad))))) (q (q (q (q (w 0x2f342e189390bfe 0x161c5e8800e8047 0x1bd401140278a96 0x2052011c4c3004e) (w 0x235a013c4e510fa 0x9c022800f0e9e 0x8c24680330992 0x139c2f7888c801f)) (q (w 0x8c2468491001e 0x6c39b400f8b32 0x3ec07f81070afe 0x17bc28c83610076) (w 0x249c18c8475092a 0x6e2ab84e7179a 0x4c2e1848d1401 0x1c000800b000a))) (q (q (w 0x54007801b0006 0xe400680130032 0x1c000800b000a 0x24ac537401b8006) (w 0x38c1cb850b0d1e 0xf141ab84cf0642 0x41c01288628047 0x29c45e287ae804b)) (q (w 0x285412b8040804f 0x11d400880208053 0x941b083bb078a 0x29c401385c5020e) (w 0x6400783570052 0xc01c800d002a 0x2c00280130036 0x23ba008c0070002)))) (q (q (q (w 0x41c0128281152a 0x4401183570586 0xc0068015001e 0xe400580130032) (w 0x960038001000a 0x11d4447817d0985 0xd5c0a083610c86 0x841d68a1a804f)) (q (w 0x4401180290986 0x3400a800f0036 0x2c00980190006 0x1c00080050072) (w 0x8f45e287368023 0x17fc1d680308043 0x125412f84c30022 0x9401380ff0042))) (q (q (w 0x54007801b0052 0xe400080070006 0x642cc800d0012 0x3e00580050026) (w 0x1714261801f12c1 0x1fd400285c500ba 0x2c0098009001e 0x4600180070002)) (q (w 0x1e5439981a90f51 0x4ec0a7829d0572 0x15a417281e911ae 0x14645d2803b0ff2) (w 0x125445384c1008a 0x642cc85d30ae6 0x1fd400b87f30faa 0x156401487f70006)))))) (q (w 0x4c00680110226 0x1c000800b000a 0x156400e8009001e 0x3c3fa80110226) (w 0x14004800d0026 0x400380030016 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h64 h79 h95 h96 h97 h103 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1091260 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4132,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1141,(R (R Z2193 u47 47) u59 59),(R u127 Z3260 127)⟩,⟨(R (R Z352 u79 79) u103 103),Z1349,Z2357,Z3620⟩,⟨Z628,(R (R Z1627 u16 16) u31 31),(R Z2642 u123 123),Z3907⟩,⟨Z934,(R u98 Z1942 98),Z2891,Z4025⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4151,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1188,Z2227,Z3328⟩,⟨(R u65 Z437 65),Z1397,Z2380,Z3722⟩,⟨Z671,(R u39 Z1763 39),Z2696,Z3930⟩,⟨Z970,(R u39 Z2020 39),(R (R Z2938 u59 59) u61 61),Z4048⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4167,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1247,Z2265,Z3463⟩,⟨Z512,(R Z1446 u96 96),Z2476,Z3791⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1828 98),(R Z2750 u125 125),Z3954⟩,⟨Z1025,Z2068,Z2998,(R Z4070 u96 96)⟩⟩,⟨⟨(R Z296 u66 66),Z1287,Z2307,Z3572⟩,⟨(R Z587 u16 16),Z1501,(R u34 (R u18 Z2561 18) 34),Z3841⟩,⟨(R u82 (R u65 Z862 65) 82),Z1898,Z2804,Z4000⟩,⟨Z1074,(R Z2114 u97 97),(R (R Z3118 u123 123) u128 128),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4136,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1155 u31 31) u55 55),Z2198,(R u64 (R u63 Z3267 63) 64)⟩,⟨(R Z375 u16 16),(R (R Z1367 u31 31) u59 59),Z2363,Z3639⟩,⟨Z637,(R u34 (R u1 Z1669 1) 34),(R Z2646 u123 123),Z3912⟩,⟨Z948,(R u98 Z1949 98),Z2898,Z4030⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4155,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1202,Z2249,Z3339⟩,⟨(R u65 Z446 65),Z1402,(R (R Z2430 u79 79) u103 103),Z3737⟩,⟨Z701,Z1780,(R (R Z2721 u55 55) u61 61),Z3935⟩,⟨(R u18 Z983 18),Z2052,Z2958,Z4055⟩⟩,⟨⟨(R u65 Z231 65),Z1259,Z2269,Z3488⟩,⟨(R u15 Z524 15),(R (R Z1470 u31 31) u61 61),(R Z2486 u128 128),Z3803⟩,⟨Z816,(R u98 Z1839 98),Z2779,Z3958⟩,⟨Z1038,Z2080,Z3010,(R Z4074 u96 96)⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1316 82),Z2320,Z3578⟩,⟨Z595,Z1512,(R u98 (R u82 Z2587 82) 98),Z3858⟩,⟨(R u82 Z901 82),(R (R Z1904 u97 97) u103 103),(R u127 Z2841 127),Z4010⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),(R Z3123 u128 128),Z4120⟩⟩⟩,⟨⟨⟨⟨Z88,Z4140,Z88,Z88⟩,(R Z1177 u95 95),Z2209,(R u64 (R u63 Z3271 63) 64)⟩,⟨Z401,Z1381,Z2369,Z3683⟩,⟨Z653,(R u98 Z1737 98),Z2679,Z3916⟩,⟨Z960,(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z2907 u128 128),(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z146,Z4159,Z146,Z146⟩,Z1218,Z2254,Z3395⟩,⟨(R u65 Z452 65),Z1423,Z2462,Z3745⟩,⟨Z719,(R (R Z1794 u97 97) u103 103),Z2729,Z3939⟩,⟨(R u82 Z1000 82),Z2056,(R (R Z2964 u123 123) u125 125),Z4060⟩⟩,⟨⟨(R u65 Z238 65),Z1273,Z2276,Z3505⟩,⟨Z547,Z1479,Z2511,Z3809⟩,⟨(R (R Z826 u79 79) u96 96),Z1852,Z2787,Z3984⟩,⟨Z1051,Z2094,Z3017,(R Z4078 u96 96)⟩⟩,⟨⟨(R u39 Z316 39),(R u82 Z1325 82),(R Z2327 u125 125),Z3593⟩,⟨Z612,Z1535,(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨(R u82 Z909 82),(R u34 Z1911 34),(R Z2855 u103 103),Z4014⟩,⟨(R u82 Z1113 82),(R u98 Z2157 98),Z3221,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4146,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1182,(R Z2220 u123 123),Z3317⟩,⟨(R u1 Z408 1),(R (R Z1392 u95 95) u123 123),Z2375,Z3691⟩,⟨(R Z665 u79 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2690,Z3922⟩,⟨Z964,Z2011,Z2912,Z4043⟩⟩,⟨⟨⟨Z187,Z4163,Z187,Z187⟩,(R Z1230 u96 96),Z2258,Z3452⟩,⟨Z497,Z1430,Z2468,Z3765⟩,⟨Z723,(R u34 Z1802 34),Z2736,(R Z3946 u96 96)⟩,⟨(R u82 Z1010 82),(R Z2060 u103 103),Z2992,Z4064⟩⟩,⟨⟨(R Z272 u2 2),Z1282,(R (R Z2302 u47 47) u61 61),Z3540⟩,⟨(R Z559 u79 79),(R (R Z1497 u95 95) u125 125),(R Z2539 u97 97),Z3835⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1867 39),Z2794,Z3995⟩,⟨Z1064,Z2103,Z3111,Z4095⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u82 Z1334 82),Z2338,Z3613⟩,⟨Z617,(R Z1547 u96 96),Z2624,Z3900⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1924 34),(R u64 Z2879 64),Z4018⟩,⟨(R u82 Z1120 82),Z2166,(R (R Z3225 u125 125) u128 128),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4133,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z353,(R (R Z1363 u31 31) u59 59),Z2358,Z3632⟩,⟨(R u15 Z631 15),(R u34 (R u1 Z1663 1) 34),Z2643,Z3908⟩,⟨Z935,(R u98 Z1943 98),Z2892,Z4027⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4152,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1190,Z2230,Z3333⟩,⟨(R u65 Z440 65),Z1399,(R u127 Z2411 127),Z3724⟩,⟨(R Z694 u16 16),(R u39 Z1764 39),Z2697,Z3931⟩,⟨(R u18 Z971 18),(R u39 Z2021 39),Z2946,Z4049⟩⟩,⟨⟨(R u1 Z206 1),Z1248,Z2266,Z3464⟩,⟨(R u15 Z518 15),Z1447,(R Z2482 u128 128),Z3792⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1829 98),(R Z2751 u125 125),Z3955⟩,⟨Z1027,Z2070,Z3003,(R Z4071 u96 96)⟩⟩,⟨⟨(R Z298 u66 66),Z1288,Z2309,Z3574⟩,⟨(R Z588 u16 16),Z1503,(R u98 (R u82 Z2577 82) 98),Z3848⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1899 u97 97) u103 103),Z2805,Z4006⟩,⟨Z1076,(R Z2115 u97 97),(R (R Z3119 u123 123) u128 128),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4137,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1156,Z2200,(R u64 (R u63 Z3268 63) 64)⟩,⟨(R Z378 u16 16),Z1369,Z2365,Z3641⟩,⟨Z650,(R u34 (R Z1729 u2 2) 34),Z2647,Z3913⟩,⟨Z950,(R u98 Z1950 98),Z2901,Z4031⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1212,Z2250,Z3349⟩,⟨(R u65 Z447 65),Z1404,Z2435,Z3738⟩,⟨Z710,Z1781,(R (R Z2722 u55 55) u61 61),Z3936⟩,⟨(R u82 Z997 82),Z2053,(R (R Z2959 u123 123) u125 125),Z4056⟩⟩,⟨⟨(R u65 Z232 65),Z1262,Z2270,Z3491⟩,⟨(R u15 Z531 15),(R (R Z1471 u31 31) u61 61),(R Z2487 u128 128),Z3805⟩,⟨Z818,(R u98 Z1840 98),Z2781,Z3959⟩,⟨Z1039,Z2083,Z3013,(R Z4075 u96 96)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u82 Z1319 82),(R Z2323 u125 125),Z3579⟩,⟨Z597,Z1532,Z2594,Z3861⟩,⟨(R u82 Z902 82),Z1905,(R u127 Z2843 127),Z4011⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3177,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4142,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1179 u95 95),Z2214,(R u64 (R u63 Z3272 63) 64)⟩,⟨Z402,(R (R Z1389 u95 95) u123 123),Z2370,Z3684⟩,⟨Z654,(R u98 Z1739 98),Z2680,Z3917⟩,⟨Z961,(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z2909 u128 128),Z4039⟩⟩,⟨⟨⟨Z159,Z4160,Z159,Z159⟩,Z1224,Z2255,Z3399⟩,⟨Z460,Z1424,Z2463,Z3756⟩,⟨Z720,(R (R Z1795 u97 97) u103 103),Z2730,Z3942⟩,⟨(R u82 Z1007 82),Z2057,Z2965,Z4061⟩⟩,⟨⟨(R u65 Z239 65),Z1274,(R (R Z2297 u47 47) u61 61),Z3524⟩,⟨Z548,Z1490,Z2525,Z3810⟩,⟨(R (R Z827 u79 79) u96 96),(R u39 Z1854 39),Z2788,Z3986⟩,⟨Z1053,Z2096,Z3071,Z4081⟩⟩,⟨⟨(R u15 Z317 15),(R u82 Z1329 82),(R Z2328 u125 125),Z3594⟩,⟨Z614,Z1536,(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),Z2859,Z4015⟩,⟨(R u82 Z1114 82),(R u98 Z2158 98),Z3222,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1184,(R Z2221 u123 123),Z3318⟩,⟨(R u1 Z414 1),(R (R Z1393 u95 95) u123 123),Z2377,Z3718⟩,⟨(R Z666 u79 79),Z1746,Z2691,Z3923⟩,⟨Z965,(R u39 Z2015 39),(R (R Z2933 u59 59) u61 61),Z4044⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4164,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1235,Z2259,Z3458⟩,⟨Z498,Z1436,Z2470,Z3786⟩,⟨(R u15 Z735 15),(R u34 Z1812 34),Z2742,Z3950⟩,⟨(R u82 Z1011 82),Z2064,Z2994,(R Z4065 u96 96)⟩⟩,⟨⟨Z281,Z1283,Z2303,Z3542⟩,⟨(R Z561 u79 79),(R Z1498 u125 125),(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨(R u18 (R u1 Z838 1) 18),Z1872,Z2795,Z3996⟩,⟨Z1069,Z2106,Z3112,Z4101⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1337,Z2339,Z3614⟩,⟨Z618,(R Z1552 u96 96),Z2626,Z3901⟩,⟨Z917,(R u98 Z1932 98),Z2886,(R Z4019 u96 96)⟩,⟨(R u82 Z1121 82),Z2170,(R (R Z3226 u125 125) u128 128),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),(R u64 (R u63 Z3265 63) 64)⟩,⟨Z369,(R (R Z1364 u31 31) u59 59),Z2359,Z3633⟩,⟨(R u15 Z633 15),(R u34 (R u1 Z1666 1) 34),(R Z2644 u123 123),Z3909⟩,⟨Z937,(R u98 Z1944 98),Z2895,Z4028⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4153,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1191,Z2232,Z3335⟩,⟨(R u65 Z441 65),Z1400,(R u127 Z2414 127),Z3726⟩,⟨(R Z695 u16 16),(R u39 Z1765 39),Z2699,Z3933⟩,⟨(R u18 Z974 18),Z2037,Z2947,(R Z4050 u96 96)⟩⟩,⟨⟨(R u65 Z225 65),Z1251,Z2267,Z3465⟩,⟨(R u15 Z519 15),Z1464,(R Z2484 u128 128),Z3799⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1836 98),(R Z2752 u125 125),Z3956⟩,⟨Z1032,Z2076,Z3004,(R Z4072 u96 96)⟩⟩,⟨⟨Z300,(R u18 Z1293 18),Z2313,Z3575⟩,⟨(R Z590 u16 16),Z1504,(R u98 (R u82 Z2583 82) 98),Z3849⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1900 u97 97) u103 103),(R u127 Z2834 127),Z4008⟩,⟨(R u18 Z1077 18),(R u34 Z2119 34),(R (R Z3120 u123 123) u128 128),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1161,Z2201,(R u64 (R u63 Z3269 63) 64)⟩,⟨Z393,Z1370,Z2367,Z3651⟩,⟨Z651,(R u98 Z1735 98),Z2673,Z3914⟩,⟨Z951,Z1955,Z2904,Z4032⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4157,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1214,Z2252,Z3372⟩,⟨(R u65 Z449 65),Z1406,(R u64 Z2452 64),Z3739⟩,⟨Z713,Z1792,(R (R Z2724 u55 55) u61 61),Z3937⟩,⟨(R u82 Z998 82),Z2054,(R (R Z2960 u123 123) u125 125),Z4058⟩⟩,⟨⟨(R u65 Z233 65),Z1265,Z2271,Z3495⟩,⟨Z541,(R (R Z1473 u31 31) u61 61),Z2488,Z3806⟩,⟨Z821,(R u98 Z1841 98),Z2782,Z3960⟩,⟨Z1043,Z2091,Z3015,(R Z4076 u96 96)⟩⟩,⟨⟨(R u39 Z310 39),(R u82 Z1322 82),(R Z2325 u125 125),Z3589⟩,⟨Z598,Z1533,Z2610,Z3863⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R u127 Z2847 127),Z4012⟩,⟨(R u82 Z1108 82),(R u98 Z2151 98),(R u64 Z3191 64),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4144,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1180 u95 95),(R Z2217 u123 123),(R u64 (R u63 Z3273 63) 64)⟩,⟨Z403,(R (R Z1390 u95 95) u123 123),Z2371,Z3686⟩,⟨Z663,(R u98 Z1740 98),Z2681,Z3918⟩,⟨Z962,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z2910 u128 128),Z4040⟩⟩,⟨⟨⟨Z172,Z4161,Z172,Z172⟩,Z1227,Z2256,Z3434⟩,⟨Z471,Z1428,Z2465,Z3758⟩,⟨Z721,(R (R Z1798 u97 97) u103 103),Z2732,Z3944⟩,⟨(R u82 Z1008 82),(R Z2058 u103 103),Z2966,Z4062⟩⟩,⟨⟨Z244,Z1277,(R (R Z2299 u47 47) u61 61),Z3538⟩,⟨Z554,(R (R Z1495 u95 95) u125 125),(R Z2537 u97 97),Z3817⟩,⟨(R (R Z828 u79 79) u96 96),Z1860,Z2789,(R Z3987 u96 96)⟩,⟨Z1058,Z2100,(R u64 Z3088 64),Z4083⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u82 Z1331 82),Z2329,Z3595⟩,⟨Z615,Z1545,(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨(R u82 Z912 82),(R u34 Z1918 34),(R u64 Z2873 64),Z4016⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),Z3223,Z4126⟩⟩⟩,⟨⟨⟨⟨Z113,Z4149,Z113,Z113⟩,Z1185,(R Z2222 u123 123),Z3325⟩,⟨(R u1 Z423 1),Z1394,Z2378,Z3719⟩,⟨(R Z667 u79 79),(R u39 Z1751 39),Z2692,(R Z3925 u96 96)⟩,⟨Z966,(R u39 Z2018 39),(R (R Z2934 u59 59) u61 61),Z4045⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4165,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1236,Z2261,Z3460⟩,⟨(R Z509 u66 66),Z1440,Z2472,Z3787⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u98 Z1826 98),(R Z2747 u125 125),Z3951⟩,⟨(R u82 Z1012 82),Z2065,Z2995,(R Z4068 u96 96)⟩⟩,⟨⟨Z282,Z1285,Z2304,Z3543⟩,⟨(R Z564 u79 79),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3839⟩,⟨(R u18 (R u1 Z840 1) 18),Z1886,Z2799,Z3998⟩,⟨Z1070,(R Z2111 u97 97),Z3113,Z4114⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1341,Z2355,Z3617⟩,⟨(R u15 Z621 15),(R u64 Z1619 64),Z2630,Z3902⟩,⟨Z922,(R u98 Z1936 98),Z2888,Z4023⟩,⟨Z1129,Z2172,(R (R Z3227 u125 125) u128 128),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4135,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1154 u31 31) u55 55),Z2197,(R u64 (R u63 Z3266 63) 64)⟩,⟨(R Z374 u16 16),(R (R Z1366 u31 31) u59 59),Z2361,Z3635⟩,⟨(R u15 Z634 15),(R u34 (R u1 Z1668 1) 34),(R Z2645 u123 123),Z3911⟩,⟨Z941,(R u98 Z1948 98),Z2897,Z4029⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1192,Z2233,Z3337⟩,⟨(R u65 Z443 65),Z1401,(R u127 Z2420 127),Z3735⟩,⟨Z700,Z1770,Z2700,Z3934⟩,⟨(R u18 Z981 18),Z2051,Z2948,Z4054⟩⟩,⟨⟨(R u65 Z226 65),Z1254,Z2268,Z3467⟩,⟨Z522,(R (R Z1469 u31 31) u61 61),(R Z2485 u128 128),Z3800⟩,⟨Z814,(R u98 Z1837 98),Z2753,Z3957⟩,⟨Z1037,Z2077,Z3007,(R Z4073 u96 96)⟩⟩,⟨⟨Z306,(R u18 Z1296 18),Z2315,Z3577⟩,⟨Z594,Z1510,(R u98 (R u82 Z2586 82) 98),Z3854⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1901 u97 97) u103 103),(R u127 Z2837 127),Z4009⟩,⟨(R u18 Z1083 18),(R u34 Z2125 34),(R (R Z3122 u123 123) u128 128),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4139,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1176 u95 95),Z2203,(R u64 (R u63 Z3270 63) 64)⟩,⟨Z399,Z1375,Z2368,Z3682⟩,⟨Z652,(R u98 Z1736 98),Z2678,Z3915⟩,⟨Z952,(R u39 Z1971 39),(R Z2906 u128 128),Z4033⟩⟩,⟨⟨⟨Z139,Z4158,Z139,Z139⟩,Z1215,Z2253,Z3375⟩,⟨(R u65 Z450 65),Z1413,(R (R Z2457 u16 16) u47 47),Z3741⟩,⟨Z718,(R (R Z1793 u97 97) u103 103),(R (R Z2726 u55 55) u61 61),Z3938⟩,⟨(R u82 Z999 82),Z2055,(R (R Z2961 u123 123) u125 125),Z4059⟩⟩,⟨⟨(R u65 Z237 65),Z1268,Z2273,Z3496⟩,⟨Z546,Z1478,Z2499,Z3808⟩,⟨(R (R Z824 u79 79) u96 96),Z1850,Z2783,Z3982⟩,⟨Z1044,Z2093,Z3016,(R Z4077 u96 96)⟩⟩,⟨⟨(R u15 Z314 15),(R u82 Z1323 82),(R Z2326 u125 125),Z3591⟩,⟨Z604,Z1534,(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R u127 Z2850 127),Z4013⟩,⟨(R u82 Z1109 82),(R u98 Z2154 98),Z3220,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4145,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1181 u95 95),(R Z2219 u123 123),(R u64 (R u63 Z3274 63) 64)⟩,⟨Z405,(R Z1391 u123 123),Z2374,Z3688⟩,⟨Z664,(R u98 Z1742 98),Z2682,Z3921⟩,⟨Z963,(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z2911 u128 128),Z4041⟩⟩,⟨⟨⟨Z185,Z4162,Z185,Z185⟩,(R Z1229 u96 96),Z2257,Z3439⟩,⟨Z486,Z1429,Z2466,Z3763⟩,⟨Z722,Z1799,Z2733,Z3945⟩,⟨(R u82 Z1009 82),(R Z2059 u103 103),Z2991,Z4063⟩⟩,⟨⟨(R Z270 u2 2),Z1280,(R (R Z2300 u47 47) u61 61),Z3539⟩,⟨Z558,(R (R Z1496 u95 95) u125 125),(R Z2538 u97 97),Z3830⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1866 39),Z2793,(R Z3988 u96 96)⟩,⟨Z1063,Z2102,(R Z3095 u59 59),Z4085⟩⟩,⟨⟨(R u39 Z319 39),(R u82 Z1332 82),Z2333,Z3596⟩,⟨Z616,Z1546,Z2623,Z3896⟩,⟨(R u82 Z914 82),(R u34 Z1922 34),(R u64 Z2876 64),Z4017⟩,⟨(R u82 Z1119 82),(R u98 Z2163 98),(R (R Z3224 u125 125) u128 128),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4150,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1187,Z2223,Z3327⟩,⟨(R u1 Z426 1),Z1395,Z2379,Z3721⟩,⟨(R Z668 u79 79),(R u39 Z1752 39),Z2693,Z3929⟩,⟨Z967,(R u39 Z2019 39),(R (R Z2935 u59 59) u61 61),Z4046⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4166,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1239,Z2262,Z3462⟩,⟨(R Z510 u66 66),(R Z1441 u96 96),Z2474,Z3789⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1827 98),(R Z2748 u125 125),Z3952⟩,⟨Z1023,Z2067,Z2997,(R Z4069 u96 96)⟩⟩,⟨⟨Z288,Z1286,Z2306,Z3560⟩,⟨Z565,Z1500,(R u34 (R u18 Z2560 18) 34),Z3840⟩,⟨(R u82 (R u65 Z859 65) 82),Z1887,Z2802,Z3999⟩,⟨Z1072,(R Z2112 u97 97),Z3117,Z4115⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1344,Z2356,Z3619⟩,⟨(R u15 Z622 15),(R u64 Z1624 64),(R Z2641 u123 123),(R Z3903 u96 96)⟩,⟨Z924,(R u98 Z1937 98),Z2889,Z4024⟩,⟨Z1135,(R (R Z2191 u47 47) u59 59),(R Z3229 u128 128),Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
