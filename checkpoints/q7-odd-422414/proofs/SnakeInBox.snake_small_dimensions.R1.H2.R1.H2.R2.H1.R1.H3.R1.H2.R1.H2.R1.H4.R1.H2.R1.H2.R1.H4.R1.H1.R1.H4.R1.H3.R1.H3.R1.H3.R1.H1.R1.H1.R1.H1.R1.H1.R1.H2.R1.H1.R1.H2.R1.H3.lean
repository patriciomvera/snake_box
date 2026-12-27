import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2500257 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 123159664394326) (lf 90119) (lf 90119)) (lf 58827026554891) (lf 132505178595529) (lf 8658067569)) (node (lf 43433863536651) (lf 32439284441139) (lf 53332287348761) (lf 3326259)) (node (lf 84023517546404981246148614) (lf 12550824107) (lf 123709823844560) (lf 3457387)) (node (lf 6509830169) (lf 15638143177) (lf 1925295) (lf 131951596797976))) (node (node (node (lf 10134610055) (lf 138553498501216) (lf 10134610055) (lf 10134610055)) (lf 1417387) (lf 8855446076609772716176) (lf 3350935)) (node (lf 82209907429036952849072136) (lf 3825639475) (lf 123709622509721) (lf 3506497)) (node (lf 119307280507029) (lf 16980123821) (lf 128108608413863) (lf 3277173)) (node (lf 123708011454617) (lf 6241755211) (lf 16175177937) (lf 105564793733166))) (node (node (lf 1138699) (lf 1450033) (lf 7852433429) (lf 3391773)) (node (lf 5570453523) (lf 1396146674501730326) (lf 68725987057749) (lf 3457359)) (node (lf 10404224881745549475850) (lf 1745097) (lf 136905372803241) (lf 3359103)) (node (lf 56628540137479) (lf 1695823) (lf 13724936103172250435636) (lf 128655075131446))) (node (node (lf 42333143965709) (lf 91882494582086001678942224) (lf 12617996333166656798742) (lf 3309863)) (node (lf 99516339658901) (lf 35737953542169) (lf 6510338135) (lf 3408225)) (node (lf 8117288054694580748428) (lf 963883583378350214) (lf 68727060930605) (lf 123154966773776)) (node (lf 3825606697) (lf 62127843434569) (lf 16712106200) (lf 1572928)))) (node (node (node (node (lf 1204363) (lf 136353804124246) (lf 1204363) (lf 1204363)) (lf 10994736881380184383498) (lf 132505178595473) (lf 8658034785)) (node (lf 5301985295) (lf 3557187603) (lf 53332287332377) (lf 3522871)) (node (lf 118207768879239) (lf 12953542837) (lf 1013430876934635680) (lf 3285391)) (node (lf 18143888220177) (lf 58829174317131) (lf 1080992568866095278) (lf 102265050841116))) (node (node (node (lf 13356032135) (lf 138553901154406) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 5839151123) (lf 3514795)) (node (lf 7674566190327676371080) (lf 1482931) (lf 136904298930389) (lf 3195205)) (node (lf 119307817394313) (lf 1135012671294636188) (lf 66528037642343) (lf 3375481)) (node (lf 160532187676712) (lf 7315628109) (lf 203417436569682) (lf 126455514972206))) (node (node (lf 5033287691) (lf 35737416622121) (lf 14295916693) (lf 3440927)) (node (lf 10403111059) (lf 12282380454) (lf 68725987057693) (lf 3162451)) (node (lf 102265051635858) (lf 47834058006599) (lf 1925227) (lf 3473791)) (node (lf 100617059377319) (lf 12322848423588720623686) (lf 136355885252788) (lf 105565599039546))) (node (node (lf 774704907479523466) (lf 97318524493969) (lf 118211661586583) (lf 3326251)) (node (lf 1677910035) (lf 66524816023577) (lf 778327) (lf 3539297)) (node (lf 1812127759) (lf 5436416071) (lf 139104396091597) (lf 136349106503696)) (node (lf 11342766217) (lf 62128917192781) (lf 14020102025498824900700) (lf 131954281152576)))) (node (node (node (node (lf 2617368583) (lf 1917034) (lf 2617368583) (lf 2617368583)) (lf 129205167038635) (lf 132506252353737) (lf 8657838145)) (node (lf 96216999387271) (lf 3959840787) (lf 66526963769369) (lf 3440955)) (node (lf 819738705199775878) (lf 12550840477) (lf 1917155) (lf 3457393)) (node (lf 88521223381137) (lf 113813212455051) (lf 70926084186161) (lf 1277980))) (node (node (node (lf 84122371432583) (lf 136355548954736) (lf 84122371432583) (lf 84122371432583)) (lf 26941189316623) (lf 14228807826) (lf 3375377)) (node (lf 7674638256168252833928) (lf 2007221) (lf 123709622395033) (lf 3162439)) (node (lf 972865490711134344) (lf 1441222253865271328) (lf 66527500754985) (lf 3539321)) (node (lf 12081004712) (lf 13758980237) (lf 2007157) (lf 138550143057966))) (node (node (lf 13624254603) (lf 62125695688721) (lf 14832803989) (lf 3178789)) (node (lf 14161240211) (lf 35737953558581) (lf 139103322218709) (lf 3424599)) (node (lf 51129505521691) (lf 56630687883271) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 127004935774343) (lf 14027448523) (lf 66527500640313) (lf 123157785346106))) (node (node (lf 1140973579) (lf 106114751766673) (lf 118761685827734) (lf 3457327)) (node (lf 47832447000599) (lf 94300641405253634983526424) (lf 53332555735073) (lf 3359079)) (node (lf 1288081172219478030) (lf 7047159881) (lf 1135037413930401964) (lf 102264782405656)) (node (lf 15637749897) (lf 53331750363153) (lf 139104664527069) (lf 1687630)))) (node (node (node (node (lf 4765048839) (lf 126458870415456) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 8265082710607389065360) (lf 3227907)) (node (lf 927837190414786694) (lf 102816619585683) (lf 136903762043093) (lf 3350935)) (node (lf 31337759301641) (lf 16980074653) (lf 1612345848116297766) (lf 3359091)) (node (lf 123705863938193) (lf 113263389532298) (lf 13577380161132188991568) (lf 131951865233436))) (node (node (lf 110512261243017) (lf 1360113478899384334) (lf 6241820755) (lf 3424531)) (node (lf 3422740499) (lf 31339772698647) (lf 8265118743802991411352) (lf 3244363)) (node (lf 1946378251) (lf 12953452704) (lf 13282196226605859799080) (lf 3391869)) (node (lf 56628540153895) (lf 15906611405) (lf 8389566549) (lf 117659958689846))) (node (node (lf 13624500363) (lf 35737416572945) (lf 48934106488855) (lf 3309861)) (node (lf 15944596496403) (lf 35737953558553) (lf 139103322218653) (lf 3244381)) (node (lf 10537361557) (lf 127008023060679) (lf 68727060930667) (lf 105562780467216)) (node (lf 1035923583082487942) (lf 936862535504150670) (lf 13872528070709319761976) (lf 136351925076026))) (node (node (lf 5301739535) (lf 132503030800529) (lf 66526426882133) (lf 3244337)) (node (lf 3691175943) (lf 172627285393450) (lf 106390194929471083827036192) (lf 3178857)) (node (lf 4362346525) (lf 13490512009) (lf 1974479) (lf 1245208)) (node (lf 58827026571307) (lf 123709085573325) (lf 139104597410012) (lf 131955220676686))))) (node (node (node (node (node (lf 141838208024582) (lf 126458199326806) (lf 141838208024582) (lf 141838208024582)) (lf 58827831861259) (lf 114912858284177) (lf 8658067553)) (node (lf 3154239495) (lf 3691421747) (lf 66526426882121) (lf 3424565)) (node (lf 100615582834835) (lf 12550824091) (lf 123709823844512) (lf 3178861)) (node (lf 4362346513) (lf 14564270217) (lf 1892559) (lf 136349643374616))) (node (node (node (lf 11208351879) (lf 128658296356966) (lf 11208351879) (lf 11208351879)) (lf 1450157) (lf 1728595) (lf 3416479)) (node (lf 114908697043081) (lf 7852171315) (lf 136903762043081) (lf 3522881)) (node (lf 119307817394327) (lf 16980123805) (lf 15503777959) (lf 3309941)) (node (lf 123708011454609) (lf 7315497035) (lf 16175145169) (lf 113261375242286))) (node (node (lf 1006739467) (lf 35737416622125) (lf 14564368595) (lf 3490077)) (node (lf 82814444134824463330082835) (lf 1396146124410372118) (lf 53332555767837) (lf 3490127)) (node (lf 102814874558611) (lf 1745101) (lf 132506789159081) (lf 3383707)) (node (lf 10846928735012546469894) (lf 44535523139599) (lf 139104933028053) (lf 131953610063926))) (node (node (lf 86321394720907) (lf 91882494649641645356941328) (lf 12617996332616565440534) (lf 3162411)) (node (lf 117110136316053) (lf 66524816023605) (lf 6510338127) (lf 3440993)) (node (lf 2214813719) (lf 1035941177416278150) (lf 13429734148749316948012) (lf 126453501706256)) (node (lf 7046832169) (lf 62128917192783) (lf 136905574121688) (lf 123158187999296)))) (node (node (node (node (lf 9799024774) (lf 138552827412566) (lf 9799024774) (lf 9799024774)) (lf 102816082665643) (lf 132506252353741) (lf 8658034753)) (node (lf 81605370723237347941498886) (lf 32439284424723) (lf 66526426865689) (lf 3211577)) (node (lf 118209782161559) (lf 12953542829) (lf 7181492323) (lf 3375473)) (node (lf 53328528777241) (lf 58829174300683) (lf 1974385) (lf 105563585773596))) (node (node (node (lf 7305658333200028598407) (lf 131957099724906) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 1522263958689046546) (lf 3547567)) (node (lf 7674638247921714299016) (lf 12148170901) (lf 123709622493337) (lf 3227973)) (node (lf 720660063086346376) (lf 1581121) (lf 62129454243913) (lf 3424633)) (node (lf 1417385) (lf 14027432139) (lf 203417436569650) (lf 128654538260526))) (node (node (lf 2885902347) (lf 62125695688745) (lf 14832836821) (lf 3473695)) (node (lf 12013723795) (lf 12282380438) (lf 68725718556701) (lf 3277139)) (node (lf 102265051635850) (lf 56630687948871) (lf 58830516477995) (lf 3506559)) (node (lf 96218610196615) (lf 12322848423588720623630) (lf 138554908508340) (lf 113262180548666))) (node (node (lf 918828891648401546) (lf 132503030849705) (lf 118761685926086) (lf 3359023)) (node (lf 1677910023) (lf 66524279021593) (lf 778319) (lf 3162467)) (node (lf 1288081172622163990) (lf 5973286983) (lf 139104396091565) (lf 138548129792016)) (node (lf 15637749927) (lf 53331750395921) (lf 1711438235534524524) (lf 136352327729216)))) (node (node (node (node (lf 4764852231) (lf 1966192) (lf 4764852231) (lf 4764852231)) (lf 102816082649227) (lf 123709085524113) (lf 3162371)) (node (lf 113809185431687) (lf 11289668611578937106450) (lf 66526426767385) (lf 3473723)) (node (lf 963853893275631750) (lf 16980074677) (lf 1892455) (lf 3482023)) (node (lf 106113677893785) (lf 129206375243915) (lf 62129722499121) (lf 123155772080156))) (node (node (node (lf 92918464454791) (lf 138554572243056) (lf 92918464454791) (lf 92918464454791)) (lf 25841409253391) (lf 14363025554) (lf 3457297)) (node (lf 1204243) (lf 1499191) (lf 136904298930329) (lf 3211591)) (node (lf 972865490711117960) (lf 1441222253865205792) (lf 66528037642313) (lf 3187075)) (node (lf 1368103) (lf 14832771277) (lf 8389599349) (lf 102266795671606))) (node (node (lf 10403045515) (lf 35737416605713) (lf 1761367) (lf 3195173)) (node (lf 14161436819) (lf 31339772813337) (lf 123709890928797) (lf 3490135)) (node (lf 10477894764999764770828) (lf 12027664488512367419398) (lf 1630361895557480490) (lf 95667175669776)) (node (lf 100617059360903) (lf 14027448519) (lf 13872528070710125199448) (lf 126456320278586))) (node (node (lf 1140973575) (lf 132504104607917) (lf 118211594469526) (lf 3506479)) (node (lf 3691175955) (lf 1531963) (lf 106390194929471084095537232) (lf 3408231)) (node (lf 1318945) (lf 14027399367) (lf 1135039063399170220) (lf 105563317338136)) (node (lf 1044931881915957384) (lf 62127843385361) (lf 16980549869) (lf 123159127523406)))) (node (node (node (node (lf 10134560903) (lf 128657893703776) (lf 10134560903) (lf 10134560903)) (lf 3288703019) (lf 8855378520966094717072) (lf 3260675)) (node (lf 1187857) (lf 100067639189650) (lf 119311441764505) (lf 3375425)) (node (lf 48929945346057) (lf 12953493661) (lf 1612345848116068390) (lf 3391859)) (node (lf 123708011454621) (lf 128656552321162) (lf 13577380161132188991536) (lf 136349911810076))) (node (node (lf 900803498022609030) (lf 1360112928808026126) (lf 7852433491) (lf 3211543)) (node (lf 5570224147) (lf 30239992635415) (lf 9150562459341049888920) (lf 3342667)) (node (lf 3959660571) (lf 696397) (lf 136905372803303) (lf 3416479)) (node (lf 30239724199943) (lf 14832738445) (lf 8389566517) (lf 1490998))) (node (node (lf 7453250302387237781643) (lf 62126769446953) (lf 47834326425623) (lf 3326245)) (node (lf 29139004497941) (lf 66524816023607) (lf 1135030266232471708) (lf 3342685)) (node (lf 14832345243) (lf 127008023109831) (lf 68726792478797) (lf 113259361976336)) (node (lf 1384489) (lf 1712209) (lf 136905641238745) (lf 138550948364346))) (node (node (lf 43433863553039) (lf 132504104607889) (lf 48934106603545) (lf 3162419)) (node (lf 5838659591) (lf 172627285393434) (lf 123709890961617) (lf 3211625)) (node (lf 6509830173) (lf 14564335817) (lf 1974447) (lf 123155503644696)) (node (lf 58827831877675) (lf 132505178595533) (lf 1056863) (lf 136353267253326))))) (node (node (node (node (node (lf 1138823) (lf 128657222615126) (lf 1138823) (lf 1138823)) (lf 10994520702001000833034) (lf 132506252353743) (lf 8658067521)) (node (lf 5301723143) (lf 32439150206995) (lf 66526426882073) (lf 3408183)) (node (lf 118207768879251) (lf 102816351084699) (lf 123709823778976) (lf 3244397)) (node (lf 6509830161) (lf 15638012041) (lf 1892527) (lf 138548666662936))) (node (node (node (lf 11208417415) (lf 131956831289446) (lf 11208417415) (lf 11208417415)) (lf 1417357) (lf 5839167571) (lf 3449251)) (node (lf 114910844559501) (lf 7852204085) (lf 119311441666201) (lf 3547567)) (node (lf 119307280507017) (lf 16979959965) (lf 1044962122311188646) (lf 3342709)) (node (lf 864779649611399312) (lf 6241787981) (lf 1085497268139327664) (lf 1425454))) (node (node (lf 1812062219) (lf 26941189365777) (lf 14832804051) (lf 3359007)) (node (lf 10134659219) (lf 100617327796375) (lf 68725987057741) (lf 3539279)) (node (lf 102814874558603) (lf 14228750536) (lf 136904835670185) (lf 3408255)) (node (lf 10847144907794660253702) (lf 44535523106831) (lf 139104933028021) (lf 136351656640566))) (node (node (lf 112710479093899) (lf 106114751783085) (lf 119311441748119) (lf 3244331)) (node (lf 954862087519248530) (lf 66524279119897) (lf 794719) (lf 3490145)) (node (lf 2214813711) (lf 1035945575462789254) (lf 13429788193594314162220) (lf 128652524994576)) (node (lf 7046897705) (lf 53331750412305) (lf 16712007896) (lf 126456722931776)))) (node (node (node (node (lf 1105927) (lf 1835104) (lf 1105927) (lf 1105927)) (lf 96218878664843) (lf 123709085556881) (lf 8657969249)) (node (lf 96216999387275) (lf 3959873587) (lf 66526963769417) (lf 3359035)) (node (lf 118209782145171) (lf 12953542813) (lf 194620672491619) (lf 3408241)) (node (lf 53328528777233) (lf 1486230763086635018) (lf 70926084186217) (lf 113260167282716))) (node (node (node (lf 22541666230281) (lf 136355146301546) (lf 22541666230281) (lf 22541666230281)) (lf 26941189349415) (lf 118211795902611) (lf 3383707)) (node (lf 7674638256168252850316) (lf 16443154611) (lf 136903762026649) (lf 3293509)) (node (lf 972865490711134356) (lf 35737953509409) (lf 62129454243881) (lf 3449251)) (node (lf 1482921) (lf 14832738507) (lf 203417436438578) (lf 131953073193006))) (node (node (lf 5033385995) (lf 35737416622097) (lf 16443449557) (lf 3490079)) (node (lf 14161207443) (lf 12282282134) (lf 68725718491165) (lf 3293523)) (node (lf 102264984453258) (lf 47834057990151) (lf 1630362445917470794) (lf 3539327)) (node (lf 100616656707719) (lf 12322848423588720590862) (lf 2039929) (lf 117660227125306))) (node (node (lf 918828892453732493) (lf 106114751783057) (lf 118761685926038) (lf 3408175)) (node (lf 3691192343) (lf 94298575369917379513745432) (lf 1843297) (lf 3309923)) (node (lf 1288081172622163982) (lf 7047028807) (lf 1135039063399415980) (lf 85772107743256)) (node (lf 11879653513) (lf 62127843418129) (lf 1711438235534524508) (lf 138551351017536)))) (node (node (node (node (lf 2617434119) (lf 2031736) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430763) (lf 132506252353681) (lf 3187075)) (node (lf 783705509597364358) (lf 102816619602099) (lf 103972048106303450790821912) (lf 3506491)) (node (lf 963870385950048390) (lf 12550774941) (lf 57731273482279) (lf 3506545)) (node (lf 123705863938201) (lf 129206509461643) (lf 70926084153393) (lf 126454307012636))) (node (node (node (lf 92919001325703) (lf 138555109113976) (lf 92919001325703) (lf 92919001325703)) (lf 1360113478899417126) (lf 1744981) (lf 3490065)) (node (lf 1543675923) (lf 31339772796967) (lf 136903761928345) (lf 3342663)) (node (lf 1269787) (lf 11806492703664302850080) (lf 66528037642281) (lf 3219847)) (node (lf 30239724216359) (lf 15906513101) (lf 8121131093) (lf 105565330604086))) (node (node (lf 13624270987) (lf 62126769446957) (lf 48934106587207) (lf 3227941)) (node (lf 7748434236364146507923) (lf 66524279136309) (lf 139103322218701) (lf 3539287)) (node (lf 10478164982626875818004) (lf 12027736550504451858438) (lf 1062978719843958954) (lf 100065222246416)) (node (lf 127005875364007) (lf 14027448463) (lf 13872528070710125199416) (lf 128655343566906))) (node (node (lf 43431850270727) (lf 106114751733905) (lf 1777753) (lf 3522863)) (node (lf 5838659603) (lf 32439015923739) (lf 106390194929471084095537184) (lf 3424615)) (node (lf 2214830105) (lf 14564270279) (lf 1974507) (lf 113259898847256)) (node (lf 1400875) (lf 62128917192721) (lf 16980549853) (lf 126457662455886)))) (node (node (node (node (lf 11208302727) (lf 131956428636256) (lf 11208302727) (lf 11208302727)) (lf 7315234859) (lf 8855446076609906966672) (lf 3293443)) (node (lf 82208726765350394861289480) (lf 102266662445202) (lf 123709622509769) (lf 3440961)) (node (lf 48932092846103) (lf 16980123829) (lf 1612345298024710182) (lf 3424627)) (node (lf 106113677861009) (lf 1679437) (lf 13577380161132188794928) (lf 138548935098396))) (node (node (lf 900812294115631238) (lf 11879702695) (lf 6241853525) (lf 3424537)) (node (lf 3422773267) (lf 1396146674501828646) (lf 9150593986187708924056) (lf 3359055)) (node (lf 3959644179) (lf 178126521466952) (lf 136904835915945) (lf 3441021)) (node (lf 56628540203047) (lf 15906480269) (lf 68727597867093) (lf 123157516910646))) (node (node (lf 15944059559947) (lf 62125695639569) (lf 12617996333166656897094) (lf 3162407)) (node (lf 86321931657363) (lf 66524279136297) (lf 1135030266232406172) (lf 3318163)) (node (lf 10537312397) (lf 118211393151111) (lf 68726792478765) (lf 117657408552976)) (node (lf 3825541159) (lf 53331750412365) (lf 136905574121688) (lf 113262583201856))) (node (node (lf 3154239499) (lf 8855234388183685070992) (lf 53332287348809) (lf 3277107)) (node (lf 5838921751) (lf 172627285327898) (lf 123709890961569) (lf 3342697)) (node (lf 2214797329) (lf 15638077641) (lf 1925351) (lf 126454038577176)) (node (lf 32438747488267) (lf 114912858316945) (lf 25636634718) (lf 138552290541646))))) (node (node (node (node (node (lf 1204359) (lf 131955757547606) (lf 1204359) (lf 1204359)) (lf 10994736874783114616842) (lf 123709085573265) (lf 8658034801)) (node (lf 43433863536647) (lf 3959857203) (lf 66526963769429) (lf 3424567)) (node (lf 100615582834823) (lf 102816283967642) (lf 123709555343520) (lf 3342701)) (node (lf 6510092321) (lf 1663051) (lf 1695919) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 136354877866086) (lf 13355901063) (lf 13355901063)) (lf 1941677) (lf 5704933395) (lf 3482023)) (node (lf 6493974569610265067656) (lf 11363716797751741530132) (lf 136903762043033) (lf 3178821)) (node (lf 119307817394325) (lf 1135009372759752860) (lf 1908841) (lf 3252619)) (node (lf 1008894837687255184) (lf 5436448781) (lf 7852548147) (lf 123156980039726))) (node (node (lf 2885804043) (lf 62125695688749) (lf 16443416787) (lf 3408159)) (node (lf 12013707411) (lf 100617260679318) (lf 53332555702301) (lf 3260753)) (node (lf 85772310036618) (lf 1630279) (lf 1080992019110232232) (lf 3441023)) (node (lf 10847144912192706764806) (lf 43435743043599) (lf 136905641074869) (lf 138550679928886))) (node (node (lf 112710479126669) (lf 106114751783081) (lf 119311441649815) (lf 3309867)) (node (lf 1237015) (lf 66524816023593) (lf 6376054863) (lf 3514795)) (node (lf 2214780943) (lf 1646665) (lf 139104127639757) (lf 131951059927056)) (node (lf 11879653543) (lf 62127843434513) (lf 2072701) (lf 128655746220096)))) (node (node (node (node (lf 1543626759) (lf 1884262) (lf 1543626759) (lf 1543626759)) (lf 102815948431499) (lf 132505178579089) (lf 8657969217)) (node (lf 113809185431691) (lf 3691405331) (lf 53332287234073) (lf 3391803)) (node (lf 118209782145159) (lf 16980123835) (lf 1884387) (lf 3441009)) (node (lf 53330676293661) (lf 1486246156249423882) (lf 62129722695729) (lf 117658213859356))) (node (node (node (lf 40133852274697) (lf 138554169589866) (lf 40133852274697) (lf 40133852274697)) (lf 26941189349391) (lf 14363033811) (lf 3244303)) (node (lf 7674638256168252850312) (lf 1482901) (lf 136904298930377) (lf 3342661)) (node (lf 972861642219094152) (lf 1441222253865271344) (lf 66527500755017) (lf 3473785)) (node (lf 1482925) (lf 15906480331) (lf 203416228479026) (lf 136351119769646))) (node (node (lf 9597722763) (lf 62126769446959) (lf 16443482325) (lf 3522847)) (node (lf 12013756563) (lf 100617260679318) (lf 12839492372788570325020) (lf 3408215)) (node (lf 1286173) (lf 56630151012359) (lf 1630362445917470762) (lf 83572547584016)) (node (lf 127005875314855) (lf 12322848423038629232654) (lf 66528305946681) (lf 1523770))) (node (node (lf 1171471) (lf 132504104607919) (lf 972895731106496662) (lf 3440943)) (node (lf 5838675991) (lf 94300641436780481776877608) (lf 53332555800657) (lf 3342691)) (node (lf 1288081172622131214) (lf 5973352521) (lf 1080994218401956012) (lf 100065759117336)) (node (lf 15637815465) (lf 62128917192777) (lf 1711438235534458972) (lf 117661569302606)))) (node (node (node (node (lf 4764917767) (lf 2064508) (lf 4764917767) (lf 4764917767)) (lf 1053937981860438154) (lf 8855446076609906966728) (lf 3195139)) (node (lf 927837190414786698) (lf 100617462112403) (lf 123709622509781) (lf 3522875)) (node (lf 1253401) (lf 16980074669) (lf 1612345848116297798) (lf 3539313)) (node (lf 106113677893777) (lf 128656686547147) (lf 62129454063665) (lf 128653330300956))) (node (node (lf 110511187435657) (lf 1360113478899417102) (lf 5973385299) (lf 3522833)) (node (lf 1812127763) (lf 31339772796951) (lf 9150593986187843240136) (lf 3195211)) (node (lf 1946378259) (lf 12953460897) (lf 13282160193960348811304) (lf 3375485)) (node (lf 56628003282983) (lf 14027432077) (lf 8121131061) (lf 113261912113206))) (node (node (lf 13624369291) (lf 62125695672337) (lf 48934106587159) (lf 3260709)) (node (lf 1220629) (lf 35737953558569) (lf 123709890863261) (lf 3211609)) (node (lf 10478164982626875817996) (lf 118211393167559) (lf 1941613) (lf 102264245534736)) (node (lf 127005875298439) (lf 13893165199) (lf 13872528070710125068344) (lf 131953878499386))) (node (node (lf 3154255887) (lf 132504104607913) (lf 53332287348821) (lf 3211569)) (node (lf 47832446984211) (lf 1414162721943142426) (lf 106390194929471084095471648) (lf 3457383)) (node (lf 2214830097) (lf 15638012103) (lf 1974503) (lf 117657945423896)) (node (lf 32438747504683) (lf 101553901283135817486237712) (lf 16980484317) (lf 128656685744206)))) (node (node (node (node (lf 13355786375) (lf 136354475212896) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 8855446076609906933904) (lf 3326211)) (node (lf 82209907429036952849072140) (lf 1482805) (lf 136904298930391) (lf 3473729)) (node (lf 84628054252200188107210772) (lf 12953428125) (lf 15638257831) (lf 3178869)) (node (lf 123705863905425) (lf 5436448843) (lf 13577380161131920359472) (lf 100067235512366))) (node (node (lf 900812294652502150) (lf 792729753094504590) (lf 7852499029) (lf 3244315)) (node (lf 5570256915) (lf 1396146674501828630) (lf 1810525) (lf 3440975)) (node (lf 3959644171) (lf 1679561) (lf 136905372803273) (lf 3506557)) (node (lf 56628003266567) (lf 8707854109071898132620) (lf 68727597867061) (lf 126456051843126))) (node (node (lf 24740957921293) (lf 62126769446929) (lf 12617996333166656897046) (lf 3211559)) (node (lf 99516071190675) (lf 66524279136281) (lf 1135028616360984732) (lf 3375457)) (node (lf 14832345237) (lf 127008023044231) (lf 68727060930637) (lf 1179664)) (node (lf 7046766631) (lf 53331750412361) (lf 16712106216) (lf 117660629778496))) (node (node (lf 5301723147) (lf 1466419) (lf 66526963769431) (lf 3309875)) (node (lf 47832446984199) (lf 1414162721943142426) (lf 123709622460577) (lf 3391851)) (node (lf 4362346521) (lf 14027399305) (lf 1925327) (lf 128653061865496)) (node (lf 58827831894059) (lf 123709085573321) (lf 8658067577) (lf 1753174))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20de3b082510f4d 0x1e86128825f0f41 0x1e843a9824f0eb1 0xf8c27183c88f43) (w 0x20ee1bd83449073 0x1bc241ec7a10b3d 0x1d0c322483f8e86 0x19ba420c69b0c8b)) (q (w 0x211637a88438e5a 0x211e40c8529103d 0x1a6a424c4910ef9 0x12443c0484b8e86) (w 0x1a8a426c831103a 0x212440c46a38c56 0x1cb43954849904e 0xd1234ec69d109f))) (q (q (w 0x1d0c3354851894a 0x1cac39686e28cd7 0x1cae27284f88dc7 0x1b7a429c5290ba5) (w 0x17f242ac16f0c8a 0x1b7a42bc62d0e82 0x1d0c3a048598e86 0x21762fe86df10b7)) (q (w 0x1d0c346485f89f2 0x20941fa876290c3 0x1bde31386f690c7 0x216c39448658a3a) (w 0x1752433c5fd10b7 0xeac41d48698e52 0x21b63a1870a90d7 0x100c1a2486f8e82)))) (q (q (q (w 0x18ac327440387fa 0x18d6373863490e3 0xb32439c1bd0469 0x19ac385487583a6) (w 0x21de12783348cd7 0x1d3243cc74b0bf9 0x193e32785fd0c56 0x21ee33887130c95)) (q (w 0x1f0a43ec0e70595 0x20f243fc825039e 0x1394406483d8a52 0x220e0ff82369103) (w 0x22160c381830ec1 0xcd427c85d10b3d 0x174634d86df0e16 0xaf233dc7330cf5))) (q (q (w 0x21b4378488785b6 0x21b629184708de3 0x1a6a444c87b02d9 0x129c2f2488b90c2) (w 0x223e25985e4911b 0x2106199884102dd 0x224639c873b0dc1 0x1a84449c6e70dc9)) (q (w 0x1b0638986c08d43 0x141a44ac2770671 0x1b9c36148978822 0x1a1a44cc6730d87) (w 0x1cec34746258c4a 0x1f8244ec6471137 0xc9a44fc80d0c22 0x1aba450c3390446))))) (q (q (q (q (w 0x228e32d833d0c42 0x135426883ff0689 0x17f2452c5030a0e 0xfe428247478e8e) (w 0x12c4255834509aa 0x13441a248a7914a 0x126c42848a989aa 0x1a86350833290a3)) (q (w 0x19c2455c4e70ffd 0x240a448ad8c4e 0xfe41a241498296 0x22ac27487ee8297) (w 0x1b4639686d09157 0x1922457c4610c92 0xed42fc48b18c4a 0x1c5a459c3450b92))) (q (q (w 0x1d2245ac59f0c56 0x22de2fe86710e26 0x18ac33a48b98472 0x1b5636a82391177) (w 0x1ce2459c8b30a09 0x18a432648bd8e76 0x22fe25385e08c53 0x1ef43f182db103d)) (q (w 0x1a2c39a86529183 0x99c0d848c38352 0x231e13281b0918b 0x196a464c6a70679) (w 0x16b2310c1a90c42 0x231a32dc6230e36 0x226c34248c784ce 0xbea342c2c305f6)))) (q (q (q (w 0x1d0c35e48cb851a 0x22a2466c6df0d7b 0x102c28048cf8822 0x170c29f88a9068a) (w 0x20ca468c5e10bca 0x192a469c8290a76 0x235e1e688d58d82 0x236630185ff103d)) (q (w 0x236e303860d103d 0x23763de86090f89 0x1a1a46fc3210361 0x7bc0d846879086) (w 0x88c2f085e50562 0x210e0d083390966 0xabc228815f01c9 0x189c325816e91c3))) (q (q (w 0xaa416446718ce2 0x2396463823d11c7 0x2382457c8af02dd 0x238c46348e1818a) (w 0x13a43ff48e783aa 0xccc425874091d3 0x14a428d484b8bfa 0xbc646182f091d7)) (q (w 0x392461c50b1035 0x19c411c42ab8556 0x23be09d879491db 0x1b9c3a548f18fa6) (w 0x5ba326c64d0e97 0x182441848f38c9e 0xb2a46dc8db103a 0x23de08188f58532)))))) (q (q (q (q (q (w 0x108247cc6270e21 0xbf2210c3410686 0x1cb438e48fb83fe 0x23f62d586910e3b) (w 0x17b238cc7430e31 0x6f440747438b66 0x1ca42ec48ff8f76 0x240e34d83309203)) (q (w 0x8ea445c88b05f5 0x1ccc30946878d0e 0x6a40018651120b 0x24260fc8201120f) (w 0x8ea485c73b0e35 0x1cec379490d83fe 0xe0c01e471b8e36 0x20b416d87e6921f))) (q (q (w 0x185430980029223 0x185645e870c8c27 0xbe2386c5b30b59 0x1cec3364913851a) (w 0xa3415f49158d1e 0xb6416d8782922f 0x6ac0d683269233 0x1f640ff87ae9237)) (q (w 0x10062008344923b 0x1472315c62b0d2d 0x218439b4697837a 0x248626485e8923f) (w 0x248e1fa82510b3d 0x1a7a492c5290bb1 0x1a7e19a87110c4e 0x1c02388c44d0b91)))) (q (q (q (w 0x24a634989278e26 0x1722495c2b10bf1 0xbf2496c5f90562 0x1bfa494c5511252) (w 0x18ac17c46ff8e76 0x19ae3358236925f 0x145a364c7330d91 0x16cc3fe49318a4e)) (q (w 0x24d620285009267 0x93c3d6824d0ecd 0x17ec49249378456 0x24e62ac85ee924b) (w 0x1faa49dc27f0595 0x125c1a2493d85be 0x24fe239846d06ae 0x11cc236837506c5))) (q (q (w 0x12741ab84709283 0x25162ac859c9287 0x11ca37ac72d0de9 0xd124a3c0250052) (w 0xe0c1a249498896 0x12741a2494b889a 0xd74239494d892e 0x25462578344929f)) (q (w 0x143a4a9c27f059d 0x153a4aac5550afa 0x1c042cd82350a2a 0x188c313870b0cda) (w 0x1a3434786930c5a 0x7fc2fd855905fa 0x16cc24285d68c47 0x1f9428587e68c4f))))) (q (q (q (q (w 0x1a3629385e48c5b 0x1792347c4450861 0xffc0a5470183de 0x255e45682368297) (w 0xce233ac8b50ce9 0xf4c23548b58482 0x6bc13e833892b3 0x2414353495b835a)) (q (w 0x241a353c33d0006 0x140a482c2810516 0xd124aec46d088a 0x110c218495f8822) (w 0x141c1d9850292c3 0x25962b785f892c7 0x140a4b3c345089a 0x6a24b4c50510d6))) (q (q (w 0x88c19c48a39146 0x14141bd850292d7 0x25be22685f892db 0x168620585a1068a) (w 0x1372350c6a109e9 0x13e226dc4db0686 0x1b9c38a44dd87ea 0x222e44583328e2b)) (q (w 0x1e7e3cf80770ea9 0x25c627480ef02d5 0x14124b9c89d02d9 0x175a4bac1a3081a) (w 0x16cc42dc5fd10b6 0x25e642e84f492ef 0x25c44bdc89d05f9 0x22c40b7497d8276)))) (q (q (q (w 0x1814198497f857e 0x140c0cc841a9303 0x260e1a183410a02 0x15322b8c3b90ae1) (w 0xde401f49858ab2 0x12ac1a2403f803e 0x12a44a849878962 0x102e205895e92a3)) (q (w 0x1db24afc13b02d5 0x5b24c4c74f02ee 0x1b92326c5fd0c9a 0xfbc2cc46e58e2a) (w 0xf7c27c47158a56 0x263613a83389317 0x1b4a4c7c1e703b1 0x1d2e23085fd0e96))) (q (q (w 0x25e24c8c7450bf9 0x73416649938992 0x1ce439d8744932b 0x17a43a2c5fd0e73) (w 0x38e071812e932f 0x17aa357c6af0679 0x68445349998e6e 0x1d0442c84f29337)) (q (w 0x166437885168e83 0x1b4e37386d28de3 0x1ce62fe87390bdd 0x1d323a5c0fd0e95) (w 0x17f417f88598c56 0x1a263528688933b 0x267e2fe82bf0e9a 0x2686235802708d9))))))) (q (q (q (q (q (q (w 0x11aa4d1c6890585 0x11aa4d0c9a106c6 0xf8c2ce49a588ea 0x26a624f85e0934f) (w 0x214a4d5c49f0a01 0x940ec49ad90ce 0x5aa4d7c2c90596 0x21bc2fe49b181fa)) (q (w 0x26ce294851690df 0x17924dac0cd0595 0x1aac19e49b78a7a 0x26e629d85dc8d57) (w 0x151a4ddc34708dd 0x1ab419e49bd83d6 0x1b8e37185d28d5b 0x145c28e81df0a71))) (q (q (w 0x270624f89a0937f 0x17f23a0c7410bf9 0x3f415f485990b2 0x216642c82fa9387) (w 0x11aa41cc34b1071 0x6cc28c49c586b6 0x272603c816c938f 0x5b24e5c3470799)) (q (w 0xaaa46bc07911ae 0x181c42940c7818e 0x214e08389948557 0x260a26ec60d09b9) (w 0x13ec2d0498389a6 0x1a8630886a08b43 0x212a46bc4eb11ad 0x182c2e849958c0a)))) (q (q (q (w 0x187630e80028ba3 0xa30fc61f0005 0x186400146178c2e 0xe30d80028c33) (w 0x6a2061c6390185 0x194c0d4461b8ca2 0x194632a81a88c73 0x6a2329c6570351)) (q (w 0x1a0c15341a98cb2 0xcf6354833c854f 0x17f232ac74d0bf9 0x1cec32045fd8e92) (w 0x18f6396863c8c83 0xa9a061c72d0185 0x1c4c31942a78e5a 0x190e37386428c67))) (q (q (w 0x1baa31bc6a50c6d 0x1ccc35846578e66 0x1976399865c8cb3 0x1ada331c7330cc5) (w 0x1cd430b46838e6a 0x18e639a86388c2f 0x186219ec7350679 0x1c9c32846198e4e)) (q (w 0x1a9639386aa8ca3 0xa354c7090d8d 0x1c2432940038e12 0x1aae36e86cc8ca7) (w 0x1ab230ec6dd0c39 0x1a6433446ad8dba 0x1a0634c86808cd3 0xcba30fc6990c3d))))) (q (q (q (q (w 0x13a44d846998c0a 0x1ade303883c8d63 0x25f2208c4110b41 0x13a43a545a182ea) (w 0x120c23c86ac8d8f 0x1b761d685008d9b 0x17aa373c89b05f5 0x228a375c991117a)) (q (w 0x85a384c52f0a62 0x1a6a110c3070442 0x21bc2ce471390ae 0x1b9e37386468e4f) (w 0x15ba396c8d502d9 0x3d430f456f844e 0xcd2399c16f01f6 0x66428247358e26))) (q (q (w 0x1d2626b840d0e77 0xcca30ac6150bd5 0x25cc17e474b8482 0xcd434e85d88e9b) (w 0xf9c39683ca907b 0x1c9a396c17d00f2 0x43c00547278ab2 0xb224bec10d12e7)) (q (w 0x193c4b849b183ce 0x21e4314816a939b 0x1d41a783cc939f 0x1c4e389833080eb) (w 0x273a4e8c559132d 0x39c23849d381ce 0x275e13f887c93ab 0x1bf24ecc5b10b51)))) (q (q (q (w 0x242c2d449db8c3e 0x272632789c893bb 0x228a4efc17d12e1 0x9f24f0c5610abe) (w 0x16aa4f1c3390446 0x21bc2cc49e584fe 0x27a607788f293cf 0x17822b7c56f0bf1)) (q (w 0x27b62f689eb8b62 0x11ca4dac0d31369 0xf8c3a049ef868e 0x27c60f285368e83) (w 0x1c1a4f9c61f0d69 0x112c4b749f58c42 0x15642f4496f925a 0x11ac06684308bd3))) (q (q (w 0x1c142b149f788e2 0x27e608584708ac7 0x27ee1d283a10791 0xf24024800f0c3d) (w 0x27c42eb49fd879a 0xadc14949f18ba6 0x1a9436c84ce856f 0x16a4060842a8db3)) (q (w 0xc6c0d849ff8b56 0x280e13d83389403 0x1241c74a05832e 0x15321e4c3cd0792) (w 0x13d22a6c3a90742 0x17a2448c5ed1122 0x31c09745e98b66 0xc1c18b8216940f)))))) (q (q (q (q (q (w 0xd7e1af84709413 0x282e18382a90535 0x1412506c69b0669 0x173c2f64a0f8816) (w 0x4c447081328b9f 0x283c24b850291c3 0xd041b989f69423 0xd041ac89f69427)) (q (w 0x285e21185ac942b 0x3140724a1984fe 0x81a062c1310266 0x13da332c6510cca) (w 0x15a42fc4a1b90ba 0xd642518470943b 0x288623a85e0943f 0x118e21480f508c5))) (q (q (w 0x126625184990689 0xd12511c10f06bd 0x1792256c4b5095a 0xecc41d44b58a76) (w 0x14fc2f243b38896 0x20ee2e585e08a7f 0x46e050811b02dd 0x1982512c5c50bbd)) (q (w 0x187c35d46618c3a 0xf341e4807f010a 0x16a21e4c34b08c6 0x11ba513c7470e3a) (w 0xac42e54a298846 0x28b62a085e49457 0x28be2a381ad0b95 0x5aa518c3870aa9)))) (q (q (q (w 0x18e433b4a3381da 0x170c2f0426184c2 0x150429d81d88cef 0x16bc15185c0946b) (w 0x16c42f14a378b52 0x1b96372859c9473 0x28ee1a285671259 0x28f61a0835713ed)) (q (w 0x6c2359c33d0d65 0x29061908a3f863a 0x290e12a825b0c41 0x6e629881b90a31) (w 0x5ba522c2b50ba9 0xeb44a44a4781fa 0xfee1fd84009293 0x100619f8343096d))) (q (q (w 0x13e225bc2030aa5 0x15a449646e38dc6 0xed41a24a498686 0x17642cb83349497) (w 0x224c427869b09f2 0x165e43c874710ae 0x28ea526c5290b3d 0x9fc1644a3b9152)) (q (w 0xa4c34086ae949f 0x294e2e285e094a3 0x141c28284af1151 0x25fe076897e94ab) (w 0x254252bc62b05f9 0x11342e54a5987f2 0x137252ec5df14b7 0x2242372c3f50dca))))) (q (q (q (q (w 0x17520c6c4c9031a 0x33400548919182 0xd742384a5f804a 0x298e250847094c3) (w 0x11c2532c2e90f89 0x14d44f049cb9396 0x16cc3e245358a66 0x4f409f861e94cf)) (q (w 0x29ae171833094d3 0x29b612182490c35 0x29be26b84d30689 0x6a2538c2e10661) (w 0xc1a539c2430492 0xba42eb4a758552 0x22be07788ae8baf 0x1e1a53bc4070a09))) (q (q (w 0x1d244c34a7982ea 0x2b40f6803e94f7 0xc7c500403f8152 0x93c294883c94fb) (w 0x29fe047800a907b 0xc2c540c3090361 0x584112806a9507 0x23ec48f893880d7)) (q (w 0xd7404983d8923f 0x2a1e0d98238950b 0x28be2f28a2f0bc1 0x2a1a38dc71b0b51) (w 0x297c2384a879176 0x8b42a74a5f88d6 0x1bdc493859b0a32 0x8e2544c5fb11f2)))) (q (q (q (w 0x7fc33546758cea 0xeac20c466b928a 0x2a36065800a9517 0xb32547c55d0bd5) (w 0xa3415e4a9183aa 0x245648a82fc9527 0x11c254ac1ff1035 0xd761ae894f0886)) (q (w 0x93440e84090ec1 0x2a543e84409849e 0x6b414e82ca952b 0x241a54bc2cd03b2) (w 0x16a20dbc1bf036e 0x132448f4a998a16 0x2a7612887569537 0x16c430ac6150b35))) (q (q (w 0x2a7e2f285e10a4e 0x8d2359c6b306a5 0xddc2384aa19176 0x8b417c4aa38702) (w 0x17d45154aa5857a 0x175e24285d69457 0x8d417c81b3149d 0x2062527c8bb0c56)) (q (w 0x134c0a54aa7837a 0x52c2834aa98a0e 0x25264a485049557 0x254a556ca5914a9) (w 0x142c40849538366 0x2ac62ac85ea955f 0x1782559c2a90539 0xdd41b24ab5889e)))))))) (q (q (q (q (q (q (q (w 0x17402f8906956f 0x2aee28585aa9573 0x2af604480770eb5 0x22ae440849f1155) (w 0x167a55fc34b0799 0x2244794ac187ce 0x2a9e55387bc9587 0x1d62562c0fd08bd)) (q (w 0x1de2563c7e3030a 0x4ec3c64ac98302 0x4ec3cc4acb8f96 0x132427a4acd8fae) (w 0x22164428ac6959f 0x1f72563c3e30795 0x24bc32a4ad1849e 0x2b4e04487dc925f))) (q (q (w 0x81456ac61d0ccd 0x1f941a587de95af 0x14942be85108fbf 0xd8c1a0843095b3) (w 0xfd43fc4adb88e2 0x258456d4add87ca 0x2054248877895b7 0x2b86069829c95bf)) (q (w 0xd12571c1d3059d 0x132440b442d885a 0x16cc3b54ae58f22 0x140c4b184de95cf) (w 0x2bae28587be95d3 0x2bb613282671501 0x137a577c4750a0d 0x2032578c33f0682)))) (q (q (q (w 0x2bc44b64ae595ca 0x12fc23a850295e7 0x72c048823e95eb 0x104c1a2409184d2) (w 0xe044de41cb881a 0x179257bc5df0bc2 0x172c2268341137a 0x18042f54af995ee)) (q (w 0x107419f841e95f7 0x107e1f184f6883b 0x93c57ec5290b35 0xa8405c82b695ff) (w 0x2c062058500856f 0xd8a38dc71b0a2d 0x2c0e21889f7000e 0x279e300855913cd))) (q (q (w 0x8e2582c1ff0a9d 0x182441a48999132 0x151a46cc8d91042 0x17f2583c5790b06) (w 0x1dc2432c50b10ca 0x1dea584c7d9090a 0x207a585c47f090a 0x2c2e58587830902)) (q (w 0x2c3640084910eed 0x2b82587c2670671 0xd0c20d4b11855a 0x2c344044b138682) (w 0xab41644b0b9616 0x11b458882ca961b 0xddc4d04b158bc2 0x111c2184b1788d6))))) (q (q (q (q (w 0xb24065829c9633 0x261c44b4b1b859a 0x105455e4b1d867e 0x5d45194b1f880a) (w 0x11841a5880e9467 0x11d42f28b0a9643 0x2c9613981b09647 0x9d40d84b2784ee)) (q (w 0x52a595c2711653 0x141a596c505092e 0x2243db4b2f929a 0x28ae2278a2a9663) (w 0x2632599c0d10d1d 0x18141994b35833a 0x25163008944966f 0x24e23a1c5ff0e85))) (q (q (w 0x13a456249398c02 0x2b8e0878ae2958b 0x118a509c37b1425 0x17fc535446389d2) (w 0x291e2748a4694d7 0x2bfa20fc60d083d 0x180448f4aff8c0e 0x2a6e3068a9a923f)) (q (w 0x25da4d6c6071359 0x18343a049778bfe 0x1b9630686e48e83 0x22ba0c6c6030319) (w 0x182437148af89d2 0x13a627487328dc7 0x2a7a375c5ff0dd5 0x13ac1e447338c02)))) (q (q (q (w 0x25c00280988793 0x2663068714812f 0x107a38ac4e3158d 0x181c2f4441f89c6) (w 0x1d0627187408bd3 0x20f2396c4eb0e59 0x1804335483d8c1e 0xf9403d83cc8cd7)) (q (w 0x1e72270c4e10696 0x146254fc82102f6 0x224c27a4ac78a16 0x25442f04b398992) (w 0x2cf61a5851a9677 0x2cfe14e800703b1 0x2d063fe834b1051 0x2aca5a1c1d515ed))) (q (q (w 0x2ace16682c90196 0x20d25a2c1ad1635 0x14025a3c8290a52 0xd041a184450836) (w 0x2d2e0e78b1a9693 0x2c6a0e1c65f0385 0x12fc5074b4d83ce 0x2d4615885de969f)) (q (w 0x2d4e3b083e70fe5 0x2d562ef82ad0595 0x2d5e41185291059 0x51a5acc5b31015) (w 0x149c5634147800e 0x297652e85e496b7 0x16925aec10b0595 0x14a45604b5f89fe)))))) (q (q (q (q (q (w 0x2d8e14a81b096c3 0x20ca5b2c4470b95 0x2d244fb4b678b66 0x2dae28589b296d3) (w 0x17525b6c44f145d 0x19a43574b6f8a52 0x4e409b861e8cd3 0x2dce23d86ae96e3)) (q (w 0x2dd6183831516c5 0x2dde138827516c5 0x940e68b630595 0x2dee52186ae96f3) (w 0x8e01180210599 0xdee1be837b0bc9 0xdf624f84b30225 0xb2a5bec2950b95))) (q (q (w 0x242c2d54b7f8192 0x2e0e31c81c29703 0xb225c2c10d0595 0x73c5b14b8783aa) (w 0x1d0a5c4c2cb059a 0x29725c5c5ff0e8a 0x7b44704b8d8a82 0x2e3e0d083390a06)) (q (w 0x278429a84830ba5 0x68419c4b918bfe 0x2b2c03b874c9727 0x10ec359474d8f96) (w 0x16ac1b683a308b6 0x154c2a782c30b5e 0x189438e851d0a32 0x1a4c34886f7124e)))) (q (q (q (w 0x1fd4146850b05f2 0x6cc0e681d10f6e 0x74600687cb0fee 0x1d6c19188810e99) (w 0x7fc0e881f30066 0x1fdc2bd87a30f96 0x150413b830f0aea 0xc8418e81b10016)) (q (w 0x1d3445588d0972b 0xcc3ad8323172a 0x1f2c0ff81d103e6 0x15d43fb857b0f46) (w 0x2c2a08277061e 0x624190831d0362 0xd401987750eb6 0x1e8c0ff81d103e6))) (q (q (w 0x1e343e5800b0af6 0x15042ba87f70646 0xc8418e81b104ee 0x4ec3c84033861e) (w 0x1e5a0e8c16d0313 0xbe417d81ff0276 0x744323874d9136 0x10bc06a827f0f9e)) (q (w 0x48c0938149157a 0xd1420781a7094e 0x15ec1bd88810f4a 0x170c2d2840b07f6) (w 0xc3c2ef85e50be6 0xce40b985750646 0x35652082770a82 0x208c40d84e11009))))) (q (q (q (q (w 0x1b0411d81ff0eca 0x1f3c0e8864b115a 0x5cc0a4805b0066 0x854545857701aa) (w 0x129c04b85750642 0xc3c2bd87a5157a 0xdec20c83b71102 0x4a40f981b30b4a)) (q (w 0x69c2ef85f30bca 0x150413b83390646 0x24a2019c5791482 0x142c40740d583fe) (w 0xdec2078344824f 0x9dc2f985c30b4a 0xcc2ef8a410a82 0x2d7a019ca410a82))) (q (q (w 0xcc2ef85e50be6 0x290413b85410672 0x4a62bd87a48067 0xfee07e80ed0eed) (w 0x10663d981ff0f81 0xf32270c60910bd 0x3bc3e647a389d6 0x3bc3dc48ab8ee2)) (q (w 0x1d821fdc3fb0ede 0x23b23dcc17d0302 0x1f4c0768077037a 0x1d92494c7710eae) (w 0x1952545c1ff00ee 0x6f44134aa19542 0x22442a4b5f8f8a 0x18042fe4b95883e)))) (q (q (q (w 0xd2c04483ce972f 0x2e6e07e82c09733 0x2bfa5cec13b1465 0xcca34fc24f0d3e) (w 0x2e7e34d8aff849e 0x15ca145c28b0585 0xa940d443bd877a 0x2243f9457383ba)) (q (w 0x2e8e04488ec9743 0x18725d2c17f0ef5 0x16c45104ba780fa 0x24dc3d087e89443) (w 0x1f040de8822926f 0x261a5d4c2391106 0x5fc3be4bab89ae 0x1cd616d8734975b))) (q (q (w 0x17525d7c07702d9 0x1304356486790ce 0x2ece2d985ea9763 0x1aba5dac5b31359) (w 0x262a5dbc4c50982 0x13145d8498b891a 0x2ece2ac8bb29763 0x2ee616e82d50c41)) (q (w 0x6c25ddc1c90361 0x153a5dec3170626 0x187c5db4bbf924e 0x121c24689e09783) (w 0x2f165ac89ac9787 0x215c39b85cf12f1 0x184a2e7c8571206 0x14ec2ef4903827e))))))) (q (q (q (q (q (q (w 0x2f2625985e0978f 0x23ca2b1c6510ac5 0x2efc5cb4bcb81ce 0x295c32a4bcd8ab2) (w 0x13940c3871294af 0x1c263848518979f 0x29ec5e8c4070a0d 0x140c26981ca94f7)) (q (w 0x2f4e3a489870a0e 0x1e3c26483e51435 0x2f5e18f81b097ab 0x231a5ecc1930671) (w 0x8fa5eccbd90636 0x132450d4bdb8366 0x1804440880107ea 0x2f7e0e5850697bb))) (q (q (w 0x261a5f0c0f90c25 0xdbc3534be387f2 0x10c22080b5001e 0x13d427b85ed074e) (w 0x55c0aa816d02d6 0x190c31488930e6e 0x132417d869510c2 0x10e30184e50276)) (q (w 0x243a05ac3e916f5 0xabc096812b003a 0xdbe0a5850082af 0x17021d3c56912a1) (w 0x16c450b44418876 0x283c254850289cb 0x141425581ca8b83 0xa3442c46438a06)))) (q (q (q (w 0x243e3038b6e90c3 0x232a50bc3f51435 0x26525bdc6471136 0xdb429c4be5849e) (w 0xb0a5f3c5190a3a 0x240a5f4c23b02d2 0x15642cd4903827a 0x2fb6481861a97d7)) (q (w 0x24125f0c0f317c1 0x7dc0fe81bb036a 0x24be0ff892e97df 0x135c0a589510a0d) (w 0x135c4a84bf189a6 0x16ba5f9c5050a0e 0x1434220c5ab0882 0x186c31086570e4a))) (q (q (w 0x14342db85aa8caf 0x2e9a392c6ed0352 0x7dc11a4ba78106 0x1cee20a873a97eb) (w 0x14025fbc1a314ed 0x22a42814bf988ea 0x2f3e3088bce97f7 0xcf619e86d70929)) (q (w 0x2be224ac1ff05f1 0xbea36bcaf7055a 0xe042f04bfd93ae 0x289651285c50a8e) (w 0x212a4fac9f50ac9 0xe1c1ec4bff849e 0xe8c38385649803 0x1c1e58285530c42))))) (q (q (q (q (w 0x2f9a601c1c91635 0x301e3108c058dfa 0x29ca017c02f0141 0x6bc58d4c09974e) (w 0x30364a885029817 0x6cc607c0e70599 0x22a2608c23b02de 0x67c3214c138826)) (q (w 0x7fc48a88828c87 0x6b40ab82c69107 0x9bc4d741578552 0x9d452042c78a76) (w 0x16cc3ce49158672 0x305e16d8786982b 0x205260cc3e510bd 0x1a8c1994c1b88fe))) (q (q (w 0x307e0a28b74983b 0x502610c06f11e5 0x8ea0a0c6190c7e 0x29ca31fc16f10f6) (w 0x1d2c055487b8c3a 0x308e03b875e8e97 0x1eea12cc2590669 0xd2c34b4c2581fa)) (q (w 0x30a6168861a984f 0x30ae1a285450bc9 0x8ea616cae51435 0x1e44794c2f8096) (w 0x1e9456988f29863 0x30d603b88f29867 0x23ca61bc603102d 0xe1401e4c399846)))) (q (q (q (w 0x1d6c1f18766870b 0x11641e64add95ba 0x21e442f88f30d86 0x30f629e81b09877) (w 0x1fea61fc2db1029 0x113c5be4c419586 0x311651585e09887 0x1fc2623c6011039)) (q (w 0x1dba624c4f907ca 0x1dca532c91914ca 0x5ba48cc919127a 0x312e077893d8112) (w 0x1b62626c3170361 0x2dc43574c4f8872 0x314e35887ba98a3 0x22e262ac0770ecd))) (q (q (w 0x9e40d848b9837a 0x6f41a5886498af 0x316e1f1885e98b3 0x31763b482db0ea9) (w 0xa6a4d3c24f134d 0x21c40b64c5f835e 0x318e309870298c3 0x131e26384c30d5d)) (q (w 0x273a543ca870599 0x226455f4c658276 0x2b2c4e74899837a 0x39c5434c679586) (w 0x31a64798655150f 0x2246344c6b957a 0x31be03b8c6898db 0x1ffa638c1b30599)))))) (q (q (q (q (q (w 0x2d8c4d74c25984a 0x51e002814698e7 0xb3263ac1eb1635 0x24744164c7783d2) (w 0x31e62a0888c923b 0x8ea080c63b0201 0x384096463b916e 0x1a1e34382c281c3)) (q (w 0x179245bc60f17fd 0x15643fc49319262 0xac42f04bff8fee 0x305e60b879a98f7) (w 0x31f63db82db0ff5 0x217a0c7c18f1095 0x63a63fc47d07be 0xa34552418f8c22))) (q (q (w 0x31de63b8130954b 0x14e2615c6771855 0x1094353453993b6 0xe241ef81bf084b) (w 0x118c432845d0716 0xd2c23f8b99157e 0x1d1c36885fd0d82 0x276e0bd878a8713)) (q (w 0x1e22514c4751451 0x30ec5654c8182f6 0x67455e8add02da 0x195443881730326) (w 0x320e0de8ac69877 0x204a642c1d10f9d 0xc2c0d84c878c1a 0x322e61b880c9913)))) (q (q (q (w 0xc6c595cb2b0671 0x1d745ea880a991b 0x20ac019882c97ab 0x2dbc3ec4c8f905e) (w 0x2902648c7d30fae 0x1d42649c33904ee 0x1d5a64ac17b030a 0x180c4194c97830a)) (q (w 0x7fc4154c998c1a 0x2f543f74c9b8fae 0x42c5038b5c97ab 0x6b40d7827c940f) (w 0x32760ce8a0284fb 0x1fdc3cb817b1745 0x328604487ca993f 0x1f5a651c0891595))) (q (q (w 0x26345414a9d953a 0x2e52653c19d194b 0x202c3c787ef0992 0x2e56073810b100e) (w 0x32a63fc82510eb5 0x742655c27714f9 0x5ec4af464f8c9e 0x32be264841e995b)) (q (w 0x1e3c4058bdd0eb9 0x88c0d84bdd900e 0x32ce0bb87929963 0x9443ab813b0ea1) (w 0x2d3419c4cb5959a 0x281e1a08a06996f 0x217c65cc3f50ebd 0x32b265dc813192a))))) (q (q (q (q (w 0x7bc52e4cbd81ce 0x6043b94cbf835a 0x30d43ae4cc1830e 0x1e4463287ce9987) (w 0x33140778778998b 0x6040bd876c998b 0x1dd424887fa998f 0x332e1f188129993)) (q (w 0x31aa666c4910fb1 0x18dc08d4c6b8482 0x124441a411b90e2 0x33343b846378f0a) (w 0x333e55e88f2999b 0x1ff2668c4c90f35 0x5ba669c78d0992 0x13243cc4cd580ee))) (q (q (w 0x13744094cd79066 0x334441a44dd8ebe 0x33560778cd499a3 0x33664b880770e9d) (w 0x2ebc3ae4cdb82da 0x137642e84dc975f 0x21763b68caf0f01 0x9d4657c1970671)) (q (w 0x337e36b82cc99bb 0x2132670cb890dad 0x13d427b8cc907c6 0x6043a74ce389da) (w 0x94411c4ce5830a 0x339e409875f157a 0x1e32674cbff0ff9 0x1e62675c7750316)))) (q (q (q (w 0x33ac3a087810316 0x1ff45ff85ee8317 0x20245ac85ec99d7 0x4f45e04ced9016) (w 0x217c1f7807d0106 0x15e440989cf11e6 0x3bc56187f10f9e 0x2f064bc88170302)) (q (w 0x2f1c29d82b114b9 0x12040c08bc0978f 0x33be1a588ae9783 0x3bc0c08ac30fe1) (w 0xfbc627845e99e3 0x204c0a786d1074a 0x33144bc874710be 0x2f042f38cf10af2))) (q (q (w 0x3bc2408181022e 0x25e41868ae49783 0x12040c08c4f89da 0x2f065e0830f1782) (w 0x1f34021831f0f1d 0x2502662c1b11016 0x33c616684730052 0x148e166852308e5)) (q (w 0x328e0b78ca302d5 0x1dc1fa82510cd5 0x1d7c56f8c488cd7 0x246a42acabd10aa) (w 0x1d7a624c275195e 0x308c0b74caf84a2 0x29f40c08c669847 0x33d65a88a5c99e7))))))))) (q (q (q (q (q (q (q (q (w 0x1fe46698acb123d 0x327c5d187cb0ffa 0x132409d891e993f 0x1b7c56f84f4923f) (w 0x224572816f0c8a 0x13b442a87f1140a 0x33ca42ac181022e 0x8ac4d7858301ce)) (q (w 0x33de1f18cd699e7 0xa7227cccd309f2 0x33cc06582c511c6 0x33e629d8a5c99e7) (w 0x76267dcb5514b9 0x331400380d30a46 0xb3413f82a9053a 0x2f04679822b0596))) (q (q (w 0x2f144014cc58302 0x2f164048b0b100e 0x20c227cc4f909e9 0x20d43b4882d0cd6) (w 0xaac3ca4cf38fb2 0x7fc4174c15982a 0x12243574cfd8fb6 0x5b267fc3e907de)) (q (w 0x18a445d823b0096 0x340603e88790caa 0x26d41668029152d 0x2d2e0d68b4a9a07) (w 0x33c43ae8c190fdd 0x21540738a97136a 0x2d2c5e081810456 0x7ac52e81cd1892)))) (q (q (q (w 0x15e466281ad1636 0x60462484dc90ab 0x11b226eccc510aa 0x39c54b8855936a) (w 0x17943b4807711e6 0x2c6c0e681eb1646 0x11d45a581ad0456 0x331426e84911892)) (q (w 0x13760c0811709da 0x2d8a60cc30b18e5 0x2243f84c738616 0x69a682c16f198b) (w 0x31cc1654d07861a 0x342e66f89ae9a13 0x151c1a083811075 0x26bc41dc29514ba))) (q (q (w 0x1d9c57382aa9a1b 0x3062431c76910c6 0x6b45c64d0f8456 0x60462784dc9a23) (w 0xe7c02686a69a27 0x11c41a383cf079a 0x39c07480eb02da 0x6046648c410112)) (q (w 0x2c2c247848908ea 0x3106248811709da 0x137411585771831 0x171c29089f69a2b) (w 0x17945b181b10592 0x11d43ff830b0bc2 0x344c26e811715be 0x111c4fb45c79782))))) (q (q (q (q (w 0x1aca1adc35b138a 0x8bc28e859d07d2 0x142c2ac854f0466 0x345e2bf882c8b3b) (w 0x39c47980830b3a 0x1bfc42b870b1062 0xf043a386f51322 0x1b0c6208d090b3b)) (q (w 0x18dc42488790c52 0x8ac68a85c71a1a 0x13740c0811709da 0x344c248848f0912) (w 0x15e462045c79782 0x344443c86290d86 0x2b7a684c5c71a26 0x1ffa68ac475136e))) (q (q (w 0x20ba68cc475162e 0x242c2f688291576 0x15fc42b89910e6e 0x111c13f8ae51a32) (w 0x16c42e582c9061a 0x13b42f285e115f2 0x345a2e5c1ad08ea 0xb341a381b310ca)) (q (w 0x1b0c620859d08e2 0x2c2c42488790c52 0x342468a85cb0c6e 0x122424784910b8e) (w 0x13b426e8d1308ea 0x13765e08181022e 0xa722cec8571201 0xc8c63345c7863a)))) (q (q (q (w 0x240607385790b97 0x26d42bc8cf10ffd 0x2404165831d053a 0x6045e084dd0aee) (w 0x12f2480c4dd061e 0xdd6236847306ea 0x172a25ec5290b39 0x2d2c52045cb81ce)) (q (w 0x1fba684c4dd1883 0x171a3f7c80718b6 0x26d42e34d1381a6 0x172c2e3c2cb19e2) (w 0xa723f7c7ef0b97 0x7ac0ec89af000e 0x17942f085c51636 0x39c36189ca9a2b))) (q (q (w 0x22456183e310f2 0x13b44268b0b1992 0x1fbc23a8d1508ea 0x2f040c081170456) (w 0x1fbe684890109ba 0x1bc1ec83910931 0x217c47983db0016 0x39c087810d08ce)) (q (w 0x20c479484d9a2a 0x10e4357861f01d6 0x242c40983ef0b5a 0x264442f89791a02) (w 0x17141ce829d0166 0x6cc57b84990b62 0x213416582cd04fe 0x8ac0c08d150ffe)))))) (q (q (q (q (q (w 0x29a45b887888167 0xfbc4d6843f0d5e 0x20c40a8813101e 0xe944e788f30646) (w 0x259a1cec85f12f2 0x7641ab83430356 0x253c236847306ea 0x39c16582cd1a26)) (q (w 0x1ffc4bc84bf073a 0x2cc11584ed0afe 0x29a2059c181022e 0x39c4e788f30106) (w 0x1c8c51b842308da 0x154c1d186ad0d5e 0x142c37f890b160a 0x212448e882d1322))) (q (q (w 0x34542bf8b0b199a 0x11d4244848f0922 0x60408b84ed0166 0x34243f7822b0bce) (w 0xc3c48084dd1782 0x2ce434a40b389ba 0x91e12381a886af 0x1d421bacd111831)) (q (w 0x15643728757123e 0x1e641ab88fa873b 0x1f5c4158a7d159a 0x21c465e43579066) (w 0x13d413f86e90596 0x29f43cb84c90086 0x1d4226ec7d5105e 0x94465a87571536)))) (q (q (q (w 0x944441439d873a 0x1dac09d85c580ee 0xe761ce87db0f3a 0x331a372ca7d1929) (w 0x1d3c62481b10636 0x1c8e0b983390446 0x20c4416891f0f35 0x212605987788fdf)) (q (w 0x21c43af80771909 0x29f457284f50dd2 0x32743728b4b09da 0x1b965a580b30ef2) (w 0x193609d80770c99 0x247c374ca7d0ed9 0x1dc43c287810efe 0x220e28f85de909b))) (q (q (w 0x9c419388e30562 0xd5c1ce819d0672 0x1b944268a7d09ba 0x24065a580b30afa) (w 0x9040ff8a4f0ca9 0x5ec19c87970f12 0x15f453e890102e6 0xe741ab49019696)) (q (w 0x327a1abca7d09ba 0x6cc16580e70b06 0x9c419388e30552 0xd5c0ce83390482) (w 0x2cc372884d14fa 0x1c9a1abcb4b0afa 0x1e5c1208b8b09e2 0x2a7c19c87990f36))))) (q (q (q (q (w 0x29f41ab817302f6 0x13b42be86e51202 0x1dc60843579696 0x226c47d439d830a) (w 0x2d2c53e44dd8c8e 0xf4071829c89e3 0x11b450a80d30862 0x38e0858b5d1446)) (q (w 0x20c46688a170ed1 0x4b422480c68dcb 0x31e0858b5d08da 0x23ee405866b0f99) (w 0x1784158851f1635 0x24061ab84750bca 0x1e043bf866b0e9d 0x201a335c7710f0a))) (q (q (w 0x23ee402875d11f6 0x1f62426cc491099 0x1f323f7c8350fde 0x201c3c7880b123e) (w 0x31c3f7847f100a 0x11fc07188fa818f 0x2d2c23a8cf30cd6 0x67427880c681c7)) (q (w 0x15f448080e3109a 0x2cc1ab84750aee 0x38e57c8b1a818f 0x342c4f181230bc1) (w 0x15d407181ad0562 0xd5e063822b1092 0x26bc13f80430dd1 0x1dc43c287231892)))) (q (q (q (w 0xaa44d744f18136 0x9c453e83270cd7 0x1ba60ce833904ea 0x2cc115835709e2) (w 0x14a44914357818e 0x1c8e655833889e3 0x34c54b47ef8326 0x11c423682cd0052)) (q (w 0x1ffc426c10b16ba 0x20544bc847508fe 0x8ac3f78c9515ca 0x31c1ab884909da) (w 0x240601481d891f7 0xc6c48fccb713c5 0x212465d89238326 0x1b924b3c22b11f6))) (q (q (w 0x248c64a87ff08fe 0x23ec4b38475109a 0x31c1ab88490456 0x10c4eb8cac86af) (w 0x2802021ccc70eda 0x18a4021831f1892 0x2cc3b8878510f2 0x2cfc58d46e586ae)) (q (w 0x26bc154884d935e 0x1ba437248fb9236 0xd5e1ab80c70456 0x1db4021813b09b9) (w 0xe74502874e8087 0x2f3431488bb0f02 0x10c28588790caa 0x1e143bf877d03fe))))))) (q (q (q (q (q (q (w 0x31c1ab80b30ee2 0x1d9c2ac8afc8087 0x2aea1abc76b0eca 0x208a1cec82b16ce) (w 0x137641288291766 0x29f4372c1ad196d 0x23ea021c0430326 0x10e02180c70456)) (q (w 0x2ca456e40c78646 0x30ec42f833912d6 0x19343b446e988fe 0xcc64e87d90f36) (w 0x248e4af87908c9b 0x26744b3c1ff1021 0x39c0b482cb04fe 0x18a406381d11246))) (q (q (w 0x272e3e7857d10f2 0x25ac18e81e70361 0x30ec3ff49d78672 0x319c07382cd13ae) (w 0x10c42480c70c9a 0x10c4e5857f0b96 0x39c49d82fe8c9b 0x74449181ff02d2)) (q (w 0x21e431488110f9e 0xbfe06386550c56 0xc74374464d8c9a 0x15fc4e585ca8dd3) (w 0x1ba43ff45cb8086 0x15fc32685751092 0xbfe17f85cb0086 0xbfc0b989151929)))) (q (q (q (w 0xc34021c0c70086 0x25e45108996818f 0x1564063876d0992 0x15f43bf8bc70f02) (w 0x1dfa063c0b30f0a 0x1dd4264857f1272 0x1cdc186885d0eda 0xdd43c088570dbe)) (q (w 0x8ac3c28783018e 0x30d2059c0430166 0x32745c4876901ce 0x25e2063c30b178e) (w 0x1b7c27c42ff99ae 0x274440b44f990ae 0x11d42f085b11026 0xc34572881112f2))) (q (q (w 0x172e021857d09da 0x1cdc1868cd11271 0x20d4418882d10ae 0x2cc2be80c70b96) (w 0x17b43b540c78086 0x286c42b83f50e6e 0x17842d88ae51026 0xce4166819d0246)) (q (w 0x34340d68cbf15f2 0xc34276822b06ea 0x31c05988150086 0xc2c65f81b08167) (w 0x172e19c80c78612 0x5ec2e5830d0f35 0x2ce02180b302e6 0x6c45ea819d12d5))))) (q (q (q (q (w 0x2e5416681cf10da 0xc2427c847508fe 0x212418685770b06 0x343c326c0430166) (w 0x281c1b146e98086 0x2f54166847103d2 0x23cc23a847f01ce 0x32742bc8abd189e)) (q (w 0x2cc3268043061a 0x7a642486e910a6 0x31dc0ce8add1859 0x13e423a847f172a) (w 0x10c424830d09da 0x15fc0f486e90166 0x313c23f8cc289f3 0x2cc02180e70216))) (q (q (w 0x2b1c3b248539092 0x13741ce84f10a52 0xb2c166827f0366 0x1cdc38581e910a6) (w 0x1bd44c8890b10ae 0x2cc32684f90e8e 0x2ce42486e9166a 0x335a0f4c889046d)) (q (w 0x25e442f886307ea 0x2f72278c8570e52 0x173427684f108fe 0x16cc23f818c89e3) (w 0x20a43ca87631006 0x2cc1868c94831b 0x2cc0b98ca50086 0xc3c02144f98086)))) (q (q (q (w 0x1204403404389f2 0x24e440944f98f02 0x120624087788c9b 0xef20c5c18b12f1) (w 0x8ac49b42298452 0x1ba62738abe877b 0x2e8a424c4e71731 0x183c43b485389d6)) (q (w 0x138e271898a90bb 0xb1a431c6031241 0x181c57e42c78a82 0x22260198d1090ef) (w 0x29ea221c4431691 0x6445e949218322 0x24ee2738c4a926f 0x2b0a34fc60f0d3d))) (q (q (w 0x139c62c498b89d6 0x272627589c889cf 0x138a08dc17d0235 0x183c4d344e38c12) (w 0x1cd63058734934f 0x2092393c6010e4d 0x33c21cec831073a 0x171a4e5c2cb15c2)) (q (w 0x206a2e3c30f0af2 0x14d42f549d78ab2 0x213c45e84cb0ba6 0x1d1c4c88b8b05ca) (w 0x5ba265c5b312ee 0xa4c073867f174e 0x10a413f82a10596 0x21c41598a270b56)))))) (q (q (q (q (q (w 0x28163a3871d0caa 0x1fca503c0431019 0x1e1250bc0890af2 0x2b9c2d9807713d2) (w 0x1e0466a87669443 0x27a603b89e89447 0x1dfa53dc7510eda 0x205a54bc76513d2)) (q (w 0x28845118a971562 0x215c32a873710e2 0x1d8c4f4877c9537 0x288c4d6857d157f) (w 0x2a6c32a8a2110e2 0xbac55c809c9537 0x46407580e905ca 0x215c66189770c62))) (q (q (w 0x1d74403807704a2 0x2a6c3bb880b0f1e 0x1e0c4f488088c63 0x18c631889e98ed2) (w 0x2eba54dc4850ef1 0x21c407583ed18a2 0x94432a8cc30236 0x201c245849300ee)) (q (w 0x2a6c3bb878f0eba 0x2afa08dc9e90c62 0x15d454b850b0aee 0x29ec66d813b140a) (w 0x1954510887110b6 0x241a318ca9b0236 0x2745d782450272 0x46431a86291572)))) (q (q (q (w 0xb9417580eb01d2 0x1dc4bb88f310f2 0x1334676409d8eba 0x124c5d78b710d5e) (w 0x3ac31487370916 0x23cc43c8857013a 0x202c3c7875d00ee 0x27a404ec6310eee)) (q (w 0x281c0cd81a30342 0x1d5a08cc30f02e6 0x91609d88ab186a 0x18a43ff8cdb14f6) (w 0x68408c84cd90f2 0x5cc503819b0346 0x18a41228cda8233 0x257a122c87914f6))) (q (q (w 0x39c61c463181de 0x33d468681eb059a 0x68c0b9822b06ea 0x5cc1228a070232) (w 0x46442181a30336 0x32bc5f54245940e 0x15dc67a8a230a4e 0x23e43148a97102e)) (q (w 0x5cc2be85fd10f2 0x281c08c88430346 0x133418787ff048a 0x464421819b02e6) (w 0x1d9208cca070346 0x9160ff8c9b04a2 0xdd62ac886f10ed 0x2042266c8951505))))) (q (q (q (q (w 0x25da31ac81306ea 0x1f3242dcb8b15ea 0x25dc5a3486f9612 0x5f44f44a058b3a) (w 0x1de24f4c7690f06 0x1d42510c75f02fa 0x288408d4a2382fa 0x46c4c681b08237)) (q (w 0x464185830d0612 0x20845728b8a94f7 0xd1c2924a97903e 0x2ffc31a83cd09ba) (w 0x8dc0fa89550a22 0x16cc2f58be3157a 0x1cdc2fe86c1115a 0x12ac43583db10ae))) (q (q (w 0x12fc2f585050aae 0x215c39b8b8b0b66 0x7bc0f38815102e 0xce412089e3171e) (w 0x29ec186822b152e 0x29ec65380430232 0xc6c115891e879b 0x46e08c83cd0236)) (q (w 0x10d4409853313c1 0x17ac0f285030976 0x2e2c2d985d3097e 0x205c14f8a9b10b6) (w 0x1cdc394832715e6 0xce225dca7d10ae 0x205425d863584e2 0x46408d898d0ffe)))) (q (q (q (w 0x46e021880d079a 0x8ac4f1827d1699 0x9f61e681190672 0x205c5c584bf0c85) (w 0x46c406827d102a 0x5d43ce411b8086 0xf360ba879884fb 0x141a25dc17512bd)) (q (w 0x5d4511485b930e 0x29f404e891f9312 0x46c13d8119112a 0xce408d827b13d2) (w 0x5dc4af409d8232 0x21e43c980e70c52 0x6c43e8831b02ae 0x327444a84cd0ec2))) (q (q (w 0x283a4c4c3390446 0x2e2a4f4c5030956 0x4cc2558817169e 0xabc0ab8107007a) (w 0x2a0458e8c9d064e 0x262444a83390446 0x46408d809d0086 0x46408d889514fa)) (q (w 0x39c0bb88f2855f 0xc6c0ab80770f36 0x88c15781b10ed2 0x225404e8c9d0672) (w 0xc9a04ec11b0232 0x220c4d7411b94fa 0x46c15482b111c6 0x32fc06382230456)))))))) (q (q (q (q (q (q (q (w 0x27604e81190672 0xaa415882c70bbd 0xabe5a681b082af 0x22a445942c78672) (w 0xc3c19082c69107 0x27608c809d063a 0x1d3c3be8b610ee9 0x22ce1f386e88233)) (q (w 0x1e9208cc1190f01 0x634413498984ce 0x22f46758ced0dd2 0x13dc36f86e10d7a) (w 0x674572880d15ba 0x8fc03780230226 0xa6418683010b0e 0x72458d82c9059a))) (q (q (w 0x26240d681730f4a 0x8c089418d813a 0xb3418080cb047e 0xc9c3d281c90592) (w 0x6b40c68b930336 0x63604e89890356 0x63435ec5850f49 0x16043d2418d813a)) (q (w 0x6360c6809d0dc3 0x2062507c2990015 0x288e410881d176a 0x29ee3e6847f0fa1) (w 0x2afe40384850f01 0x200e40184850ef9 0x25c2561c5b3102d 0x3bc63249718276)))) (q (q (q (w 0x2b0c4d64ae18f36 0x1e12561c813101e 0x121467647438e86 0xf6c28084bf0e86) (w 0x215c38587370b3e 0x200c55f84750a52 0x2b843c14abf9586 0x25c43ed48099012)) (q (w 0x30544d685b30f0a 0x2b0c17f881c9587 0x18a43948b0b178a 0x215c39b84dd10f2) (w 0x16cc2ac8afa85ff 0x13c4410881d1036 0x215c39b82ff033a 0xbfe5418a7d02e6))) (q (q (w 0x20d440f8cd10e71 0x20c4416855914fa 0x16142c082ff106a 0xbfe0c6809d0f4a) (w 0x18e4345863105d9 0x2d6457382a504ae 0x28144d68c1503c2 0x21e431488570e52)) (q (w 0x20a4265877c84af 0x215c3948c1504ae 0x122c24989e084af 0x17ac2ea825d05ca) (w 0x2d64405875d0eee 0x95c40185291536 0x1f3c42b87290e6e 0x1e0456689cc84af))))) (q (q (q (q (w 0x202455f8257100e 0x1af41958a830f9e 0xbfc0cd81a10346 0x5cc04e82b3031a) (w 0x63404e8128831b 0x32546598760831b 0x27447287a484af 0xce20c6c18d0672)) (q (w 0x1ab212ec7a504de 0x11fc405426f87e6 0xdd440d42ed9042 0x207440c881f1042) (w 0xdd6637876885ff 0xd5a1f9cc6f0ec5 0xdd41f9835798de 0xbfc0d188570e16))) (q (q (w 0xb221f9c1730086 0xfcc3d244cb938e 0x26341ab44f18482 0x215c38582410362) (w 0xf6c57789ac86af 0x18c6294859f0b66 0x1e121e6c3cd0f01 0xd5c1e6863104fa)) (q (w 0xc2c184824109ba 0xd5e42b87370e16 0x1e6c4c6817506e9 0x13c41ab87831506) (w 0xbfe120804305fe 0x14a42ac85b30c29 0x1ebc3d887a90f56 0x284c1a243578f5a)))) (q (q (q (w 0x258c283850309a6 0xd5c18682fe86eb 0x2ecc40d42ff8482 0x1d921abc81d1042) (w 0x9443b58ae71562 0x1dc5e582ca879b 0xf341ce876704fe 0x5cc02183570346)) (q (w 0x242c42b873707e6 0x9443b443cd9322 0xf3440f88310346 0x219a1e6c04307e6) (w 0xfce41085b3108e 0x1e9417f83cd0671 0x134e63687f285ff 0x31aa278c24118d1))) (q (q (w 0x15fc0b984d30346 0x1856120804305fe 0x134c318c1750f25 0x1ce618680430ef6) (w 0x14142aa849710d5 0x17ac25f85570a06 0x9f40fa85b31716 0x2af408c84f1046e)) (q (w 0x1cdc38582410a1e 0x6342fe88ad10ae 0x1e0c0ba879a8233 0x329455e811909e2) (w 0x90430a8739061a 0x21a208cc2ff0afe 0x262c4d68857023a 0x1dec3f985b3108e)))))) (q (q (q (q (q (w 0x207440c881f1042 0x9f62218430823b 0x39c1658cf10532 0x68c55e857f11e6) (w 0x46419c8173023a 0x10c0c682ff0afe 0x20741f9881e8233 0x46608c87a4823b)) (q (w 0xbfe41282510ec5 0xc040738c21047d 0xc245dd82c9059a 0xc2c576833902e6) (w 0xd1c4ea41198232 0xce41e687a487e7 0xf340f38a82879b 0x63408c810b059a))) (q (q (w 0x110c1858bba8887 0x2d7408582cd052a 0x4aa221c18d0232 0x10c07284d302e6) (w 0x298c52f87a50936 0x7640028029003a 0x42c166824103ce 0x207441b84d2803b)) (q (w 0x6740d087a50166 0x160400e833902e6 0xc3414a84430afe 0x63408c8b5d11ee) (w 0x2c6c0f3884c803b 0xa40d6866a8053 0x7447280b3879a 0x34c4f7851a81cb)))) (q (q (q (w 0x2c6c14e81b3058a 0xc7c3cb41198552 0xa763ea81b112be 0xf141b485bd0d65) (w 0x24e44f385eb074a 0x1e5a1e6c0130ab2 0x1f5414e895f0636 0x72428d88f3079a)) (q (w 0xb2c16480e70366 0x21c422985290232 0x1bd442b87370caa 0x6cc384429d8e8e) (w 0xa1c51382c90872 0x156c2ae850b04fe 0xe743eb8b8b0bd6 0x137414e8b671056))) (q (q (w 0x1d1c39b890b0dea 0x132a14ec8571322 0x142c3a386f50232 0x20cc4178829168e) (w 0x14b429588a2879b 0x7ec55981b30a32 0x153c2dd85b90a9a 0x1bdc49385eb0bde)) (q (w 0x2e5c2ac850b0e6e 0x209c3ec882d10ae 0x5cc1e6829d1062 0x63400e80b30672) (w 0x66c1ba40b381ca 0xa760ff8a4e81cb 0x1df44788bfd0975 0xf363ca87d30342))))) (q (q (q (q (w 0x31ba137c3ed04dd 0xfb63ab87a5153a 0x1d0a221c01d0f9d 0x13d465c8491033a) (w 0x5cc572880d09ee 0x124642b87370dbe 0x46416580e71245 0x2e5c37b81730a52)) (q (w 0x12441e6865510e2 0x63432a88710c56 0x141a08cc443003a 0x16044d743cd8836) (w 0x88c0f383270552 0x7405983391566 0x2cc08c88128167 0x6b460140b3902e))) (q (q (w 0x10c3d28a7d0233 0x12464f08afa8887 0xbac17284930916 0x4743bd8a230b66) (w 0x64c42b87370886 0x2314014411d8336 0xb9619c831f0636 0x204c00e80b3023a)) (q (w 0x66c2218820823b 0x2cc00e811d05ca 0x2b944e8401d902a 0x10c2be881b0b66) (w 0x4761288c688167 0x21b429184970861 0x39c1658299059a 0x5cc05981a3199e)))) (q (q (q (w 0x1e940c6801d0b06 0x22408e876a8167 0x1ec402188210346 0x160c0b980b30ffa) (w 0x742c28813003a 0x4763a283568167 0x19546308cb518d1 0x160c08e81a3157a)) (q (w 0x742be804302e6 0x742c280b30f4a 0x47609d82fa8167 0xf32172c043152d) (w 0x14941ac846712c6 0x278c0e781ef1712 0x6c413a83390446 0x14442c187a505ca))) (q (q (w 0x63400e857d0612 0xb9605983390446 0x195445d8cc50471 0x1e9455981b30b06) (w 0x7419c824105ca 0x25344ae42e58166 0xce2175c40d0396 0x7405982e511ce)) (q (w 0x46a172c30d0167 0x7418f8b4b0636 0x7640a82e50166 0x2ce3d880431041) (w 0x39c1658a1919e1 0x26444858abd11e6 0xb962bc801c8237 0x5cc17285b30235))))))) (q (q (q (q (q (q (w 0x46e40b818d0f4a 0xb2c0738a1702dd 0x18a448585ab04fe 0x21e44c885b30a16) (w 0x1e9402188191036 0x5cc08d81a30166 0x1334059c01d0aea 0x63647d811b803a)) (q (w 0x63408d831b1099 0x205400e80b3112a 0x742bd801d0aee 0xa2059c30f003b) (w 0xa6059801d063a 0x134423583d30a01 0x46e38885c9088e 0x206440d8847158d))) (q (q (w 0x32d452b418d903a 0x31ba14ec29d03fe 0xa74415876504a2 0x1bd40c681a307da) (w 0x2acc32a87470366 0x10c00e81730646 0xa419c80b30f4a 0x272c0738c668053)) (q (w 0x274014857f02e6 0xc7419180b30f4a 0xc8418e82c7003a 0x26ba014c0b3003a) (w 0x46451f418d9362 0xa400e8321053b 0x27cc1a940298166 0xb9653d87d8858f)))) (q (q (q (w 0xc741abcb0f0361 0x254c28e43598642 0x11c421183470b5e 0x42c56f43cd88da) (w 0x103650387a487db 0x5cc3d285791945 0x257c3ca44438336 0x39c31484428917)) (q (w 0x1e9404e85c710f2 0x10340598029003a 0x15ec014801d1926 0xc3c62040298052) (w 0x7600e8029013b 0x1ba2014c2991709 0xba441e40b387c6 0xd1c211871a881b))) (q (q (w 0x29cc42544438a16 0x16b2249c9791762 0x132e47585b312a6 0x1f821c4c0890711) (w 0x11b43ff44cd830e 0x137652184c689a7 0x10fc3578a431095 0x203c25e89ad05c6)) (q (w 0x13844bc83e907de 0x203c63888ea87d3 0x1ffc1f68471068e 0x1bd41f4847508fe) (w 0xfa600e87e10e8e 0x276a014c0290015 0x61c3ee43ed830e 0x13860c387e4887f))))) (q (q (q (q (w 0xfa61f4801d0999 0x8fc166806f1795 0x2ef40e4884b0482 0xfc404544f18426) (w 0x1864357862f18fe 0x22e00780f50c3e 0xfa640a83e91025 0xe24288c5790fe1)) (q (w 0xe263ff8811101e 0x16a429780c114a1 0x13042d985d30b56 0x1e94278881714d6) (w 0x1c7437f854d0712 0x26444bc869b0e52 0x204442b850b0e8e 0x11fc40782f30566))) (q (q (w 0x743f085750ffe 0x25844a0438987d2 0x1fc44c580e7079a 0x142c1e6c579101e) (w 0x241f485751022 0x203c3a3871d0dea 0xe261f481290712 0x29ac2e9852f0925)) (q (w 0x1a6c3a3884f0b66 0x15d4504449390ae 0x1ffc23f8493102e 0xa641f487a50052) (w 0x1f841c4800b101e 0xa61f4857b003a 0x9621c4cadb1281 0xb8c539425985ce)))) (q (q (q (w 0x31fc35687131096 0x15e449687f1086a 0x7fc285854f0aae 0x204437f84bf074a) (w 0x15d44c8897910be 0x1f3c4078493102e 0x1f843ff812908fe 0xa4249c3e9003a)) (q (w 0x1c7437a83cc8053 0x15d4408850b0e8e 0xf3640783e90f4a 0x4344da85791281) (w 0xfa21e6c3cd07d2 0xa41e6c3cd0af6 0x13c63ef87dc8053 0x154a067c0cf16fd))) (q (q (w 0x242404486b9071a 0x3ec07a808b0c32 0x142c4e7816d0986 0x203c40887910ffe) (w 0x264437f88790c52 0x22e4bc885f074a 0x3d64e985790711 0x1c4c17382e30116)) (q (w 0x4d402081450fc2 0xa41f4801d0016 0xa406783e90aea 0x4d407a87fe8117) (w 0x22c23f83e90052 0x32406884d2819f 0x11fc23a8029019e 0x13341e684930116)))))) (q (q (q (q (q (w 0x10a42124029803a 0x32601488148117 0x1fc2067c5fb1115 0x5fc3ba40d189d6) (w 0xf364998aba81eb 0x1d7c12881890c45 0x204c40887cf102e 0x1c218894e884b)) (q (w 0x43c068835d86ba 0x6242e2443191d2 0x20443d287cf0ebe 0x1f3c0c480ce8927) (w 0x68c24940cf849e 0x1f82261c8810336 0x124c40940cf819e 0xc8c20687e089a7))) (q (q (w 0x22a4282817309a6 0x134e3d288131102 0x130c28284d70849 0x10963d288131102) (w 0x13ae44088a90a01 0x1f8417485590d3d 0x149614c8a088a47 0x161c47a83230925)) (q (w 0x4344a188a917ee 0x204c44088e901a2 0xba40b9869e8927 0x25bc3bc88830aae) (w 0xa5c23684a1092e 0x161c3d282cb136a 0x4344a188a9101e 0x16e640a888101a2)))) (q (q (q (w 0x10b64a1842d127d 0x1f822dec2e90d3d 0x23a440984930b72 0x22a421683f91356) (w 0x344005810d1286 0x124e47484311102 0x174c1a384231349 0x1c6442789b31532)) (q (w 0x17ec39b873d107e 0xb2a2dcc5290a16 0x148a2e2c10d01a6 0x203c3d288f50986) (w 0x12843bc858702e6 0x10b41fc85050a02 0x205c44080d1021a 0x33a291c81311d2))) (q (q (w 0xfc13f8425123e 0xf5c3d282cb11ea 0x135c409880f0b0e 0x11cc27e84a10776) (w 0xfe440885230b8a 0x4340688881085a 0x434249885511d2 0xfe47484310016)) (q (w 0xfc40a849f145d 0x4344a1842d0686 0x220424980d10016 0x34201fc8e90862) (w 0xfe01f80cf8afe 0x2a621ebc5b90bd1 0x16cc1eb44258846 0x69418784d287af))))) (q (q (q (q (w 0x52c3bc8475102a 0x2fdc0cd888101a2 0x14140b9840d0fc2 0x125c24e87790296) (w 0x204c40784750942 0x23a406885870f4a 0x2592216c8151102 0x220418e811b0642)) (q (w 0x1adc60e87168237 0xfe408d87e10f42 0x14040b983db080e 0x203c2fd842d114a) (w 0x23a406885871026 0x28f208dc8151102 0x22a408d442d893a 0x220447480d1085a))) (q (q (w 0xc2c2b683be8237 0x22f45d94431809e 0xb340d988eb0de6 0x10c41ec834708ce) (w 0x5cc20687e10986 0xe442c385050f4a 0x125c4a687790296 0x22042fd84750942)) (q (w 0x344407803f11d2 0x205c40a88111026 0x1094235403f8236 0x1c6406883d30b66) (w 0x14041ed85990e16 0x156429488810bf6 0x203c40a88e9007e 0x2044409811b102e)))) (q (q (q (w 0x205c25f83d6807f 0x23a440a811b007e 0xfe4088813101e 0x220433b814b09d5) (w 0x111c4ac89aa8237 0x26a408d8a2f089e 0x344216803f093e 0x3442bf888111d2)) (q (w 0x46e0ff87ce807f 0xfa206c37b0835 0xd8a01fc0d10af2 0x160c01f441b86ee) (w 0x6843f0403f81a2 0xfe01f87ba884b 0x1e92218c57901a1 0x1cbc54484738b0e))) (q (q (w 0x15642d980d10556 0x203c28588130a52 0x2204218858317f2 0x124e408881501a2) (w 0x213c28c8a451575 0x1c2c387883f0e32 0x203c294850b0b32 0x101440985830ab2)) (q (w 0x17ec408849307b6 0x16cc01f80d11102 0x124e40b80cf102a 0xb7c16d84250ef1) (w 0x1782212c03f1102 0x220424f80d106b6 0x1a34378435b91d2 0x142c223846b068e)))))))))) (q (q (w 0x15641ad880f0bc2 0xf6c40b85fb1022 0x23a424f814b1026 0x24d406780d11102) (w 0x2204249849f1356 0x11ca067c0d111d2 0x1ca441f8519037a 0x15e440989250a52)) (q (w 0x10942c1880f0a16 0x344280850508ea 0x20544088881007e 0xfe47488811356) (w 0xf4c2b7844708d5 0x10141fc814b129a 0x33c06888e9007e 0xfe068857f1102))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(14,1116998822741934174),(17,12282093703),(20,614087779472288341232139903070),(23,673463562581079987266189926414),(25,139104932995265),(31,1802335),(33,7121267441558950232111),(53,544755278406032920444406988938),(58,100949106390483070995275783),(69,3210107309380807507974),(72,788223404620783751),(75,113261375783055),(76,13577312604388663763017),(78,139103724642487),(89,100949475365906288218857486),(90,279803768429039432424491483185),(97,127242468005662085500534803),(98,65289816489413132611166344),(99,1135044008248565937),(100,74961887142613322904117342),(104,1687647),(106,3984978645767281827866),(112,7969808679346547925142),(113,76171514195260712253055156),(114,1013428677844148381),(122,927825091357057057),(128,118477903405421912725274630),(140,102266863739049),(141,102261762416683),(142,172627285393437),(147,15435915363),(148,1974318),(160,2139948428184489377798),(163,10470252679),(164,12483526811),(165,123709286916303),(171,9187564022332707479729),(196,10469466139),(197,4868288383326301830103629191413848),(198,1035928531555983534),(199,436900845263912989),(212,222104838832168),(219,31131758528153741401669642),(220,13208413748962376736809),(225,14462490573459618586630),(229,123709286916241),(232,10552240223384739512334),(244,28411527860067136100843534),(272,8633918497494601515146),(276,138554573168781),(290,594281947880267333963476230187),(291,14905478146905801613352),(299,123155772473377),(300,96718788480624495413166097),(302,132504104468526),(304,33851841631294956146851856),(311,1824019977129828369),(318,8855450581309045489808),(325,11437247068317056942099),(334,9334921798291979362476),(339,15532680958410100195348),(341,13872496542763753201752),(343,837770148085899436),(347,1378133375638200343),(355,25994783138088232987738118),(370,9150593984536695742522),(373,8302003221998886633617),(374,9298167937122211668057),(376,36269877760486248263516184),(383,8855473062466562695215),(414,36271058496239748084465688),(427,869293695874465952),(428,139101174358176),(430,118211392749703),(431,1040450275608019079),(439,1013430876934668495),(442,1013428677843878045),(445,16711819465),(446,9187491977930661314694),(450,1049431081818857606),(452,8486470661086043586694),(462,916151800548483178192161341490),(467,9335174030111306162393),(473,14832836817),(478,1080969473349263407),(484,846851936088311591789258203212),(486,916151798998420677817390448690),(491,532352000289197506794722418780),(500,74962256289190917616443486),(502,105563586043937),(505,118761684787223),(509,117659959230487),(512,1117015867454570701),(513,116562259992721),(516,67707557569739948162424879),(517,132506252378321),(518,9187559527530716823696),(520,1139543211977154769),(524,8633913996085943459883),(525,1049465170840576134),(526,1080987069898670224),(527,12987016787981905813536),(528,1080987070167130256),(534,123709488226505),(536,1974367),(543,927847082864787489),(544,112443752373287389384572978),(545,7785422279210133422183),(561,188022327394323),(569,1695790),(576,83569393999959),(581,708171221461708928260222746646),(584,940872213068905544127873450024),(586,1414189110826254383),(588,136903762043084),(598,136903761952921),(602,136905372786904),(603,13355924648406880313355),(605,10551960980964375732246),(606,38690090848697360352739384),(611,1837521980522823709),(613,61484056360821860128728594972676866118),(614,12885696545),(621,138553499295900),(622,279803768761040289505453940765),(624,1035933474257379361),(625,12987052816778052313120),(626,203426094538802),(627,38689574294818503111663663),(628,15090724729618744590346),(632,8486466157489234174016),(636,8855401009271242760281),(648,1974350),(658,626468388938756412872705859722),(666,37783396483989687744757812),(668,297139463225581012236298698758),(671,136905372664009),(678,1630361895557636173),(689,33853944816841031007174696),(695,9335151511563212128460),(696,1135037413930541228),(697,1819518574713471015),(715,2596448044912654372142095438118944),(718,4722911475605470642232),(720,391845605993062425),(734,299615645646426766219938103321),(736,1121528813467697312),(741,1135044008248565920),(743,316950433453469274220672852000),(744,8356652372349728772538716756770848),(747,113643749955257344492838937),(766,28455207006),(777,213856219643910),(779,216055242899462),(781,213308745809960),(782,222652312666118),(783,224851335921670),(784,224853617901608),(786,3449143),(787,113643749973274491781316633),(788,3514655),(789,3547451),(790,1053968769527603264),(792,1008892084880678937),(793,3481873),(794,106114483224721),(795,9298275989428407902297),(796,216057524879400),(797,4722789847075960176654),(798,3449113),(799,28411490944058791521599502),(800,3416349),(801,123709823328401),(802,3383583),(806,1711499808185606236),(807,5755960663430689718286),(808,218256548134952),(809,220455571390504),(810,28992077918),(811,7504798598752546588746912274677800),(812,3187015),(813,229255959691314),(814,3186983),(816,162179173138438),(817,3186987),(818,32038452888361113923944458),(820,164382626119752),(824,1364642366287429646),(826,316946806048744545341571121166),(827,139104932790485),(829,3186995),(832,3350835),(833,3219787),(834,2176963526167573512214),(835,16624574905800796888285198),(836,3547447),(839,14832787602),(843,13208332681418425950255),(844,1441220604597829680),(846,3088705),(848,29319919527920163474505760),(849,3547457),(850,218258695880776),(851,3099395317538511470598),(852,3285329),(853,3318099),(854,222656742391880),(855,224306009833544),(856,1288077325875019802),(862,1892398),(864,3481935),(865,3514703),(867,576509136654090295),(868,3187027),(870,1824024375511933004),(872,3449175),(873,3514711),(874,1544761063621574670),(875,9298280541413661106343),(876,4575211411229903487004),(878,1013428677374484683),(880,1925166),(881,299616552193190518950048956448),(882,869296994946195616),(883,157783878418458),(884,12322888959833724805134),(885,563016481660305502),(890,3449191),(891,3481959),(895,3416427),(896,136903694622889),(899,492749472607348385689250130003689879191592),(902,1666400589724663858),(904,136355885293748),(906,12322934001327489499150),(910,3449203),(913,132504104468637),(914,1000367381845491118793814278184),(915,4612194984015461744688),(917,12987084341976047943712),(918,4169319985712596197393),(921,9187451394953929654320),(922,4464535439940503601184),(925,1085491220019650705),(928,508960090381549647),(931,28186771550),(932,123708816728209),(933,6490886100053677720783442755985440),(934,15385638485552437542959),(975,819750799357165583),(977,1504246261309030414),(988,123154966257689),(1015,132504104444057),(1051,8264925050529462878257),(1052,100949475365906288218857546),(1053,623997044287575755326783643816),(1056,38689094508314357192114190),(1057,136904298733721),(1058,2941231),(1059,9150621011627119288416),(1060,12322888959833657655343),(1061,576512433712398368),(1062,8486340044054479618216),(1064,119311441690777),(1065,2914801762269296590870),(1067,27717009502),(1068,576512433309761562),(1069,1013424279059169433),(1070,11806425149669892284448),(1071,4722803383716452892704),(1072,576512433309802522),(1073,14020088509751603503133),(1074,4722848424660931493926),(1079,9150548933144977547322),(1080,3547423),(1081,11142297321521979711530),(1082,100617059221639),(1083,13577348635934797389872),(1084,28723642462),(1085,19646963250823611354791942),(1086,12282380311),(1087,8855198355534348337206),(1088,1835103),(1090,123158188392481),(1091,11437526296992653131814),(1092,136905372475561),(1094,136904768675993),(1095,136904768757913),(1096,62478746394127924395127306217507848288),(1097,3514721),(1098,132504104542368),(1099,1085491219751575712),(1100,2089320948200596116642836349575182),(1101,3416379),(1102,2580767),(1103,15033958529),(1104,9298028310144358809756),(1105,3099395317540793450536),(1106,1139534415280070816),(1107,1139534414675706009),(1108,139103322218696),(1109,963872585039691799),(1110,3481903),(1111,3247018808625516978190),(1112,2547999),(1113,100949475365900790123339790),(1114,12953321521),(1115,508958439301832736),(1116,38689426680315922522431502),(1117,3547439),(1118,3416445),(1119,136905573982361),(1120,9150593972441799458873),(1121,1053965465020031072),(1122,869293696008708268),(1123,106114953126063),(1124,213310893555784),(1125,172627285434394),(1126,2892111),(1127,1139543211977187537),(1128,1139547611097473240),(1129,9298280537558256320614),(1130,2744607),(1131,2951834874649145196561),(1132,138555109933185),(1133,136355549806721),(1134,1117015865105063990),(1135,139101174399144),(1136,995414275643351176),(1137,12282405030),(1140,1753183),(1141,13208413754460270542886),(1142,28411527860064937077555214),(1143,1035913683047768091),(1144,1035930179346415643),(1145,576512431497592846),(1148,3481969),(1150,173180866805810),(1151,126456051392551),(1152,1035937327380496551),(1153,213858971246598),(1154,17833685210871661313736710),(1155,1918659564040838266886),(1156,32340684347767820887670790),(1157,3416435),(1158,11142315338119445266446),(1159,13872496542763753201720),(1160,9150639008432972570679),(1161,172627285434410),(1162,139101174235281),(1163,1396148323836420118),(1164,1116998270905163831),(1165,138550948733084),(1166,9150639005139001606187),(1167,85772108693537),(1168,1013423726149181585),(1169,10552240223384739512342),(1171,3481963),(1172,38219077783379907297194162266996858912),(1173,139104060407989),(1175,4722848419710780194863),(1176,13208990271837423026246),(1177,1135020363916157006),(1178,1085491220020134095),(1179,123705595469969),(1180,1711436585461702748),(1181,10551929466763308433433),(1182,10551960991960700026902),(1184,8486470663288824971398),(1186,13577366650333239574576),(1187,118211594215559),(1188,8302012228651271651488),(1189,134704738697353),(1190,123709622509772),(1192,136904298930380),(1194,129758144315562),(1195,1914056233065988110),(1196,972895731106586831),(1197,8855306449626147848336),(1199,10551960980964577091606),(1200,14564352146),(1201,123709555318944),(1203,128646820257835),(1204,1013430876666159264),(1205,12953428128),(1206,123709823721632),(1207,1139547061006074073),(1208,10551929455767185498137),(1209,968374535333232778),(1210,1013430876196315281),(1211,563016480183746616),(1212,4722803383716721393696),(1213,157783878352922),(1214,118209782145162),(1215,28411823044005510519136270),(1216,1441220604597829664),(1217,8855450584058294812829),(1218,13356005721448725102666),(1219,123709622419609),(1220,106114751733806),(1221,576504186167099414),(1222,106114214789265),(1223,1035925232752582790),(1224,27918336094),(1225,38690238350587407785787421),(1226,563001634830286880),(1227,4722929496601989464156),(1228,1855553423610380396),(1229,1139534414675976345),(1230,4722789853673566847002),(1231,4722789852024635015190),(1232,8486475169637500305608),(1233,1950088878576943126),(1235,111225344855148633803726895),(1236,136905574064343),(1237,1121520017039089872),(1238,4464634545523806421080),(1239,1035928531555958952),(1241,13208413754460270772294),(1242,14161469587),(1243,136904701575337),(1244,1121530463808970968),(1245,972895731106103367),(1246,1080992019110232231),(1247,891425031574052344718489616454),(1248,75264118786712700272099528),(1249,1396163716999209010),(1250,1040450275608510671),(1252,576504185160417297),(1253,69521167655636662754902166),(1255,576512431497625622),(1259,8634085101539662078048),(1260,203426093613138),(1262,229255959822418),(1263,1288077323928805393),(1265,8855306445777454497936),(1266,203421664575586),(1267,4612194984016132948048),(1268,1085491220019675289),(1269,16711876725),(1270,14020647011082321240156),(1272,7627077366491404415415201427030088),(1274,37480832969660159670714408),(1275,118761685942470),(1276,972895730301067417),(1277,12322848430735546228806),(1278,1012735900909727103666564030482),(1279,13652112894997371207764),(1280,106114416181405),(1281,132504104468625),(1284,76473192009122789901680778),(1285,842273197286178962),(1286,15200693613226860347424),(1287,842273747645841542),(1288,1085491220020125856),(1289,14430118089),(1290,127008090284233),(1293,4722803383716721328160),(1294,1139544862318362829),(1295,1121523315238314134),(1296,10201727009),(1298,9335174029561080225960),(1299,576524530555273298),(1300,968382781602865235),(1301,2007261),(1302,136905372663977),(1303,76171514195260714266558664),(1304,1062978719843696715),(1305,10551960978765352484889),(1306,9187564044322335940742),(1307,112443752373287389384835154),(1308,136904768684149),(1309,9335169523212338495688),(1311,139101174333608),(1312,16980123816),(1313,1842034374364004401),(1315,1288077325875019790),(1316,1139547061341618381),(1317,130306356682952),(1318,111225898316026437949849648),(1321,139104932790453),(1322,1139547610023592096),(1323,576512433309696026),(1324,1121520016837714127),(1325,138554908549300),(1326,138555177107636),(1328,972895730904776839),(1330,1116992773347090489),(1331,1116992771535577142),(1332,224854087524358),(1333,11806479223652350337056),(1334,1747432393037717551),(1335,123709890822301),(1336,11806492703664101392409),(1337,1819489987075645487),(1338,102816485294234),(1339,1013430876330262673),(1340,819740897712545817),(1342,12953387165),(1343,932325396946477190),(1344,106115422847144),(1345,12953542824),(1346,7933036814230610911367),(1347,15975704552955713871886),(1349,8633724777281158995983),(1350,98416425255046),(1351,14020102025498824892461),(1352,127005875363990),(1353,1396148323836420134),(1354,8634085135073625366571),(1358,8855274904080005603375),(1359,1135030261869674529),(1360,4722789847626051567654),(1361,128107534688406),(1362,94912114086817258168262703),(1363,8486511180284925698087),(1364,8302030247448095752349),(1365,1013428677642936480),(1366,9335174021313870815392),(1367,15704318051),(1369,12483748006),(1370,136904030486741),(1371,1035947225669755014),(1372,15717511525130361974661126),(1373,1666395640982986802),(1374,113259361722383),(1376,111225898279992691517685777),(1378,1540279456911474743),(1379,1612347497450889254),(1380,10201341985),(1381,927843788289327131),(1382,1080966175620202523),(1383,871548477895258300936769241117),(1384,7600923311624432263215),(1385,927847080649941007),(1386,164378196393990),(1387,17531121683048928624328710),(1388,127558852591782),(1390,1080977169931051089),(1391,136349643186265),(1393,968374537145409671),(1394,138553498763357),(1396,9298172441827256565916),(1397,1035927977034801206),(1398,106115422888111),(1400,138553297805468),(1403,1121530463741853863),(1404,9298280541413661114535),(1407,11806492730053185888288),(1408,1085491220020134100),(1409,69521204589671502350762184),(1410,13355929156955920621615),(1411,128106997809320),(1414,134702456807590),(1415,106114617516192),(1416,134704335896755),(1417,1080981022584717456),(1418,9187451444436852465814),(1419,8597218685024632193230),(1420,16443400338),(1421,102266863780006),(1422,1085491218744606873),(1423,1085491219280551951),(1424,103371643502711450154688534),(1425,1044958273214808153),(1426,1085473625149415592),(1427,132504104632497),(1429,106114952986769),(1430,8302025744398761451680),(1431,1013428127618662560),(1432,927841582420713487),(1433,14832787611),(1434,106114214731921),(1435,1441220604597764128),(1437,136905574064332),(1438,13208337187767973437478),(1440,9298194954321929101383),(1441,9187577558970112794791),(1442,102266863689894),(1443,9298276032309361516649),(1445,127006076756137),(1446,837770148085899433),(1448,16712007861),(1449,8265069165717538734161),(1450,1121523862846480534),(1451,9150639029324163661929),(1453,1612416766884765734),(1454,118209782366361),(1455,9150620988537844391975),(1457,842273747646120104),(1458,138554908500148),(1459,1135039055613829232),(1460,594279228904297684617370583184),(1461,13208413754460539248710),(1462,623997044472088255702203302088),(1463,113643749955257346237980728),(1464,224852074258438),(1465,15052944032347686764569),(1466,6899906535768945041562),(1467,7121285486199533084817),(1468,842273747176317063),(1469,157783878459418),(1470,9298262511619103187123),(1472,229255959822386),(1473,16322417233370934451429382),(1474,118209782366355),(1475,127005875388591),(1477,68727597678684),(1478,1135044011469734057),(1479,1013428676367556761),(1480,62476251402708055010567876863376916520),(1481,123708011577497),(1485,1396163716999208998),(1486,10551960980966120595481),(1487,15200693639615743385632),(1488,1008919572671488015),(1490,1008889885857685537),(1491,222654258888719),(1492,747786514375139103323181146126),(1493,1013431426757140633),(1494,1035911484024561697),(1496,1824026575072108616),(1499,1837537373954220104),(1500,1842038771873669164),(1501,824257699600760999),(1502,16980074664),(1503,1914089222441812010),(1505,309521583996843517607345029160),(1508,136905574064281),(1511,6510092344),(1512,1013428677307007121),(1515,106114953052317),(1516,106114617417881),(1517,792729753094307879),(1519,1013428677642551441),(1520,213858702778378),(1521,1013429227197423769),(1522,4612194976866689736736),(1523,891425031574052344718489354278),(1524,767614100285683728870908674075),(1526,2176950012070290743302),(1527,2176963526717933445159),(1528,9187491980133442781341),(1529,1121520016233332893),(1530,11142099159290017587238),(1531,1013430876330533009),(1533,1139534415280013472),(1535,8855491110951476633678),(1536,936862535235256395),(1538,1010267275345448851108805279782),(1539,7261399777570449922909246547361830),(1540,2398310943704054120463),(1541,102266863722662),(1542,1121520017038999712),(1543,12282282007),(1545,1139534415615631505),(1547,9150404801458388541468),(1548,8486371571451095793832),(1549,136345952133207),(1550,1950129011758071840),(1551,6899906535768945041547),(1553,10552186180188405760022),(1554,14362787863),(1555,108202661326189092844003375),(1556,14314966166514163875880),(1557,1139547609419579561),(1559,11142045110595588571147),(1560,4722789864667475001361),(1561,510089331044961625543394197526),(1563,16912490593),(1566,1121524415823511724),(1567,136343804387383),(1569,9298262516566905512115),(1570,16711917784),(1571,1080987064529297504),(1572,1135013221453078673),(1574,139100771745960),(1577,1288129554824822810),(1578,1080943082922696719),(1579,1085466478122467473),(1581,38689795628729638756933664),(1582,9150404794861318774800),(1583,100067572031634),(1585,200662080110598),(1587,510087516992149416944947429398),(1593,869297544702091432),(1594,1049440980041105577),(1596,1121528812796190873),(1597,16711876789),(1598,9150512902143969075257),(1600,837755299107913761),(1601,13208350699117684908079),(1603,16107184225),(1604,106115422912680),(1605,16913268865),(1606,106113610784913),(1607,8633945489401927565418),(1608,7626800101776549144912080545464376),(1611,837748702038147105),(1612,138554572284001),(1613,8855491099955487432747),(1614,132504104411281),(1616,927843781712404495),(1620,8855364976073895190575),(1624,12081045672),(1626,72542412068313880431288347),(1631,138555176657065),(1632,105563317608481),(1634,13824811023),(1635,85772108308513),(1637,131947905556559),(1641,9298086840441269624910),(1644,708147646965437005387540938767),(1646,106114214764689),(1647,76171514195260712051695766),(1648,5111783786802234149630074586194070),(1649,58491062446391488167112047417361137696),(1650,83572548182049),(1651,11142914397690499817510),(1652,9298240005716868702286),(1655,31133086873890274567987214),(1658,16913473768),(1659,76171181775491893016797263),(1660,1135044011470151860),(1661,1135044010865778838),(1662,9298212957725321977899),(1663,15053052124237174284313),(1665,69521020050158875686846614),(1666,10552465403365302730774),(1667,8265010642565104599184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500257,get4 s2500257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204c2c183d7101d 0x205425f88110862 0x34421688a9102e 0x15fc440803f11d2) (w 0x127c62240cf81a2 0x220401f88e9019e 0x33e5b685e0807f 0x11aa068c1b90351)) (q (w 0xfc42b435b86e6 0xf4e48c87b486e7 0xf5e30385ff1065 0x20c2212c64d1021) (w 0x1d42216c5ff0c02 0x1d7a218c18302f2 0xfc479849380f2 0x1e43b544978fe2))) (q (q (w 0x33943dc877a8987 0x10fe21f87f289a7 0x13ae40d81870fcd 0x1e42291cba50fc5) (w 0x5d43b945b982f2 0x5fc3b645c58f16 0x172601f85ce8b8f 0x173e01f81bd0c75)) (q (w 0x2fca266c4cd1019 0x1c0419c45e98336 0xf5e1eb88348bdf 0x20722e3c1790b8d) (w 0x332c3f845fb93ae 0xc6c18f83568c2b 0x1866209850686af 0x104c311c19f0a0d)))) (q (q (q (w 0x205430587e08c5f 0x1f8c0bc87928c77 0x93c19743ed87da 0x19ae046800a8c9b) (w 0x1a363fd86070ff1 0x1a7e41686071055 0x1ace40a86071025 0x7fc48e86091035)) (q (w 0x203235bc2f30f4a 0x1bc640a86b98c12 0x22a230cc1a30c31 0x171c2e2449d893a) (w 0x1e740bc87ec8b8b 0xf5e21683d68b8f 0x10b640b86050fc1 0x18163b181bd0ea9))) (q (q (w 0x26ea1afc10906bd 0x180c3fe46f38846 0x2ffc2a747018fe6 0x2082384c7fd0fee) (w 0x112c4d045fb8bf6 0x2af411b470f888a 0x20940de87c28e27 0x326462388208e33)) (q (w 0x1cbe0c387bc8e37 0x1c3e4d0870f1605 0x5aa39cc9330ff5 0xfc0b7416b807e) (w 0x117601f845c82df 0x5b227ac03f09e9 0xfc0b8416d807e 0x13de01f84f682e3))))) (q (q (q (q (w 0x1182279c03f09e5 0xfc22f4461807e 0x174601f85d088bf 0xf3a1e5c03f0795) (w 0xfc42043cf807e 0x19c601f86708e7b 0x23b23a1c03f11e5 0xfc4ca4745807e)) (q (w 0x1e8601f89788eef 0x25da350c03f0d41 0xfc4af47a9807e 0x1eb601f899e8f57) (w 0x1952375c03f0dd5 0xfc3a34655807e 0x1ebe01f89908e8f 0x17f23d8c03f10f1))) (q (q (w 0xfc4fe45fd807e 0x1f7e01f899c8f73 0x1d2401c03f139d 0xfc4fd4075807e) (w 0x20f601f885e9013 0x219241fc03f13cd 0xfc5134841807e 0x1b8e01f86e2909f)) (q (w 0x26b242ac03f1435 0xfc5194857807e 0x219601f899690bf 0x24a20e8c03f03a1) (w 0xfc5c54867807e 0x216601f885890d3 0x1cd2435c03f1739 0xfc4974735807e)))) (q (q (q (w 0x1c9e01f872690db 0x212a43cc03f17c9 0xfc550484b807e 0x220e01f88b89103) (w 0x30ca445c03f1131 0xfc52b4899807e 0x239601f8c309173 0x63a473c03f19c5)) (q (w 0xfc4bf418f807e 0x22de01f88b691d3 0x7a2430c03f10c1 0xfc02141e9807e) (w 0x12f601f84bc8087 0x193a31fc03f0c7d 0xfc590464f807e 0x23ce01f892291db))) (q (q (w 0x12ea47ac03f1845 0xfc56744bb807e 0x167601f859c91ef 0x341247dc03f18cd) (w 0xfc4c94919807e 0x62e01f818a9247 0xa200ec03f0039 0xfc1f44029807e)) (q (w 0x249601f8c5a87d3 0x24f22cbc03f0b2d 0xfc2454929807e 0xfe01f80c88917) (w 0x1692064c1bd0e89 0xe9e2058b01074e 0x1eca496c6d308c1 0x6f4343486790ce)))))) (q (q (q (q (q (w 0x6f436a84608d0f 0x5f43ac46d581e2 0x24ce0ff85a0925f 0x17844d782ad1099) (w 0x16843ca493d896a 0x25442f2493f8fa6 0x24fe49f877c9287 0x14024a7c3cb0fe1)) (q (w 0x15ec49e4953988a 0x24f60cd80331236 0x11d42bb88ed0a21 0x1b4446587bb127a) (w 0x3bc32386491136 0x6243c8877912e2 0x1f3c0b9819b0342 0x2c042bc870e9197))) (q (q (w 0x24d457884b5156a 0x2d944e049358066 0x12d42f082b1126a 0x24d624f80330a7e) (w 0x1ffa49ecb7b10d5 0x232e0cd88cb126a 0x2a0a25ac49f0969 0x232e46589359112)) (q (w 0x204a338c671046d 0x257e40b895d8c02 0x22ca4b2c1b317cd 0x25de3af897180f2) (w 0x191a4bcc07902dd 0x1dc0b7497f93ba 0xfce1f987a29323 0x1aba4c9c06302c1)))) (q (q (q (w 0x1af2244c489091e 0x2bfc35e448f84a2 0x265e0738978932b 0x31a4cecb0d0bc1) (w 0x265c16640c7861e 0x19d438b81b310e2 0x298233ac0891582 0x2243d14717821e)) (q (w 0x267e46a87a2932f 0x5b24d2caa30a8d 0x1dc33849ad8276 0x1400481129363) (w 0x191436f872a9377 0x1a9a4e3c92907c6 0x8d24e6c439017e 0x26d44a049cf83ba))) (q (q (w 0xb4419749d1800e 0x7dc0fe861d0352 0x8e411b81b50376 0x4ca4e9c6a31176) (w 0x19524eac1610766 0x276e0b889d790e2 0x255230cc4b10c31 0x1a8c32a43b5876a)) (q (w 0x27860ff87de93bb 0xf8c39588cd0f45 0x279e4c38508919b 0x1dca4f7c8d51165) (w 0xac457c49f382fa 0x204a4fecaf713f7 0x20b2502c7e10c1e 0x318c2b24a078a16))))) (q (q (q (q (w 0xe661d68398942f 0x25e250cc2390f49 0x28124cfc079133e 0xa343eb4a1b8af2) (w 0x289e254863a9447 0x18ea519c1890f9d 0x289c44f4a3d92a2 0x1dcc07887b4944f)) (q (w 0xf4e53283d2948b 0x227a524c4d51491 0x2e043674a3d947a 0x1ffc40888ed0a16) (w 0x79c16680e70fe2 0x88c0c6827f0362 0x2af436a87ba8d9f 0x1b3c12087a50ef2))) (q (q (w 0x16c42ed83a70966 0x1354495857b143a 0x28f421685770ad2 0x289c44f863b093e) (w 0xd2c62b8a1b08ea 0x176c1d382231256 0x1354513863b143a 0x10b451e8569113e)) (q (w 0xe9c50d87f0874f 0x227c31d849f0ffe 0xe9e2ba8577101e 0x2812367c17f1275) (w 0x66428143a7874e 0x3bc4cf46d589b2 0x26e458b85dc9257 0x225e44b8bfa8bbb)))) (q (q (q (w 0x1e92217cb03085d 0xd2c49549b98112 0x227c468863a9437 0xe9e21683a7140a) (w 0x5b2216c3731419 0x220c3d9463b80ee 0x1d0a44fcba90fa6 0xe9c3a14a0580de)) (q (w 0x289e4eb88f4941b 0xcc251ec3730dbd 0x23cc3e749dd93ba 0x16ac38e874691e7) (w 0x29461b9870a949f 0x68c19c4a578b3e 0x298663e87dc94bf 0x1ec2531c6010ff9))) (q (q (w 0x5e43c64a65874e 0x196e32d87ae94f7 0x2722544c08902e1 0xe9c42549c982ee) (w 0x2a6636085fc952f 0x27a254dc24d1095 0x4aa4f4cb1d14de 0x17f2550c035020e)) (q (w 0xdcc4cc4aa3924e 0xa6a4ccc5590c02 0x12c431740d381a6 0x190c317c8a90537) (w 0x2ad62d88aba9563 0x2f9a4f4c19513d1 0x3e45b84abf856a 0x2a72561c16d02de))))))) (q (q (q (q (q (q (w 0x2b3e11c823b048a 0x11c00781fb120d 0x18a4401816d05fa 0x2b6e3d7889b0f62) (w 0x2b8623b847d0d5d 0x5b2573c0330f8d 0x132442a4aef93ae 0x97c42544c98c06)) (q (w 0x24b649687b095e3 0x16cc4324af38696 0x2bd62f781b090cb 0x25ac1d34afb8562) (w 0x26ac24f870e95fb 0x2c0e0bc87989603 0x2bcc37a84751261 0x24c61a5850b0e8e))) (q (q (w 0x1f82584c3a70f5d 0x2a8c2a94b0b8b72 0x1e5c0bc87e68aa7 0x1f6416d87c89547) (w 0x101c2588948961b 0x22ec32a494997a2 0x2c860d98b1d8472 0x212c3f688690fd5)) (q (w 0x229c25f8b0b074e 0x2f4425989210482 0xc455b49218c86 0x2a605483d90b06) (w 0x195445d8a81113d 0xf5c00e87a50afe 0x2a403785830966 0x2f4425089870776)))) (q (q (q (w 0x2fdc13a827104f6 0x9042c389491242 0x158a054c8a7080e 0x17dc2b842718752) (w 0x268c32a43bb844e 0x17de07e82c28ae3 0x8d23efc28d0fbd 0xb7c3b4489f849e)) (q (w 0x227408e49218e9e 0x4ec44e81709293 0xe042a3489d823a 0x38c2ef81ad0a8f) (w 0x2a060b482fa9347 0x200c3d689031851 0x195431589051502 0x9c2482c32b074e))) (q (q (w 0x2144824271843e 0xcac54b4a8180fe 0x2ade4c18416952f 0x7a24b6c19512d9) (w 0x6542824b2980ee 0x12c451d4b3989b2 0x136440644b18956 0x2cfe04483ce9477)) (q (w 0x2c25a4c0770e89 0x2f240894b4f833a 0x22143a14b59893e 0x39c5ac866b0c02) (w 0x69a5b0c02100de 0xc340918b590cd6 0x204c52d8b61161e 0x7ac16680210a82))))) (q (q (q (q (w 0x2b7427b466b94ba 0x17b439f8893101a 0x1804589850115ca 0xc34409808d0b0e) (w 0x25c1ea89aa8e7f 0x840d081a30226 0x2d8638d874287ab 0x5cc03780e707aa)) (q (w 0xf5439f881687ab 0xc3c0678a2f151a 0x26dc2f7854502e6 0x179401082991112) (w 0x20321eac5e10b62 0x2a363d2873f8086 0xf546444b6d8e36 0x2d645b043d5852a))) (q (q (w 0xc3c2e58a5b02e6 0x222403780e7052a 0xa6401083d518e6 0xa64335881687ab) (w 0x2c4c4a9466b852a 0x29742a2866b145e 0x15ec2c3808d052a 0x28be07387428cd7)) (q (w 0x23444283a700de 0x161441d4b6187aa 0x16143354b7f8af6 0x293a335cb6116fe) (w 0xf8c3934a4f8a16 0x22264448c1896c3 0x20644008cef0ef5 0x2e06643880c96ff)))) (q (q (q (w 0x5cc4c54b898066 0x2e5618c85c49717 0x262a389c3bd0e25 0x2e663f88b97874e) (w 0x148a5bbcb770671 0x134c5bb85239982 0x230c40c4b7782e6 0x2e76187871a9187)) (q (w 0x25125d1c98b0fe5 0x93c3f04945849e 0x2c8c27c85270b3e 0x1f8227cc3a70e56) (w 0x7bc05583bd0666 0xec425c85e5160e 0xf641cd833f0686 0x1fc42bc84f907b6))) (q (q (w 0x23e432a86a3172e 0xe9c3d888930bfa 0x15fc4c587f08973 0x2ddc00d83a70972) (w 0x8c0878027020e 0x12e640680e7141e 0x13e640089311035 0x9045d2c301047d)) (q (w 0x249459185270b3e 0x23e43f884f907c6 0x1614409880f0bfa 0x1e942c0857b0b0e) (w 0x39c1d38b770972 0x43c0838023058a 0x231c5d244b9941e 0xc3c38d873e89f3)))))) (q (q (q (q (q (w 0x2e966438042918f 0x24d43d28ba9901a 0x283c01184b909f2 0x1e9225cc295058a) (w 0x68c0b9895f144e 0x24d4073830f0672 0x12e414a802309f2 0x31e06382c5141e)) (q (w 0x29bc3a481991819 0x29740f78cb0975f 0x5fc4254bb3852a 0xe9c2ac87e70efe) (w 0x29461d38a50976b 0x2ed61d38bb50b35 0x1fc41e185511021 0x2f062c3823f03ea))) (q (q (w 0x1f9c44c8c010aa1 0x2f043d2824f045e 0xe9c58486ff0e86 0x2fcc2e2455187b6) (w 0xf6c2a88bc182e6 0x20422a8c3a70b32 0x29445da85510ab2 0x294645b87a48aa3)) (q (w 0x16143fe89311051 0x20bc0bf8a510b0e 0x154440587850fda 0x8c16280e71026) (w 0x31c1d38027020e 0x29742938a0f021e 0x15465d982950972 0x19da452caad1149)))) (q (q (q (w 0xe6a498c14b14b2 0x212c3f04a5189aa 0x7cc5d9c241155b 0x17e418b85db0362) (w 0x29442808951075e 0x22940b9893107b2 0x31321d7c3a70b12 0x2eca498cad90a7a)) (q (w 0xc0418c823f0b8a 0x154449883af074e 0x41c01182c5052a 0x31c25c80270036) (w 0x8444aa4027941e 0x14040d885f10732 0x19dc1a2837b0a8a 0xe664a885e10bca))) (q (q (w 0xec444c874b0349 0x25542e283ab12d2 0x195418083190d46 0xe641a184d50ace) (w 0x2af40b74399874e 0x8a41d88954875f 0x2ac0b983ae8453 0xeac1da43b18a0a)) (q (w 0xebc53785c48757 0x8a41d580ab0762 0x8a612788128157 0x2ebc2e288991096) (w 0x21c405581f50e26 0x1e941d386551176 0x297441d854503de 0x16042be857f0732))))) (q (q (q (q (w 0x41c00d80c7004e 0x12e40738a0f0046 0x8a444c40ab852a 0x260c2e287a5074e) (w 0x1514055834512a2 0x15f41cc8a5d1076 0x39c011801b0b02 0x12e4013857f052a)) (q (w 0x8a65078107018e 0xf6c1148a571025 0x2ac4a880cf0a02 0x297441d85270a8a) (w 0x16042be857f0732 0x8c0738295004e 0xe9c25c801b020e 0x2e6200dca0f018e))) (q (q (w 0x15e42d187a51782 0x39c14a8a5d0af6 0x6c50780c7020e 0x9e40d240238972) (w 0x176c0d883190b4a 0x15a450e831714aa 0x12bc4a884111152 0x31c00d802311a2)) (q (w 0xa5450781070972 0x22142058a548037 0x1d8a011c03302e6 0x283403b8765149e) (w 0xcc1d382790046 0x15a420785a48047 0xe0c092894b0076 0x8c3d2402783e6)))) (q (q (q (w 0x11342d8802704d6 0x6c42a08a2d0bbe 0x39c14a827f062e 0x15dc00d8005058a) (w 0x12b408940238aea 0x2b943d040278932 0x39c18a83ed1746 0x33e444487a5074e)) (q (w 0x6c452d8b5908ea 0x142bd85790a82 0x8c52e82990036 0x168c284403b852a) (w 0x1442055c17307da 0x2ac3d280e7172e 0x17846218c1f1112 0x15040d8820f0076))) (q (q (w 0xa540118cf914ba 0x2042011c01b0af6 0x2ae407803b9576 0x16c4063cb091216) (w 0x1c6c02141a58bc2 0x23b43f8420f861e 0x249440642298da6 0x212c3ee426b874e)) (q (w 0x7bc2f2847504d6 0x8c40982230362 0x90414a84f9074e 0xb1400d8213047e) (w 0x1bc1ea8a0c84d7 0x9e65bb80e704d6 0x179458c8585162d 0x44c13c849f0bc2)))))))) (q (q (q (q (q (q (q (w 0x1e9414c801b000a 0xf5427c87a484f3 0x20ea1c1c2c5052a 0x19ac2c2823f03de) (w 0x8c162829514ba 0xefa1ccc01b0426 0x17cc1358055009e 0x177c20e80271456)) (q (w 0xa640f782690bca 0x6c5de8023000a 0x1e941cc831907da 0x281411f40558706) (w 0x39c18c83ed00aa 0x6c10983a7058a 0x1561c187a50732 0x9fc2c28581018d))) (q (q (w 0x2f242d883830f4a 0x31202ac27900aa 0x12cc2e185e503e2 0x31e0b985c51792) (w 0x1fa2134ca5b16b1 0x1a6c2cd826b8666 0x9e6325864511f2 0x24a43fc87330ff9)) (q (w 0x2bfc3ee427984f2 0x19a410443838ff2 0x167c2ac855f07c2 0x67c3b5421d843a) (w 0x26ac284821d0226 0x9ac560859f07b6 0x1a6c1c180890ce2 0x2464325864511f2)))) (q (q (q (w 0x1407382f304f2 0x39c5cb421d8082 0x9e656887f884d7 0x2974293821d04d6) (w 0x26aa10ec00504d2 0x136a135c113081a 0x162429e8bbd183e 0x2d641d683b912aa)) (q (w 0x28ac2f085df004e 0x2c642f04383800a 0x281402d439992c2 0x6c4185822507da) (w 0x39c1cb8589136e 0x8ac18183010e36 0xa5400d802300aa 0x8962f08b7d0686))) (q (q (w 0x20ec0d588c70651 0x8c02a82250afa 0xe4c4aa4225852a 0x26dc2a28589068a) (w 0x2ef42e185f30653 0x8ac011801b044a 0x17942f0830100aa 0x1cf43508ba0844b)) (q (w 0xfb440987e1049e 0x1c6c112847501ce 0xe4e011805515ca 0x83c2e58b8b0fe5) (w 0x154073871b0726 0x2e7c3f1420f8046 0xe9c49489c70c8a 0xc3c1f688130fe2))))) (q (q (q (q (w 0x39c1128475041e 0x105a107c02300aa 0x18c05885890756 0x7bc5cc8173110a) (w 0x29742a2853d03e2 0x83c186831916ea 0xc0418180e7052a 0x6c01180550456)) (q (w 0xe0c0b985028163 0x8c02a822b0602 0x6c00280b104d2 0x872107c299052a) (w 0x2df41078435074e 0xa5400282690bc2 0x8ac18083830162 0xa6400d802300aa))) (q (q (w 0x172c0d1826a841f 0x2df41a1820f1086 0x1414a82690bc2 0x15411583010706) (w 0x2c414c801b0046 0x8762548676841f 0x1792112cb590bc1 0x8942f9837d0652)) (q (w 0x2c41078bbd043a 0xa6402a822b0602 0x156011801b000a 0x2c649488d5167d) (w 0x18c0f881ef014d 0xfb4442814516ea 0x2d4c40e406382e6 0x310c281420f95ba)))) (q (q (q (w 0xfb2134c22506fa 0xa6413440c7818e 0x18a134c01b000a 0x29741348885011e) (w 0x5cc02a801b052a 0x31c5de40638602 0x18e14a80630632 0x18c063c30f0b95)) (q (w 0x2564089406382e6 0xdf4421895316ca 0x8c0028b6d044a 0x6c1ea84f900aa) (w 0xc3c14a8299058a 0x44e23383648047 0x44c02d83b707b1 0x14013833f0722))) (q (q (w 0x15fc2c181a5004f 0x8c13f83010606 0x281414c801b00aa 0x8c1d3806301ce) (w 0x3384011c2cd0037 0x6c14a81b1171a 0x18e2db890880ab 0x1e72089c3091775)) (q (w 0x5ba0d2c7db135a 0x134c5a4422581de 0x26b2134c761106e 0x2162135c0890c52) (w 0xc0e07382cb04fe 0xca64068c370085 0x1f421b2cabd0e89 0xe0e48e86b70c12)))))) (q (q (q (q (q (w 0x68c1c9c26d0671 0xc2c0e48b62875f 0x1fc21d8c2cd0596 0x4ec40143b58b0e) (w 0x33740d187d10f26 0x23d21dbc33902e6 0xedc51343b98c52 0x263c4d7833902e6)) (q (w 0x39c3d280430b06 0x1eaa162c2c5004a 0x2b9449c43b79292 0xb161628ab287ab) (w 0x8d611a8a8b159d 0xf8611a874d0cd9 0x103600e849f1629 0x103e3ab88ab1691))) (q (q (w 0x1db43c780770449 0x160c36b42258ea2 0xb1400e82cb059a 0x1d7412883e0882f) (w 0x336411d4435900e 0x1a4c34a88ad0c52 0xf841228cb505ee 0x1e94122c91f086a)) (q (w 0x210c165827f0366 0xc8c16282cd081a 0x245217bc01d082e 0x79c4f143e18346) (w 0x2a7420744358672 0x10d40b982f7081f 0x6cc3d2841707c2 0x103400e8843059a)))) (q (q (q (w 0x32c2162c57f058a 0xbde19c898d0552 0xb163d282c50e7d 0x2b2c55e86e71359) (w 0xce40b9819b0f1a 0xb143f844178f96 0xf843fe42c5876a 0x1fe430686010fe6)) (q (w 0xce42c1818c876b 0x9a0c6c3af0346 0x9e0a4800b011e 0x1e4c3bd89331001) (w 0x4345d287d11036 0x1e9410a85e5004e 0x6c40e481cf03d6 0x24540ce831d0642))) (q (q (w 0x63438d857f0646 0xb241658025076a 0xf841eb4027858a 0xaa4013418d91b6) (w 0xc840d882c5031a 0x9c17b81a30e36 0x2bda1dac2c5031a 0xb342c1887f156a)) (q (w 0x18a438e84bb01ce 0xbec41586950d22 0x1e043cc8acd0afe 0x9fc15987f90fae) (w 0x9c17b8197033a 0xed6162818d076a 0x2bdc2d888c30b55 0x12ec07382cd0b06))))) (q (q (q (q (w 0x1a5434886290e3a 0x1dec2bf813b05f6 0x18343f987d10f26 0x6740d18197076a) (w 0x634013827f05ee 0x9142074027858a 0x6360b981a7093e 0x1e940c681a11019)) (q (w 0x10d4165827f0366 0x105c3f9418d859a 0x1794191818d0afe 0x79c0f5827f0f4a) (w 0x9c16682cb0392 0xd920c6c2c50c1a 0x19ca122c1731952 0x3543b242f78772))) (q (q (w 0x8d465a82510b22 0x25441df838705ee 0x13fc4dd840f00d2 0x5cc07381ab093e) (w 0x9142bf81a70246 0xc8c2fa85f30246 0x1e9421a8af70bca 0x6cc0e481cf03d6)) (q (w 0x63407382c5004e 0x69a034c1ad1636 0x201a06ac12306fa 0x1e0406a810d0b42) (w 0x3563cc87d70246 0xb2c13f88fd0929 0xc8c2d8850b01aa 0x10d457b85e51936)))) (q (q (q (w 0x73c0f5887f0f4a 0x20ac5a281c9039a 0x1a43fc87d70afe 0xc9a034c0270566) (w 0x6b40e484350336 0xb1438d8b450356 0x1fe2034c02700d2 0x94459440d594c6)) (q (w 0x15fc08c87a5123a 0x5cc0cd879b0276 0x181c3ec87690dca 0x2b340f4412391b6) (w 0x63619c82410646 0x1e64566897b1359 0x5f403b818d0336 0x46434f87a503fe))) (q (q (w 0x1d9c4cd87810afe 0x236c1eb81230fae 0x9c16280690d1a 0x48e35982c480d3) (w 0x2c6a0c6c0691481 0x28940d841ab863a 0x7a61588af6839b 0xb244ce82ad1345)) (q (w 0x7a62c280e303d2 0x22b411c81b31565 0x66c03b81a50c96 0x1e944f1825102e6) (w 0x63438d876b03d2 0x1a409188130c02 0x2052013c2c5004e 0x48e40b80698bfe))))))) (q (q (q (q (q (q (w 0x5bc45589ad0449 0x69646c801c831b 0x9a0f4c13b1651 0x2c92013c7f10af2) (w 0x55e44a833902ae 0x9a112c3031005 0x2be41644235861e 0x160c184830b00aa)) (q (w 0x1e9402187f3034a 0xb1601382350e36 0x154089c1130591 0x8d40d282c50616) (w 0x6c08941a5804e 0xf5a089c30b0762 0x9c089801d061e 0xb16359801c846b))) (q (q (w 0xb2217bc5211379 0x147c67d40238046 0x8c00d830f0dae 0x2be200dc027058a) (w 0x9142c18309061e 0x1e9400d82cb01ce 0x69406381a3046a 0x9c16280230366)) (q (w 0x6c49a80268037 0x6c034801c8037 0x6e013830f102e 0xe9c3f38a4f0fc9) (w 0x1a623f82aa804f 0x13d20d2cc5f042d 0x93c64d421788fe 0x1e2c0bb8758846b)))) (q (q (q (w 0x232c1d343038862 0xdf630188f686cb 0xa21d8c60f15fd 0x17fc31340298c12) (w 0xee60048524876b 0x962054c19f0151 0x31c559419f8c16 0x105e0be8a1a84b3)) (q (w 0x248a21ac4b30961 0x183c4ca444d8c06 0x12b61a08ab68953 0x1722258c6110b2d) (w 0xe9c19944b98c22 0x173401443338656 0x12ee30384bc8053 0x219225ec60d1199))) (q (q (w 0x183449244d38bfe 0x13e608689d089b7 0x140a256c3430959 0x1ae400e44ff8336) (w 0x194433c82628a13 0x142628488148a3f 0x1d9a290c5430b49 0x1da2292c7690c0e)) (q (w 0x7229ec76b0bfe 0x15d435945438246 0x6244b382fc8a8b 0x634323889b0f9e) (w 0x68c0cd81a102e6 0xc3c08c87a50a12 0x25ca0c6c5450a86 0x16c0c689cb09f2))))) (q (q (q (q (w 0x52408c8097042a 0xe5c2bb81ad061e 0x1b400d83c10a8a 0x68c2a183211492) (w 0xc8451f85090336 0x1d12036c6b30a86 0x52607387a504a2 0x1492036c06d0039)) (q (w 0x1e43a9801d0af6 0x6c0d1806d0112 0x124c00d401d8a12 0x6c4dc801d0726) (w 0x63600e896a80db 0xce447182411641 0x63412e806d064e 0x7444a8a83003a))) (q (q (w 0x63444a8a3f0246 0x7444a8a01003a 0x5dc3c8401d831a 0x203a0c6c75f00db) (w 0x1ffc3af88131166 0x1e6c3038798872f 0x1f5c30387d88927 0x7600e82c489f3)) (q (w 0x1e143b583e7082d 0x6c41088430346 0xb16300860d003a 0x2c6a20bcafd0642) (w 0x17940d881eb061e 0x1d3c457847514a6 0x210c0b9801b07ce 0x72284c1a3003a)))) (q (q (q (w 0x2d32292c513039a 0x165411c4543835a 0x6cc0e4851b0f4a 0xc3c29281ad1636) (w 0x1b1435f88bb0dea 0x6c1a585090dd2 0x1e9441b82388a13 0xc3c58d81b30392)) (q (w 0x2d4c37486c51176 0x7340d6801b0782 0x149600e860d0a26 0xc3c5bf8c751645) (w 0x7340d68525033a 0x7400d81730a12 0x73628984530c1a 0xce4157c31d055d))) (q (q (w 0x734292c0c70a13 0x2bdc47141cd803a 0xb1406388a10562 0x742898417039a) (w 0x11ec08f42c5829e 0x36434586ad05de 0x18455c86390352 0x180440b405f80be)) (q (w 0x105e0e487a485df 0x11ee0d981b10472 0xc3c32588ad1636 0x2d2a2a2c17302de) (w 0x105a2a8c819061e 0x3bc2a28b1b04a2 0xc3c5a587630efa 0x151442185508a8b)))))) (q (q (q (q (q (w 0x15160d8860d003a 0x6c42a281a30aa1 0x14942a2c31d0c1a 0x1496162801d05de) (w 0x2dcc08f45518642 0xbec14282a10c3e 0x36e06d80ef0276 0x8c2c281b31431)) (q (w 0x17402f80db0fb6 0x28404f802d00c2 0x226c31e8633115a 0x1924325834d0692) (w 0x123c0b7892b0c8e 0x1e143b580ef07ce 0x208441488430346 0x149457e81730aa2))) (q (q (w 0x6c19582b3058a 0x1804306801d0b9a 0x44c0a48470805b 0x7401181b3093e) (w 0x17e187880a80bb 0x17404fc37705ed 0x69c02f849f0bca 0x8c0b986010136)) (q (w 0xc3c3b5405d803a 0x180402e8b9d0346 0x744218b9c80bb 0xd3c483405d80ba) (w 0xa1c14880410a36 0x11ec00585950436 0xb2440c80250366 0x76c5a58b850596)))) (q (q (q (w 0xbec17e81b104fe 0x1c6c00d831d0642 0x1bd4456860d0fa2 0x191c324864b1136) (w 0x1f4440089ad0276 0xb402e81730c1a 0x27c4fb4041829e 0x127c2f28a531636)) (q (w 0x1ffc02fc01d043a 0x1040a7802d00ba 0xd1c5b4846a813f 0x127c09d83e711ae) (w 0x27c405876b0fb6 0x5cc02e80410346 0x53c00e801b0782 0x31ea020c02d0c02))) (q (q (w 0x208440588a1093e 0x2bf4157801d018e 0xb402080c70672 0x1804306814f003a) (w 0x6ac55e8416805b 0x10600d83c10346 0x17641081a30985 0x1e9451282a9170d)) (q (w 0x68c0208abd0362 0x10600e801b0782 0x6c044829d0f4d 0x6c02e83210082) (w 0xac45a189b8813f 0x2bf428488a111c6 0x183400e801b013e 0xc3c02e409f8c02))))) (q (q (q (q (w 0x1804016809f018e 0x53c00e801b0c1a 0x18043cc402d9026 0x6c418d805d8f3a) (w 0xce457e81e70a12 0x27e016801d018e 0x17940e6849f0f1d 0x6c40e781eb0f2a)) (q (w 0x6c3a88079003a 0xb40cd879d063a 0xc8404f81a30c02 0x27c016819b0f3a) (w 0xc8c3c940a18c02 0xb430680a10e36 0x66c191871a8143 0xb404f80a10f32))) (q (q (w 0x740118c0a813f 0x740118b1a8143 0x1e4c26d8798818f 0x31c529831b08ea) (w 0x14240b9802d0036 0x27c011871b0142 0x161451240c7803a 0x151206dc01d035a)) (q (w 0x17c4cf878f0696 0x142402083e702e6 0x2841f087990ea2 0x8c016801b0646) (w 0x7404f82cd01ce 0xc6c58d4041818e 0xb4020805d00bf 0xb600e809f0046)))) (q (q (q (w 0x2d0c3d280890035 0x88c0d882b111c6 0x1e9458e801d0672 0x238c0d982b11686) (w 0xce412082230362 0xce465f802d003a 0x23943ae4041803a 0x23c44e4405d8036)) (q (w 0x17457987950ec6 0x66c0d18173005a 0x7424f84750036 0x337c165405d8082) (w 0x17600e805d01ce 0x1bdc0738b3d0915 0x17f416581b30c52 0x38c156899d0f62))) (q (q (w 0x149c2f0801b005a 0x66c0b9801d0bca 0x103202ec05d0082 0x5cc3ff809f945e) (w 0x892050c01b00f2 0x2843a880c78276 0x5cc0d1819b00ba 0x27a02ec02d0082)) (q (w 0x27e0208173005a 0x22ac3e689ef12f1 0x1d5c3e98079013e 0x74421801b00ba) (w 0x17602081a302e6 0x27e3eb8acd0449 0x66c0b9802d00ba 0xb404f405d8082))))))))) (q (q (q (q (q (q (q (q (w 0x27e020819b02e6 0x33d2050ca2f1521 0xb43d286750a4e 0x27c24783e702e6) (w 0x6c020805d003a 0x5cc01680790142 0x17600d805d0082 0x1743a880c70ead)) (q (w 0x66c0d18173005a 0x73c54140418082 0x17600e80410046 0x8c02e830915f1) (w 0x103a020c01d0082 0x1e9424f8abd0c9e 0x6cc0f581c90bca 0x5cc0d181ab0362))) (q (q (w 0xce418e830f0642 0x1041918843005a 0x17600d83c1003a 0x742a18a2511bd) (w 0x274020805d061e 0x9ac3d840418082 0x1e9402187930fa2 0xce40b98323005a)) (q (w 0x46400d830f0082 0xc7418783210362 0xc8406d81b080bb 0xb4546805d0a86) (w 0x1045d4409d8082 0x174011823d0f4a 0x26ba02ec09d003a 0x27602e801d0dae)))) (q (q (q (w 0x7404e81ad15f1 0x5cc12c409d80ba 0x27416680e71316 0xb43d2801d0036) (w 0x227402f8792813b 0x9fc3e880e70112 0x6c1648023059a 0xb43d28043003a)) (q (w 0x4743c9405f8082 0x6c43d7889b063e 0x9fc14c82970fa2 0x10401687a50086) (w 0x5d46468792813f 0x1dec1348ba302e6 0x27c16580e70206 0x6cc0e781d70016))) (q (q (w 0x10c40e809d00be 0xb400d83c10f4a 0x151c2ef409d8082 0x38c08c82ad133a) (w 0xb2404e858500ba 0x27ea04fc01d0046 0x1614050caf700ba 0x27604e809f003a)) (q (w 0x2d5204fca991165 0x6b43a180e7134a 0x174016801d01c6 0x7418d80e2818f) (w 0x1e4016864f00ba 0x1f3206dc75f0036 0x1f5c016809f018e 0x6c3ab80790fa6))))) (q (q (q (q (w 0x284011401b81b6 0x6e00e801b013f 0x7204fc09f0039 0x83419340a18142) (w 0x65c05088e3047e 0x174136808d0672 0x23604f801b013a 0x39c0cb83b70f25)) (q (w 0xb24166825904fe 0x762050c7d1003a 0x1e9402180a11892 0xb400d809f011a) (w 0x274002805d0082 0x1411e898e8037 0x6c0b9833904b2 0x17a00dc09d003a))) (q (q (w 0x2a32021c01b0b0a 0x10400d804303aa 0xcc194401b805a 0x6c094801b003a) (w 0x1062bd801a805b 0x10e00d81570039 0x6c019830b00a9 0xd2c0584055803a)) (q (w 0x10448d884c80bb 0xcc154819b00aa 0x6c0168043003a 0x33d2016c01b0aee) (w 0x10600e801b0066 0x6c020857b1469 0xb416582c9004a 0x18c43bd401b803a)))) (q (q (q (w 0x3b43dd401d998e 0xba43ec40258ef2 0x67401e402d8ee2 0x17e2020c12f025a) (w 0x25ec0e84043844e 0xb7c40a40558312 0x2360e887ce80bf 0x224204ec0ed0c7d)) (q (w 0x236c40e881f108e 0x28658687b2813f 0x1f0c3f482db1061 0x31e26d88308163) (w 0x1fe206dca3d11cd 0xd2c22e40e38112 0x166c1f18ce881df 0xc6c12b41038b3e))) (q (q (w 0x47e32c86f88227 0x1f7201cc0390189 0x2eda062c7e907c6 0x4be27a872b07be) (w 0xbe4025821b0cc9 0xc3c5ca414985f6 0x69e2d9899882af 0x6ae5f98413175d)) (q (w 0x101c0e584150959 0x7263a48b2f129a 0x17140e6c4b317a1 0x22a20e7c1730862) (w 0x13640d689870072 0x222a01cc4d509a2 0x1faa0eac07b04a2 0xe9c3f487e5149a)))))) (q (q (q (q (q (w 0x7661a58b6a83af 0x203c40a834b1365 0x7ae0ff88b883cf 0x8363bc82d90fc1) (w 0x89e3da81830ea9 0x8f63f081830ebd 0x204a12cc0cd0865 0x60c60e4269916e)) (q (w 0x1fa41d383bd0ece 0x79c093881084d7 0x1de2093c8130ffe 0x1ffc3f088150bae) (w 0x24ec3b941e7874e 0x6c3c5426d8fba 0xa1616f82e90f0e 0x207a07ac0f50fb9))) (q (q (w 0x1db2063c7fb018e 0x2fd430d4285850a 0xa5e16882d714da 0xa760fe80810b9d) (w 0x1462145c0f70515 0x1f4a154c1e503ba 0x1f02156c7d50a16 0x11fc41e42af95d6)) (q (w 0xbde0ff8872858b 0x82217ec6c3079d 0x10141de43278cce 0x14a46414329880e) (w 0x7c60f883848783 0xe163f481830ecd 0xf863ac89e913e5 0x60c206c9e90e9d)))) (q (q (q (w 0x1f821f0c3e102fe 0x20f4406440f8036 0xf861f083028827 0x2082219c17f0f05) (w 0x1b6222ec81d10f2 0x25f41ae418f831e 0x180c647435d800a 0x11c223dc3a70c12)) (q (w 0x1a6c197448b9202 0xb9c248432f86e6 0xa84392448f85c6 0x17ac2ac85610a6a) (w 0x174c0f285331762 0x1ca426085b310ae 0x1d1c38e83730e6e 0x2ee43c344918c0e))) (q (q (w 0x17ac3c585610036 0x12442468bb7091e 0x16cc30383730e6e 0x1ea43cd44918982) (w 0x27fc4cc850c895b 0x1ca45b787470e3a 0x232437686c906e6 0x12b423f848d1762)) (q (w 0x181c26084c50922 0x12463c9879b0b66 0x124624888690f35 0x12b62828be30a05) (w 0x240a1adc35b1341 0x130e0b7816b00e6 0x1b8a0e4c1990391 0x13d62c785931786))))) (q (q (q (q (w 0x2542284ca7117d9 0x26c2292c50312ea 0x12cc5c7453384a2 0x150e16f82c08a6b) (w 0x12b22a2c3e30991 0xa944ee45478342 0x1e822a8ca431332 0x6a45d886ad090e)) (q (w 0x67c12983f107d6 0x67e1b9869b14d6 0xfae19583a713b9 0x216a1f8c4d912d9) (w 0x109c2d745918342 0x1c1430986a50512 0x163c2b289f50e06 0x124009821f03c6))) (q (q (w 0x2b1c11d888106da 0x17f437b86551176 0x154c1d187af1216 0x9343a742898a16) (w 0x159626c8502884f 0x164e12f81830eed 0xfce03c83f312f1 0x1e022cac28d10d9)) (q (w 0x182430687830066 0x1eda2cbc6030f0a 0x1fea2cfc75500f2 0x20522d0c76900f2) (w 0x18343de4485890a 0x165c3bd45a38f86 0x204c299875e8b2f 0x1da40c2881e8a67)))) (q (q (q (w 0x172600d87ba8b87 0xcc64d860d1529 0x11ea1c1c7a50706 0x1274508447b8c1a) (w 0x180c67e449d912e 0x8ac1d383830fa2 0x20421c1c81103fe 0x172e1d3830f0236)) (q (w 0xe9c5418895074d 0x1dac30087668baf 0xa3c14189088bb7 0xafc0da81bb0be3) (w 0x175c4af45f98582 0x46e408811b0b96 0x17e22e5c30f074d 0x18060b786490c4a))) (q (q (w 0x322304c0ed0ef1 0x1dc419882904a2 0x182e2e5895e8193 0x6c3e186070f89) (w 0xbc3564607874e 0x554030843904de 0x36409b80c302a6 0x23a416981a91212)) (q (w 0x6ec0da864903f2 0x18cc32386410e8a 0x1dc076816f0c96 0xbc15a85f8805f) (w 0x5bc3a286490c4a 0x1d5c54e80ed00ee 0x66c0d187710f12 0x10641c18c9b0342))))))) (q (q (q (q (q (q (w 0x7fc1d3801b0c16 0xbe08d81731022 0x247403b82df0c01 0x68c1b287710eae) (w 0x8ac1d383830342 0x46c0b9881103fe 0xc3c0914061805e 0x20a2061c3a700c2)) (q (w 0x341a06cc8190c06 0xbc08d80c306ca 0x45c04d83a700c2 0x1bec15086388187) (w 0xaa45f382c3026f 0x15dc40c88c3154e 0x20440fc801b0bf2 0x173437a86250b16))) (q (q (w 0xe9c017811b06ca 0x79409b8be682a7 0x6f4641850b0586 0x7e42fc85771052) (w 0xcc2e6858b1022 0x54c30183a7005e 0x1e0a09bc6f50c4a 0x23640d087850bfe)) (q (w 0x6843bc4153874e 0x4dc187815282ab 0x1dc0b786490186 0xe9c030811b02e6) (w 0x6f42bb80d88187 0x180c3b04137805e 0xb4e18483a684df 0x15e413188530e01)))) (q (q (q (w 0x6c40ed86510cf2 0xb0416182a105a6 0xe9c195830b026e 0x162c0b9881103f2) (w 0xbc03080c30b96 0x1daa09bc6250236 0x15e4380426384de 0x4dc324892904df)) (q (w 0xbc03085cb02e6 0xd9429e41378236 0x30c2e581370346 0xbc08d83a700c2) (w 0x17fc18787c680c3 0xe9c00d83650f8a 0x23743018ae68187 0x6c3d980c30f7a))) (q (q (w 0x16c422140c3874e 0x149c469846d08e2 0x1e1444684a7117e 0x36209bc8d90b16) (w 0x11b423885b10886 0x129c45f85770a4e 0x4dc301877b111a 0x5542e5813791b2)) (q (w 0x3f43ff80ed01ce 0x46c01780c300c2 0x5561d3881103fe 0x5541c181a10ee1) (w 0x30c1d3806101da 0x20440ff811b005e 0x1862cb83a6805f 0x320a061c47b1035))))) (q (q (q (q (w 0x1f1a08dc873108a 0xe9c00d87bd0c06 0x1f1c2ff87c482ab 0x7a60bb81e885a7) (w 0x1521c1c5c9074d 0x7c1b0441982ee 0x1dc2ed41f383e6 0x1d5c09d868486c3)) (q (w 0x18fc03b879f0ea2 0x110e11583a70036 0xb4e1d3801b05a5 0x9ba23dc687127d) (w 0x180c3ed426f8112 0x4dc3ff45978fa2 0x1e743018792826f 0x5cc391801c8bf3))) (q (q (w 0x6f41d3826f0c7e 0x3b4017857701b2 0x21aa300c15500c2 0x17e2301c13b12f6) (w 0x98c2cb831b03d2 0x9dc13d85d70362 0xe9c12083370446 0x291c073813684c7)) (q (w 0x18a419c81730c7e 0x98c137823b0ce6 0x3640de8601022e 0xe9c06181550aee) (w 0x1dc04e40c3805e 0x54c169853d037a 0xe9a04ec17306ca 0xbc061809d0672)))) (q (q (q (w 0x20a42ff8826813b 0x22540d840d98aee 0xc2c18480d906ca 0x15dc40740d9874e) (w 0x297c1d3409d813a 0x1e5204ec0c3013a 0x6c43e9831b03d2 0x274120827304ee)) (q (w 0x45e1d38577005e 0x46c2938b510361 0x1d8c06c81168237 0x15dc1c188110236) (w 0x30c120827304ee 0xbc1d3809d04f6 0x2dec0b5409d8246 0x36652083a68187))) (q (q (w 0x2741d380330de1 0x19cc314808c822f 0xe9c520809c8237 0x22a420585208247) (w 0x9dc08b84d10776 0x48e1d3809d0246 0x156282817300a9 0x10543af84190f21)) (q (w 0xbc3e7808900aa 0xc8c18781170a22 0x15604e8123074e 0x2763eb860d0fa1) (w 0x45e3cc860d0f25 0x48e17780551025 0x2f2425985f50a05 0x5cc4d641378342)))))) (q (q (q (q (q (w 0x18a411b82410672 0xe9c3498695115a 0x27408b8913005e 0xbc00d81370b46) (w 0x48c191830f00aa 0x4de02a86b3074e 0x27408b860300c1 0x154017801b0b46)) (q (w 0xe9c0918323061e 0x7cc56c4137826e 0x8ec11b81b30482 0xbe4146838282a7) (w 0x19b444d87cf02ab 0x26dc24f84af02a6 0xe9c091830f005e 0xc840d881370b06))) (q (q (w 0x54e1d38123063a 0x8dc30282510e31 0xe9c00d81e98476 0x320a0f9c055005e) (w 0xab43e9854f0b1a 0x5543eb87d50f66 0x19bc44d86ff0dea 0x17d45fb81f30cda)) (q (w 0x6c0a985890bbe 0xc3c02a802f0456 0x54e09b83a70246 0x5cc0d1811b03e5) (w 0xc3c0d881ef0672 0x48c18e83210646 0x30f40a98137074e 0x48c18e832102a6)))) (q (q (q (w 0x46e02a86b3074e 0x176a091c0550d65 0x9d455e8077114a 0xe9c08d8055066e) (w 0xa3422141378246 0x1d3c3aa875701da 0xd8418780770c0a 0x68c0cd8abd0b06)) (q (w 0x4dc19c8b9302e6 0x15401783a70036 0x28fc1d3402f8236 0x12bc5834137805e) (w 0xac45a880d50bc2 0x15409b81b10112 0xbe01781230236 0xe9c1b081a30c69))) (q (q (w 0x1541d3802f0642 0x183462a402f8236 0x1a1206ac0770ec2 0x186146806101da) (w 0x27408b8b350276 0xc8418783230362 0x168c5d08583154e 0xc7408d80d50036)) (q (w 0x15401783a70e36 0x2b3459a8060822f 0xc3c19181b1013a 0xe9c00d85a30642) (w 0x1fe42c187190e36 0x22406a81170c1a 0x1c6c18e801b0236 0xbe1d38055005e))))) (q (q (q (q (w 0x68c52a8c130a49 0xfec48f853280ab 0x25441d5832303ea 0x154017801b093e) (w 0x2bd44af8a55074e 0x8ac4af805512b6 0x15d41d3896b074e 0x15f40174061805e)) (q (w 0x3b44ae80c881ab 0x2a7443340c98bb6 0x178208bc3a70036 0x91208dc4fd0bea) (w 0x1760b981bd00ba 0x1fd43b188f10e59 0x15541c3805d104a 0x11ea02ec02f0a1e))) (q (q (w 0x45c146805d03ea 0xfec3ff8abd02e6 0x2cea02ec3a70036 0x66c02e85670be6) (w 0x324017857f0b96 0x68c1b2877901aa 0x1760308173074e 0xdec08bc42f06b5)) (q (w 0x46c02e89ab093e 0x324017857f043a 0x68c1b2877901aa 0x1760308173074e) (w 0xe0a030c28705f5 0xbc2ba86b300ba 0xe421a850280bb 0xe406c83d68073)))) (q (q (q (w 0xe9c02e81a107ae 0x15d40174039805e 0x2bec5e4402f8072 0x6840178afd0966) (w 0x322a017c3a700ba 0xe61d3802f0066 0x2e0202ec4991855 0xbc3788039005e)) (q (w 0x1de4519893c805f 0x6c3dd87910f9e 0xbc3704039874e 0xbc46287a48193) (w 0x3561d3831d0642 0xe9c18783230071 0xe61d380d90a6a 0x30a06cc02f0251))) (q (q (w 0x36424986090276 0xe45c9832302e6 0xe9c19c80d5074e 0x2e24378803981aa) (w 0x168a01cc3a70072 0xe9c00d88dd0066 0x108c4bf816c8187 0xdec4e082af0b3e)) (q (w 0x254c4db836f0b62 0x127c08d821d0bc2 0x5cc02a80c90ffe 0x36430383390276) (w 0x6c401787a504ce 0x1e1c061831d0642 0xe9c191801b0072 0x25c42c387b68193)))))))) (q (q (q (q (q (q (q (w 0x192c2c286c10f7e 0x4ec064876f13be 0x1f0c30380550eaa 0x99c0618b9301b2) (w 0x6c01c81b10f0e 0xc8c190802f0f4a 0x1f2a01cc3a7063a 0x1f4c4b880558b0e)) (q (w 0xce40d187570fae 0x6c401787a504ce 0xcc04e831d0642 0x1b041d3830f0072) (w 0xbc35e40c38c96 0x30c4bc80548193 0x68c3ab81730192 0x99c19c81a10c12))) (q (q (w 0xc840d8802f0f4a 0x1ecc019809d063a 0xe9c187801b0072 0xdbc2178b1680ab) (w 0x46c10e85e5067e 0x1543ff849f00ba 0x99c0198339013a 0x1e9418e83210362)) (q (w 0xc3c01c80c9005e 0x15ec27c4055874e 0x1e94187803900aa 0x257a017c3a7005e) (w 0x752017c02f01b2 0xbc4eb403987ce 0x1f9c0d387e880ab 0x2c0c425405d8fda)))) (q (q (q (w 0x1f7204ec02f0fd2 0x22457740c394f6 0x3563f880c9805e 0x3663b181830fc9) (w 0x23ea08dc02f0c99 0xbc4c54123805e 0x54e01787b0826f 0x158a0aac02f0e85)) (q (w 0x5fc3a741d5843e 0x2d5c41541ef8306 0xa34168814883e7 0x8cc2b8424583c2) (w 0x8ce01787df051a 0x1762131c02f0669 0xbc2e9426f805e 0x9ee01785d484e7))) (q (q (w 0x166a169c02f0b31 0xbc2f542ef805e 0xcde01784f6866b 0x17b219fc02f09e5) (w 0xbc1984361805e 0xd9601787a08663 0x1b1a1b7c02f0f59 0xbc1b94383805e)) (q (w 0xe9e01789f086e7 0x1d1a1d5c02f0ca9 0xbc3d743bb805e 0xf9e01785fc87af) (w 0x29c2205c02f1005 0xbc41e4419805e 0x110e0178840885f 0x215223dc02f109d))))) (q (q (q (q (w 0xbc42c4493805e 0x1346017886c8933 0x220a279c02f1101 0xbc45c44f7805e) (w 0x139e01784e689f3 0x218227ec02f1921 0xbc2ce4521805e 0x62e017818a8a4b)) (q (w 0xfa1f4c02f07d1 0xbc2e7403f805e 0x125e01784968a67 0x10b229ac02f1839) (w 0xbc4e9442d805e 0x155601787de8a7b 0x2bca2b3c02f15b5 0xbc2a94571805e))) (q (q (w 0x85e01782168aa7 0x24b22c2c02f13b5 0xbc1124589805e 0x1636017865a844b) (w 0x36a2cbc02f151d 0xbc57840db805e 0x166e01789e08b33 0x4ba2cec02f1559)) (q (w 0xbc081412f805e 0xa76017829c8207 0x7aa2d1c02f1535 0xbc19741eb805e) (w 0x14260178508865f 0x1542209c02f0825 0xbc0cf4551805e 0xb1601782c4833f)))) (q (q (q (w 0x27b2144c02f0511 0xbc2ca45cb805e 0x165662e8758805f 0x9ea2e7c6371041) (w 0xb641f545d38b66 0x175e146836e8bab 0x17661f3850b177d 0x17da2edcc1b1019)) (q (w 0x110c3e945df851a 0x68430445eb8faa 0x17ce0ce83928bdb 0x10aa2fac529158d) (w 0x6b451245f78d92 0x1f4c64187b2835b 0xfbc05a45f98faa 0x1ed41468026816b))) (q (q (w 0x1f9c64187b48bfb 0xa342cd45ff8fca 0x11be599846e8b37 0x1d52200c4d50801) (w 0x2c9c19c46019562 0x5dc30087bc8c07 0xc8c3da460182f6 0x182e558872f0c0f)) (q (w 0x180630586010f0d 0x182e3008a790edd 0x1dbc305817f0c0d 0xc8c11346018c02) (w 0x5dc3c342278c02 0x89e3008755044e 0x29bc03380a313cd 0x2cb427f4037806e)))))) (q (q (q (q (q (w 0xffc59740678336 0x66c0338a6f09ae 0x28e554850280cf 0xffe0cd85e914b2) (w 0x148203dc07b09ed 0xc941f644d78276 0x5cc44b85e98642 0xe0411185a48c03)) (q (w 0xecc2258401068a 0x180438880430ad6 0x12742f44043835e 0x2952021c04302e6) (w 0x6be0b985c1119e 0xc94021803307d9 0x13da019c043035e 0x30fc1f5404380ee))) (q (q (w 0x88e0de84f2835f 0x1c8437e8abf0881 0xb4416b86530c42 0xece18b87ce8703) (w 0x1482200c3eb0f91 0x2abc1c0444b91de 0x162c19882db0aea 0x1a8c01982190bce)) (q (w 0xeec38e86f50756 0x1f8419283b30896 0xcc2019c5770642 0x86616d827b0d3a) (w 0x2212096c4510259 0x5ec40643218226 0x8cc2c243258f22 0x112e0ba87788767)))) (q (q (q (w 0x60451d44518f22 0x23820c0c77908a2 0x13ec0c0817306fe 0xc0c454859104ae) (w 0xdfe0c0825709aa 0x6061bf862f0301 0x89c0bd84d70fa1 0x16aa1bfc30f0036)) (q (w 0x7dc24ec50d0ae6 0x187437682f909a2 0x4fc09e81bd0376 0xa341d9836f0586) (w 0x1c741d5862b0d12 0x58c29044d58776 0xd643d2416389aa 0x89c1bf878902c6))) (q (q (w 0xfb40b9830f0036 0xb7c3d441818302 0xd601a812a844f 0x1faa1bfc2db0661) (w 0x22f41eb43ed80ba 0x15642ec44d59272 0xb4e1ed82d289f7 0x21d2286c47504e5)) (q (w 0x944021410f821e 0x94620386228087 0x23e047840307b1 0x20743f184090e4d) (w 0x15bc1f488211036 0x1e9422384450bc2 0x101c20183fd0afe 0xf642c1858707b6))))) (q (q (q (q (w 0x33453f801b0af2 0x22121fec4650e2e 0x39c0aa81731556 0x1bc1fe84650036) (w 0x1bc07381548807 0x5cc0b083028813 0x6c029804f0812 0x100c222844907fa)) (q (w 0x119438b80cd0016 0x102603b81548807 0x8c588456b83de 0xdec2f289bd0592) (w 0x1d3c17487690bc2 0x7bc21685830ad6 0xef4085846501ce 0x5f4204456b8036))) (q (q (w 0x1e942b587730eb2 0x100c2bc83d90b0e 0x42c00d80e707fa 0x7bc497877887fb) (w 0x5cc28385228807 0x1dec2fd85bc8ad7 0x207c3f1881d1032 0x111401f85010ade)) (q (w 0x6c4fb8b190732 0xf442b587a50e2e 0xe542c385830af2 0x119400d80cd0722) (w 0x1c5c00583fd0216 0xe5612c80cd08ca 0x146028805702c1 0xe561ca846904b1)))) (q (q (q (w 0x10b21e8c1911325 0xca403b81d70b2a 0x1c2c202840707b6 0x320c3b241d786e6) (w 0x882194c7550ec6 0x1d920d2ca0b034a 0x1c9c3b542219322 0xff60b7807718aa)) (q (w 0x95a176c2ed1069 0x31540aa406b80d6 0x1ae0b9806a8ad7 0x10ba2c8c19302c1) (w 0x28e43b445bd95be 0x142c2fa852708f6 0x1bd402187650652 0x10222e0c1bd0776))) (q (q (w 0x10263b18819030a 0x17a647a83d111e5 0x13c1ec85790841 0x13e0b083d100a2) (w 0x1462f48173064a 0x5c43dd82330f9d 0x54c3148051026a 0x1408885870f4a)) (q (w 0x111422480cd01ce 0x964232846913ee 0x29419c4051872a 0x2a1400e852302c2) (w 0x5cc035800b0212 0xd0c1cd84450892 0x964232846913ee 0x334028814d0afe))))))) (q (q (q (q (q (w 0x20342f085bc80d7 0x8408483d907b6 0x1441cd806b0016 0x27dc1a180cd1632) (w 0x15fc12c846508d2 0x102c09a81a480a3 0xe5406680e70b0e 0x148a035c57f00a2)) (q (w 0x2c084801d061a 0x14412c80cd00d6 0xc940a2804e80d7 0x16450540a582e6) (w 0x2b9202cc40b026a 0x15e41ed83370ade 0x1b7c406805907b2 0x1660aa806f06e6))) (q (q (w 0xb0429385e30b29 0x1e7c30283290326 0x1dc02c83d1009e 0x2942058155026a) (w 0xeac1dd86890dea 0x142c381110f4a 0x11142c1805100d6 0x27dc58c83430892)) (q (w 0x11941ca80cd01ce 0x13e2bf825908d2 0x1461ec86dd0735 0x15ac17f85c10f3d) (w 0x18a411083fd02aa 0x140c0b987a502a6 0x111c22285830ade 0x101c0a5840507f2)))) (q (q (q (w 0x146211805107b6 0x8408882510129 0x334073858700a2 0x9642348465072a) (w 0x1a3c2804021809e 0x862bf802080a3 0x151c28384450295 0x75c0aa40598342)) (q (w 0x140c0b987a50b06 0x39c028814b088a 0x84002811100b2 0x119402780cd072a) (w 0x161c066839904b2 0x1f42027c46b0043 0x6f4161828d192e 0x18a420488f50f76))) (q (q (w 0x1461dd862502a6 0x17943eb88eb0fb1 0x146c1618527051a 0x189440787bb037a) (w 0xc3400d83bb0dea 0xc7c0d8833904ee 0x39c02783470636 0x4445ec87a50326)) (q (w 0x1408a8021138a 0x160c02840218036 0x1e94033801b061a 0x214424d8391011e) (w 0x39c5ec802108ce 0x6c0028111022a 0x29c13a8a008043 0x13e0298065063e))))) (w 0xefc191831f0ad9 0xa3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(13,1581239),(14,123155772538913),(16,7637821327565634289803),(17,136901748514982),(18,12215058455),(19,8634112159971266789426),(20,1035928528602734689),(22,9150422813657874776121),(23,58827831959599),(25,139104395567159),(26,6235720156976914792583),(27,68007981018575742002372745),(28,34155954825249060334985233),(29,1666460512773005362),(31,1117019163707097185),(32,534850550383464911527149207686),(33,508963386433069073),(39,507613752681467572516757266568),(40,4868357727313381307404248119746700),(42,287),(46,9298240005715929276480),(47,136343267500057),(48,172627285418010),(49,299616854535100679027463176198),(51,1013428127551463581),(52,113643491678320666228826199),(54,10469253137),(58,12322888955985366491143),(61,3800385093794521276433),(69,3210107309380807507974),(70,1288131758478589966),(72,788223404620783751),(75,113261375783055),(76,13577312604388663763017),(78,1080969474155085872),(79,7626800101776549316084055187292256),(80,9150449853955188408377),(81,1013428677307007133),(84,1013423727491358865),(85,1666460520423522354),(88,9150666030035837517881),(89,100949475365906288218857486),(90,34155733450810477121011761),(97,927847086824210465),(98,8855365002463449587776),(99,74962256262181963698995232),(100,43433863675930),(103,76171514195260714602135752),(104,1000363755068018761908720402476),(105,116010692018355),(106,113252852039706),(108,1035933477075992609),(109,74962256181087482048905248),(112,7969808679346547925142),(113,1080977167783157775),(114,1013428677844148381),(119,12618036865563303231567),(122,927847086555775009),(128,118477903405421912725274630),(129,7464550728467797728579036809797680),(135,118209782341767),(137,1008912431550955553),(139,69521204589671502216544456),(140,102266863739049),(141,1441214007528063023),(142,172627285393437),(143,2957639),(145,7600896313664087523350),(147,108208011521562439939965007),(148,1974318),(150,8154433775207860871318),(151,123323420671523352985853984),(155,43433863675926),(160,2139948428184489377798),(163,10470252679),(164,777458383382388615679209488424),(169,428),(170,2147663886),(171,139100771516449),(177,32439284391969),(181,157232310468630),(182,157232310468622),(183,157232310435854),(192,139103053250593),(196,10469466139),(197,72543149938081230081458264),(198,10470162465),(199,307038449625372704797419380784),(207,309521583406421588864202440721),(211,68727597834347),(212,222104838832168),(213,1121520013012082833),(214,1139547611030405301),(215,136343804370976),(219,31131758528153741401669642),(220,13208413748962376736809),(225,14462490573459618586630),(228,123709487816849),(229,123709286916241),(230,9187491972433707212945),(231,75263934238194521875161121),(232,1288115259294613518),(234,33853944816841031007215656),(236,108203325476540737525571663),(243,13873068553797801017460),(244,747788327763868571996120236046),(245,58827831894042),(247,83572547919905),(248,128102769434758),(249,9150666053128802877545),(262,105563317280823),(263,1080987069696835665),(267,12987052816778924843040),(268,4464634540573453639712),(270,139104932864213),(273,463901001410535466),(274,100609273626650),(275,563016479780823065),(276,15828342356412694454294),(281,2176963524517500731407),(282,72544183090809514660061227),(286,12886081569),(290,777458383603781073609809076270),(291,14905478146905801613352),(299,123155772473377),(302,132504104468526),(304,33851841631294956146851856),(305,1441187618644951072),(308,131945757794336),(309,15975961337305821478959),(310,708163969235181989925675720736),(311,1693419987324829752),(312,33853944816850376856051752),(313,1693419988130267224),(316,8855365002462174257199),(317,1693419988130267192),(318,8855450581309045489808),(322,702645112874147868),(324,307042076919425948391274004518),(325,11437373171306787553299),(331,960732746783178471124440047654),(333,123708548259985),(334,3800385095994014294027),(339,15532680958410100195348),(340,1612345298024603689),(341,13872496542763753201752),(342,1053968769124950074),(343,1053968768856514614),(347,1378133375638200343),(354,544988887064903712),(355,25994783138088232987738118),(361,1657439569421631592),(370,9150593984536695742522),(373,8302003221998886633617),(374,9298276029016866521177),(375,1657386792527921200),(376,36269877760486248263516184),(379,91277847448039477437923375),(382,1932087675817869326),(385,105563586428961),(400,123157450194977),(402,15033663521),(403,14905446625006609326090),(407,4362534960),(408,175926222979104),(409,175926222913568),(410,208915598835820),(411,1585320401323032608),(414,36271058496239748084465688),(415,1585320401323098192),(427,106114617442461),(428,139101174358176),(429,8486475169637500330190),(430,118211393020039),(431,1040450275608043655),(432,208915598835804),(434,53332488683552),(439,30790016974870),(441,413),(442,1013428677843878045),(445,16711819465),(446,12987070831177165439005),(447,1441218405574565920),(448,503677388511116231227065908077701942927404),(449,48384350666807),(450,1080969473349779489),(452,8486470661086043586694),(457,106114617442449),(459,100954161410922488376451086),(462,916151800548483178192161341490),(467,931039717331005828323848421448),(469,432),(471,123708011569297),(472,1441214007527989280),(473,265742617738952726),(474,13872514559909296537625),(475,265739867953274902),(476,76473192009125538680750227),(477,420),(478,1080969473349263407),(480,108203325476540737525309487),(484,846851936088311591789258203212),(485,1504246261309063182),(486,916151798998420677817390448690),(487,1504245711217672206),(489,1116998272919207993),(490,114857251031295008038592619),(491,416),(496,1085491218140495905),(499,424),(500,1117024664419754081),(501,4362534944),(502,9298276037814302277696),(504,1139534414273028249),(505,827030392408698227366784401425),(509,117659959230487),(511,1121520016166494365),(512,864793386929291296),(513,105563317993505),(517,2147696662),(518,8892344039765488893968),(519,1499200),(520,1139543211977154769),(521,123151208546336),(523,100616656707630),(524,1441187618443493401),(525,1049465170840576134),(526,1080987069898670224),(527,12987016787981905813536),(530,1711499815500619868),(531,5608458752491461664792),(534,35737886392352),(535,53332220182560),(536,85771571175457),(537,1116976278525190177),(538,1139539913442271385),(543,1008919579114192929),(544,112443752373287389384572978),(545,58830784872486),(549,10200817693),(550,563003285641101341),(552,10470228001),(558,76171182081736116042850336),(559,1540279456911474710),(560,1540279456911376406),(561,188022327394323),(567,8154433776309922652310),(569,1695790),(573,7785431122),(576,83569393999959),(578,136345415245849),(580,1837521980254421017),(581,69521204589650608743833750),(583,7707625170971742303089255634182201),(584,9150593952646765092892),(585,53332488618016),(586,1414189110826254383),(587,113259361599510),(588,3959832602),(590,8195009662498192237714924686901287),(596,1441278881935400992),(598,1013430876330262681),(600,36574175444400737622622240),(602,1121528813870391511),(603,13355924648406880313355),(604,4612231007314788229152),(605,544997684231733304),(606,34155733468823776454246414),(609,14352854951277199802385),(611,1837521980522823709),(612,563003285104230429),(613,61484056360821860128728594972676866118),(614,15033958433),(616,58827831918639),(617,68727597793372),(618,68727060914268),(619,3959873565),(621,508960090113040416),(622,279803768761040289505453940765),(624,1035933474257379361),(625,12987052816778052313120),(626,203426094538802),(627,3948067150369521066031),(628,15090724729618744590346),(629,1053965470992777249),(632,8486466157489234174016),(633,26391433527334),(634,20771641892937597656682705808196436000),(635,463901001410535438),(636,3959767066),(637,563012083009773610),(638,931005871798895159290219675704),(639,1013430876934512797),(644,6490532023206920968054703158140934),(646,1693472765024043112),(648,1974350),(655,33852284366665173325643792),(656,3959873562),(657,123158188458017),(658,66527433523256),(665,463901001343385614),(666,238048629882912),(668,297139463225581012236298698758),(670,1072075721242671580855396352014),(671,136905372664009),(673,11437526291493953937430),(674,4612194978516896579613),(675,1013430876330533017),(678,1630361895557636173),(680,123617277250579846629040160),(681,58830449360938),(682,32439284351002),(689,33853944816841031007174696),(690,1139534415279685789),(691,32340942624701201153998866),(696,463919145969901590),(697,1819518574713471015),(706,1745010702),(708,48384350666774),(710,7785300018),(712,66498041229166870657138828),(713,68727060570129),(714,9150449851753615007760),(715,1711436585663029293),(716,62126769307665),(717,481917599413035034),(718,12885295136),(719,927841588460568591),(720,1117005966950203407),(721,35737282281489),(732,10469515297),(737,1117015862554853409),(738,105563586494497),(739,1135012669683630113),(740,1581110),(741,1711504762094985308),(743,9298276029012705771609),(744,1020099166546597742856454406176),(745,1693422187489067064),(746,35737819152409),(747,32439351566358),(748,59380809392170),(749,136354474958935),(750,75264635367604908268863694),(751,1396163717200535590),(757,8634112156669644849190),(758,1013416029835419671),(759,1121515067424448672),(760,32340795046248860879224838),(761,106114617385105),(762,13208413754460539248678),(763,1751947539684941842),(764,886435798775119776134115835951),(765,9298240005718076661856),(766,70730646814520904912470075),(767,886435798775146797731880108079),(769,132504104632480),(770,8486322008206566809616),(772,10200997911),(777,213856219643910),(778,131955220553809),(779,216055242899462),(780,1013420430030217361),(781,213308745809960),(782,222652312666118),(783,224851335921670),(784,224853617901608),(786,3449143),(788,3514655),(789,3547451),(790,1053968769527603264),(794,106114483224721),(795,9298275989428407902297),(796,216057524879400),(797,1288055334098911249),(801,123709823328401),(809,220455571390504),(811,7504798598752546588746912274677800),(814,3186983),(816,162179173138438),(817,3186987),(818,32038452888361113923944458),(827,139104932790485),(829,3186995),(832,3350835),(833,3219787),(836,3547447),(843,13208332681418425950255),(844,1441220604597829680),(849,3547457),(851,3099395317538511470598),(852,3285329),(853,3318099),(854,222656742391880),(855,224306009833544),(856,1288077325875019802),(862,1892398),(864,3481935),(865,3514703),(870,1824024375511933004),(871,10551929466764516515865),(872,3449175),(873,3514711),(874,1139534415279661201),(875,9298280541413661106343),(876,4575211411229903487004),(880,1925166),(884,12322888959833724805134),(885,68727597858924),(889,972895727079022663),(890,3449191),(891,3481959),(895,3416427),(899,492749472607348385689250130003689879191592),(900,896344759624742151614636867626),(902,1666400589724663858),(903,8486497688185728516296),(906,12322934001327489499150),(908,8855473083357954695207),(910,3449203),(922,544971292731113504),(924,1135043459364593742),(925,1085491220019650705),(928,508960090381549647),(932,123708816728209),(955,68723839205408),(975,819750799357165583),(977,1504246261309030414),(980,68727597629496),(981,1288061931168702486),(988,123624987840968476690931730),(1015,132504104444057),(1028,1504253408134668358),(1052,100949475365906288218857546),(1055,563012083009781840),(1059,9150621011627119288416),(1060,12322888959833657655343),(1064,119311441690777),(1067,544999334170386520),(1070,11806425149669892284448),(1071,1288059731944095769),(1073,14020088509751603503133),(1076,8389599324),(1079,9150548933144977547322),(1080,3547423),(1081,11142297321521979711530),(1082,100617059221639),(1083,13577348635934797389872),(1084,563012080190742560),(1085,19646963250823611354791942),(1086,12282380311),(1090,123158188392481),(1091,11437526296992653131814),(1094,136904768675993),(1095,136904768757913),(1097,3514721),(1099,1139543211977146528),(1101,3416379),(1103,11142342363015744405542),(1105,3099395317540793450536),(1106,1139547610023583904),(1107,1139534414675706009),(1108,139103322218696),(1110,3481903),(1112,2547999),(1114,12953321521),(1115,62126769430560),(1117,3547439),(1119,136905573982361),(1120,9150593972441799458873),(1121,1053968771675086944),(1124,213310893555784),(1128,1139547611097473240),(1141,13208413754460270542886),(1145,1288131758478589974),(1151,126456051392551),(1153,213858971246598),(1154,1318502717786347765770225310580742),(1155,1918659564040838266886),(1156,32340684347767820887670790),(1158,11142315338119445266446),(1159,13872496542763753201720),(1160,9150639008432972570679),(1163,1396148323836420118),(1164,1288142746280001558),(1166,9150639005139001606187),(1167,85772108693537),(1168,9150269686871960772624),(1171,3481963),(1179,123705595469969),(1180,1711436585461702748),(1181,10551929466763308433433),(1184,8486470663288824971398),(1185,136904768757964),(1186,111225787599529898595065903),(1187,118211594215559),(1190,123709622509772),(1191,1504315530608721934),(1192,136904298930380),(1195,1914056233065988110),(1200,14564352146),(1201,123709555318944),(1202,891425033308082321392344514600),(1207,1139547061006074073),(1211,12323073621713641726031),(1212,1288072926284922897),(1216,1441220604597829664),(1218,13356005721448725102666),(1219,123709622419609),(1220,106114751733806),(1222,106114214789265),(1227,1504246261309030447),(1228,68727262290027),(1229,1139534414675976345),(1232,8486475169637500305608),(1234,8855486620552029077654),(1235,111225344855148633803726895),(1236,136905574064343),(1238,1288061931168702478),(1241,13208413754460270772294),(1242,14161469587),(1243,136904701575337),(1247,891425031574052344718489616454),(1249,1396163716999209010),(1254,28110587807869520008265734),(1255,11142090152090762821673),(1258,517507299247044817684809220232),(1260,203426093613138),(1266,203421664575586),(1268,132506251927705),(1269,16711876725),(1274,37480832969660159670714408),(1275,118761685942470),(1276,972895730301067417),(1278,1135044011403034791),(1281,132504104468625),(1283,1117021358502240355),(1284,76473192009122789901680778),(1285,842273197286178962),(1289,14430118089),(1290,127008090284233),(1291,307042983687456023622700843014),(1295,1121523315238314134),(1296,10201727009),(1297,1080966172666945587),(1300,968382781602865235),(1302,136905372663977),(1304,1062978719843696715),(1305,12483526683),(1307,112443752373287389384835154),(1308,136904768684149),(1312,16980123816),(1314,7084369463005371957271),(1315,1288077325875019790),(1317,130306356682952),(1322,1139547610023592096),(1326,138555177107636),(1327,123708011577489),(1328,9150512907648506642489),(1330,3506368),(1331,1116992771535577142),(1332,224854087524358),(1333,11806479223652350337056),(1334,1747432393037717551),(1335,123709890822301),(1337,1819489987075645487),(1338,102816485294234),(1339,1013430876330262673),(1342,12953387165),(1344,195614173428622344027323498511),(1345,12953542824),(1347,15975704552955713871886),(1348,1288072927291588630),(1353,1396148323836420134),(1355,4362469408),(1358,8855274904080005603375),(1359,1135030261869674529),(1360,6752269527285920596103),(1361,1053947876390813729),(1362,94912114086817258168262703),(1363,8486511180284925698087),(1368,139103321661585),(1369,12483748006),(1374,113259361722383),(1377,15090724712026558668814),(1378,1540279456911474743),(1379,1612347497450889254),(1380,10201341985),(1381,927843788289327131),(1382,1080966175620202523),(1385,927847080649941007),(1386,164378196393990),(1387,17531121683048928624328710),(1388,127558852591782),(1392,1837521980254511180),(1393,968374537145409671),(1394,138553498763357),(1396,9298172441827256565916),(1398,106115422888111),(1408,75264118786712700137881800),(1409,1080949679992610849),(1410,13355929156955920621615),(1412,3408064),(1413,12886179873),(1415,106114617516192),(1417,1080981022584717456),(1419,8597218685024632193230),(1420,16443400338),(1423,1085491219280551951),(1429,106114952986769),(1431,1013428127618662560),(1432,927841582420713487),(1434,106114214731921),(1435,1441220604597764128),(1436,1139534414742790297),(1439,1504245711217672239),(1440,9298194954321929101383),(1443,9298276032309361516649),(1447,62871263855890825760309384),(1453,1612416766884765734),(1454,118209782366361),(1455,9150620988537844391975),(1456,4612194984015663063088),(1457,842273747646120104),(1458,138554908500148),(1459,1135039055613829232),(1464,224852074258438),(1468,842273747176317063),(1473,16322417233370934451429382),(1474,118209782366355),(1479,1013428676367556761),(1480,62476251402708055010567876863376916520),(1481,123708011577497),(1485,1396163716999208998),(1488,1008919572671488015),(1491,222654258888719),(1493,1013431426757140633),(1494,1035911484024561697),(1495,1121520015696437393),(1496,1824026575072108616),(1499,1837537373954220104),(1508,136905574064281),(1511,6510092344),(1512,1013428677307007121),(1515,106114953052317),(1516,106114617417881),(1517,792729753094307879),(1519,1013428677642551441),(1520,213858702778378),(1523,891425031574052344718489354278),(1524,767614100285683728870908674075),(1526,2176950012070290743302),(1527,2176963526717933445159),(1528,9187491980133442781341),(1529,1121520016233332893),(1531,1013430876330533009),(1535,8855491110951476633678),(1538,1010267275345448851108805279782),(1539,7261399777570449922909246547361830),(1540,2398310943704054120463),(1543,12282282007),(1547,9150404801458388541468),(1554,14362787863),(1555,108202661326189092844003375),(1559,11142045110595588571147),(1577,1288129554824822810),(1596,1121528812796190873),(1600,837755299107913761),(1601,13208350699117684908079),(1614,132504104411281),(1616,927843781712404495),(1634,13824811023),(1641,9298086840441269624910),(1646,106114214764689),(1651,11142914397690499817510),(1652,9298240005716868702286),(1659,76171181775491893016797263),(1663,15053052124237174284313),(1665,69521020050158875686846614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b84029cabd0b09 0x4d4032815b00a2 0x64c027841d00ae 0x2032027c8510942) (w 0x83c0a98893067e 0x164425f84a108ea 0x2d3a028c85100ca 0xc7c0d8805104ea)) (q (w 0x19402789d50636 0x39c090812510a2 0x140888193022a 0xce2027c0210036) (w 0x15e099805183da 0x14088819300a1 0x64c0998a7d0036 0x13c00d80050222))) (q (q (w 0x54c361894e80b3 0x25c10a805b070e 0x15f410787a5157a 0xeac45d8ce680b7) (w 0x1eec02d880f037a 0x64c00d87a50a06 0x64c587830d063e 0x14088804f0042)) (q (w 0x5740af8a7d0036 0x44453e8b3500b2 0x1e92010c01b000a 0x56402b405380a6) (w 0x13c010819314fa 0x1fbc00d80050222 0x8600d80050222 0x9ec13785b305d9)))) (q (q (q (w 0x15e0788542809f 0x1663e884d70f25 0x2cda02dc2b90859 0xf9a032c981048a) (w 0x1bcc2d7406b8dee 0x7240f7408f8a2e 0x117a04ac5230b8a 0x9244fa4097939a)) (q (w 0xfaa052c21f049e 0xdcc34d83b10162 0x21c0408612814f 0x21e19580a68103) (w 0x14bc28b836b04e5 0x3c60358518819b 0x44615f88b102d5 0x4564cb86c314c9))) (q (q (w 0x18a4090c22f1359 0x1f5c0a9809d09f2 0x2763f48b030f32 0x4962c483c5085d) (w 0xb0c2b981c10c39 0x13ca099c0fd1386 0xf9c456890d1812 0x536285882a8297)) (q (w 0x2b202bc1bd00ad 0x101c05480af006e 0x28c5d584ac806f 0x53c51940a3832a) (w 0x2600480208153 0x13e2010c3e11109 0x90454b40ad8276 0x1d942cd8756815f))))) (q (q (q (q (w 0x18a40b6863b0f3e 0xb0a0adc7a502a6 0x159c417415d851e 0x1ae0358ac682bf) (w 0x11643dc880915c1 0xe944e6416181ee 0x4940aa417186d2 0x1f2c3678770824b)) (q (w 0x1e1402a86ce8327 0x2b3404e40558ffa 0x6861c584b6813b 0xbea0d2c287036d) (w 0x1e020ebc2f90096 0x61c0bf881d126e 0x7b63f48b03070a 0x1f220f7c0470cc9))) (q (q (w 0xa242ec420f830e 0xd2c17e8152842b 0x94651187c28443 0xa3416f80ed0221) (w 0x1d7c66e8a7c8223 0xf2c1d0849284b3 0x9de0a986c307ba 0x1e8a15fc4190525)) (q (w 0x1a6c1bf42fb8c2a 0x40630b810085fb 0x1eea17fc0ed026d 0x1f6a0b1c01b02c6) (w 0x29f2113c7d9044e 0xc6e490849f0bde 0x1142194c2df0975 0x175c3ab433f8392)))) (q (q (q (w 0x5f4076831b061a 0x1de40b9801b0f76 0x2b24406833f123e 0xc6e5d381a882fb) (w 0xdd219fca1314dd 0x5f40c683438942 0x32842c2418d82e6 0x28cc35e836b8766)) (q (w 0x2f443878b8f1506 0x141c28182eb01ce 0x634175c6190942 0x6c3dd817302fa) (w 0x6360be818d126e 0x424004c0090015 0xe165f0858486eb 0x29f41c8c1731319))) (q (q (w 0xe461c881b0872b 0x1646408a330a41 0x634185801b0f76 0x5f21c8c391072a) (w 0x5ec3cc4399993a 0x22fc248439b903a 0xe4418e82b1153e 0x6341cc839b02fa)) (q (w 0x1eec02c839502f6 0xc240c683950036 0x240c1c240598722 0x7dc0da81bb0c36) (w 0x22ec11b823903fa 0x16408941fd8756 0xd40d84113831a 0x41400440358212)))))) (q (q (q (q (q (w 0x63402c825702fa 0x12941bc84708013 0x414028803c820b 0x2402c817d02e6) (w 0x5f40b980090256 0x2418f80348013 0x5f40b982570226 0x1daa004c18d00b2)) (q (w 0x7c201ac821030a 0x7e0988471003e 0x5cc25385e506ea 0x95c0be800901ba) (w 0xa9a01ec18d00b2 0xb5414080518b7e 0x3763e881fd0776 0x16412b811317ad))) (q (q (w 0x1dc06e4105831a 0x8cc3ab40778ec2 0x3760c2816702ca 0x7f45f782d500a1) (w 0x8dc11c83bb0eae 0x3740c283ab1176 0xce42e1824100ee 0x5cc1868b0f0f4a)) (q (w 0xf406b801b0f76 0x240c6805904ae 0xc8c12b4009820a 0x63402c8009006a) (w 0xd627088188013 0x140a01ec20f0fa1 0x1482028c94d067e 0x5e43c440598312)))) (q (q (q (w 0x35e00484cc80ef 0x1f8206ec23f0f49 0x10cc3f541058012 0x44e1b1846e8213) (w 0x2c2a095cab10605 0x141c4b180510012 0x240b980950942 0x1652004c10501ae)) (q (w 0x14459740958306 0x7dc15a82f880a3 0x14f4040861b052e 0x22ec19682d705a2) (w 0x35e45a84f68103 0x110a082c08514d1 0x154a098c0110026 0x273a0b3c04b009a))) (q (q (w 0x82c3d2417d83c2 0x1d7c03c87f0830b 0x1cc41da881680f3 0x1141d28096831b) (w 0xd9436983690026 0x54c2c4840b02aa 0x10ba04bc413101a 0x114009836502e2)) (q (w 0x1b4c22f840b02aa 0x1a6c198401382a6 0x1f843dd8373041a 0x1fcc0098460808b) (w 0x4e0a985710da6 0x4c3fa81251031 0x5b402682208027 0xf7c077808b00fe))))) (q (q (q (q (w 0x21c436886c11012 0xf9c1b2842f01f6 0xd2c2b883ab0776 0x8e0118ab28117) (w 0x245a092c6610389 0x4fc2c24171848a 0x71432f861700fe 0xa3448b82c305ba)) (q (w 0x1ffa0e2c3ab0d12 0x20241e441f18bb6 0x7f620f83e30696 0x1eda0b8c171152d) (w 0x2092105c0fd0116 0x1a9a107c7f509b6 0x118c1c586e9010a 0x20e41f181fd1012))) (q (q (w 0x10ba0fec41f0696 0x82c107422187de 0x164c3af40138026 0x1aec1c7420b902e) (w 0x83e026861f073e 0x226c1b9869b00c9 0x8ce43c806587ae 0x2c3c1908bd704ad)) (q (w 0x8de0b9839302e6 0x165211fcc250815 0x916199833104be 0x8d611d82350471) (w 0xfca12bc02f1021 0xdfc3dd428188ea 0xac65588608854f 0x1de215ac7c50b42)))) (q (q (q (w 0x1f84585817f13d2 0x30a18fc4cd063b 0x30e07a843f13d2 0xeac35184a91025) (w 0xc86558875e81eb 0x174207ac57701e9 0x12a219fc25f07ea 0x29da1b4c3ab0d46)) (q (w 0x3d21bac4d90332 0x24dc3bc4379899a 0x3d40bf8b0b047a 0xcda1bcc7e106f2) (w 0x4ba19bc3dd098a 0xcdc17086210912 0x81e56a8206870b 0x10bc43886c30501))) (q (q (w 0x30ba140c3ab02a6 0x96c540438f838e 0xe4654b815504aa 0x1d421c9c3470229) (w 0x2ac43ac43959562 0xa061f282808733 0x138c3578487025d 0x7ec17c412f866e)) (q (w 0xe7e07c816e8737 0x4160aa81050815 0x41407c80f30c3d 0xbd617a82c2820b) (w 0x1f5a1d9cb1f0251 0x72455e43b5916e 0x54c314816f0246 0xa8405c85668247))))))) (q (q (q (q (q (q (w 0x78409d811d0f56 0x18a41f58a97182e 0xefe1d5862b02a6 0x5cc0518a770805) (w 0x21d44da8388878b 0x11b440881eb0f4a 0x18a447980e71466 0xa21e5c1530f9e)) (q (w 0x205440687a5021e 0x21d468143d19232 0x2034238846d007e 0x25844a382cc87bb) (w 0xf74406803f000e 0x54c31483d101ce 0x203c04587f0807f 0x20341bc87ff03e2))) (q (q (w 0x6bc3dd8379007e 0x1e920d7c579007f 0x2d40c741f197b6 0xaac1f782e30b6a) (w 0xe94409880f0962 0x1ffc162847f042e 0x1ca436f802906ba 0x1a6c40a82a706e6)) (q (w 0xfc406837906e6 0x5b201fc1af0bce 0x75419a40b580fe 0xcd41738270831f) (w 0x26043bb8a6b06c2 0x207c41081af8b66 0xb9c26281d4842f 0x260453584b9066a)))) (q (q (q (w 0x1a6c40b85b30eee 0x152440a83730e6e 0xdcc34d8737042e 0x7562c58549007e) (w 0x121c246848f04f5 0xdcc42b87290e6e 0x1f6c3e985290b66 0xfa210bc7d90fae)) (q (w 0x8cc3dd427186f2 0x205c13882339026 0x15240ea8379042e 0x2d743ff4271807e) (w 0x2e443bd827f054f 0x10f417182e90292 0x1ef4394862b04b6 0xeac3bb886907d6))) (q (q (w 0x14a4375821906e6 0x208422e85b310ae 0x1f4440f8819103a 0xde42a481d504e2) (w 0x67c1fb41d5807e 0x2a5c26984930ab6 0x1a043548bb1025e 0xa4a0cfc67d0cfe)) (q (w 0x16ac060819f06fe 0x1bd438e8a6b019a 0x162c35188930e52 0x54c23d83730776) (w 0xab410b83ab0b66 0x1f643ea87db0fa6 0x85e01f8816833f 0x8660fd855d0a9d))))) (q (q (q (q (w 0x4f414381b70295 0x24740f584d1027e 0x63a0a5c82d0f4a 0x1cdc26282e305ce) (w 0xdcc3bb84b907d6 0x1e945f681ea831f 0xcd410f818f0af6 0xfac39b82e305ce)) (q (w 0xa400683730eee 0x33445141eb8b16 0xb9c2cb82af0f7e 0x131426082db05c6) (w 0x63c39487370dea 0xdcc1dd84b907d6 0x20542d981eb0b66 0x7540cf858b042e))) (q (q (w 0x173a0c7c379007e 0x7ae23a82ed13f2 0x24c01881070055 0x136c17487fd0f0a) (w 0x20d401481eb04de 0x39c514402b968e 0xdbc2d784b1009e 0xac3e3828d05b6)) (q (w 0x26cc3b581b3068e 0x142c5a3833f0bea 0x20a441a882f1066 0x1c7437a83730e52) (w 0x2645db402b8776 0x20c449c85510ab2 0x1cdc3858827105a 0x13d4415403186e6)))) (q (q (q (w 0x228c28580cc809f 0x87c02781a7104a 0x12e419a84c50982 0x78401885b314d6) (w 0x1bd401587771302 0xeec34d87290e6e 0xde40cf818f06e6 0x228a015c1d5007e)) (q (w 0x7842a680318872 0x21a453580cd0b2e 0x1cdc37a86ff07d6 0x1ddc23d869b0e52) (w 0x16cc1b983bb1612 0x206c40f88191042 0xfc0ea802b1186 0x87c2a7402b86f2))) (q (q (w 0x27a43be403f83f6 0x1c40b6404f8f2a 0x3ac07485090c3a 0x6a430d82610986) (w 0x24e304891680e3 0x1c1a046cca10119 0x1e5c3ca850b03fe 0x3ae148856681d3)) (q (w 0x90c07481210159 0x18a42c5857b0f4a 0xb9c1718a9702a6 0x93420640e987d6) (w 0x136439d857b0f4a 0xfac54b82e901d2 0xde458486ff0f9e 0x3a62ba88150056)))))) (q (q (q (q (q (w 0x4ec08e829102bd 0xb9c3c289e90f3a 0x18ac1f582e305d2 0x15d407487db0756) (w 0x1592074c8150056 0x26b2090c435032a 0x54c31480ad03de 0x14142ab82d282bf)) (q (w 0x136436a819912de 0x9543a7815f050a 0x1df4294825f049e 0xb8c1b9870b0f02) (w 0xe520afc2e705d2 0x81a0c7c79904be 0x86c023800f0522 0x1eac4d6811d045e))) (q (q (w 0x18ac0a98629015a 0x4840c740ad8756 0xfac54b815f015a 0xde407488150a92) (w 0x70a090c7cf0056 0x93c31c89b30032 0x1df428585f5007e 0x2b20afc77f0f02)) (q (w 0x63c09d811d01d6 0xb9c17183ab0c56 0x25ba075ca9707d6 0x2ce428184ab1496) (w 0x3ac26c819507e2 0xb8c17482e702be 0x4841f58a9706fe 0x3a440a802b0f9e)))) (q (q (q (w 0xeec37a83730d36 0x3ae1bc8b090dfe 0x1e143b589370f21 0x2a5c174825f015a) (w 0x2054015854907d6 0x3a407588330fb6 0xb9c12a8b82815b 0x2a5c1bf88b705c6)) (q (w 0x17d44d9801907d6 0x20cc056882f0a16 0x1a6c37a80eb1052 0x20541bc83730776) (w 0x6bc40a40ad81d2 0x2b41b9869b0e6e 0x1c2074c5490b16 0xbc2038c1e105c2))) (q (q (w 0x1e6c159813b00c2 0x1c43c189e9077e 0x1bfc01f814b0456 0x784314869b0c56) (w 0x142c1d58b0907d6 0x20b43bb815306e6 0xac1bc88270fb2 0x186074858b015a)) (q (w 0x19f419a855d0ca5 0xfac16d82e70526 0x1c7453585ab0182 0xeec23d869b0e6e) (w 0x16cc3ea82ad06e6 0x1404293850c80e3 0x1d408040c18b4a 0x1e343a8813f0dd2))))) (q (q (q (q (w 0x26b40b680b7009e 0x18a41bc83b302aa 0x10141ed81530d86 0x12843ff4075882a) (w 0x3044f4807481d7 0x12fc19a85570ef2 0x1cdc12082db05d2 0x1ddc1f588690e52)) (q (w 0x18403885b306e6 0x2b41bc802b01d2 0xd1c21184ca8057 0x1ffc08589f908da) (w 0x157c2b081a90d9a 0x29ac050802d05ce 0x1bd438e827b0dd6 0x14a423a869b0e52))) (q (q (w 0x1f5c42b83730776 0xa9a016c5b30fa6 0x524139827f0d9a 0x209443c858f0352) (w 0x2e441534061843e 0xaac0a4843d04fe 0x1eec030856310f2 0x7841d5862b0e52)) (q (w 0xea41f582e305b6 0x1cdc19a821f10d2 0x1ddc40a85b306e6 0x11ec066803080c3) (w 0x1842ac88250a16 0xcd41d4821f0ef2 0x1bd40f082e305d2 0xfac43487290e6e)))) (q (q (q (w 0x16cc1b983bb0eee 0xde40158815005a 0x159a015c7e1015a 0x102c24c80b9050e) (w 0xc60278818805b 0x1fc12d82551209 0xac43b3404f952e 0xf4a030c7c3103a)) (q (w 0x29cc54b40719562 0xdcc34d8a6b174e 0x1ba410783ce80eb 0x133401540ad81f6) (w 0x1e5449b8bac8183 0xac060817901b2 0x11e424740d986f2 0x16cc42b890f0906))) (q (q (w 0x1de44098ab1102e 0x1ffc06c831d047a 0xdcc39b872902fe 0xac06088150012) (w 0x1dc455887da8057 0xac3f040c18eae 0x1b6c13b84ce8057 0xe44082843d02d2)) (q (w 0x1eec09f842f0926 0x96c13140a98152 0x2141cf40d985ae 0xa1c13b89f4810b) (w 0x18ac0448495160a 0x2a5c01f81290756 0x204428583eb0552 0x1fc43e7858b0aea)))))))) (q (q (q (q (q (q (q (w 0x3a640783bb0dea 0x129c006841b08e1 0xe143bc8101111a 0x90c09f813d01ce) (w 0x15ec3d280c9026e 0x1b7c3f882b308a6 0x1f3c4c0877703c2 0x172a006c3730d36)) (q (w 0x22c1e4847509de 0x1cdc2a4800d0ffe 0xcdc0a986d30d86 0x1fc440783730dbe) (w 0x12540d2890c801b 0x1e940d0813d0112 0x15ec2858219005a 0x26040f0800d1022))) (q (q (w 0x18ac37f80e90eee 0xeac584869b1176 0x203c3e7802b06e6 0x27da006c7f101ea) (w 0xb61b383630cee 0x1b62074c8b70dc1 0x28e2016c817005a 0x20fc4cc811d8a4e)) (q (w 0xf2c0a7802c8243 0x7f2016c02b021e 0x48401687ff08fa 0x3a4408850b0a9a) (w 0x1b4c37f88b70f4a 0x1b7c23a843d0d86 0x10bc24981531612 0x18543f8881306e6)))) (q (q (q (w 0x3401580f5101e 0x2a40b6400d901a 0x1eec4098085009e 0x18a411986150fe2) (w 0x15d43e7802d82a6 0x112027c549001a 0x11621185dd094e 0x1143ff84290265)) (q (w 0xfc01d85af0b62 0x2a5c146850b0342 0x203c3f887bb1022 0xeec38e86250f9e) (w 0xee0158b090dfe 0x3f419e852b011d 0x10f42a680e7184a 0xe44076850b08ea))) (q (q (w 0xb42178493051a 0x18543f887bb1026 0x1bfc01d87cf101e 0xeec58486f50e3a) (w 0x3407a802b0b9a 0x14fa006c80d009e 0x2b84045402d8946 0x1bf44b282cc8077)) (q (w 0x18a40aa84e901ce 0xfe1dd86f502a6 0x26842f0842313b1 0x1de402f8092808b) (w 0x13e1dd86250942 0x140c27f85ed11e5 0x22e50a88a900bf 0x18a4045804f0f9d))))) (q (q (q (q (w 0x111426f408f82a6 0x11b4281896300a2 0x23ca028c0e70bda 0x1de2049c05101ca) (w 0x11d4250804f044e 0x23c0a986290126 0x23e1d78496809f 0x1ffc07e89190f4a)) (q (w 0x54c314804f0153 0x492027c01b0f76 0x22c04940e583ba 0x54c31480a9093e) (w 0x23ca027c5c9009e 0x125c04d808b84b2 0x92049c1530c52 0x29a405a40a9894e))) (q (q (w 0x205440b812f020a 0x54c31483730dbe 0x108c4f585ac816b 0x1c7400d80a908da) (w 0x3f43ff80e70776 0x24e3e7828d0126 0x1fc409e80110389 0x102c48c82c3102a)) (q (w 0x18940a9862902aa 0xd62054c28d0776 0x12f41d340e9833a 0x1abc1aa84870b6a) (w 0x9dc53486b50dfa 0x3a43d280890192 0x138c05a82810ebe 0x205440687f1004a)))) (q (q (q (w 0x2a407e80f90ffe 0x1b7c02785130036 0x1f3c04983730e52 0x394161404f8b92) (w 0x24e1468917027a 0x632027c583009d 0x1de416f89170d12 0xa341db87910146)) (q (w 0xc8c51940a981fa 0x266c3bc8111016b 0x2a640a880d0152 0x14602884a10c11) (w 0x1f3c072c163009d 0x13a07ac7a501d3 0x43e07a8105846e 0x28cc1d780a31441))) (q (q (w 0x1eec08780f50a42 0x3d63e7801b009e 0x28843af80a300d9 0x43e1ff8a3280db) (w 0xd3456283a11399 0x1b4c1c187410692 0x1632088c04d02a6 0x5042f0828f0b62)) (q (w 0x11d41728455069a 0x1c540268111132e 0x5ec1b581530d86 0x1f5c65087d107c6) (w 0x1eec07e80e50f96 0x13c00487ff0036 0x4143d240e581ea 0x29f43c640e581ca)))))) (q (q (q (q (q (w 0x11d428383db0f46 0xce400c82670b12 0x4ec09f85df0126 0x1484361862502ca) (w 0x3f40b981530776 0x1eec3d280090ffe 0x3d402785130036 0x1e2207ac0e901ca)) (q (w 0x4160b9817706ae 0x414088c3af0ead 0x39407487a501ea 0x1bbc24e404f809e) (w 0x4f453481f70c3a 0x148424a81d705f2 0x18ac1dd871d051a 0x3f41b781bb0756))) (q (q (w 0xeec31285df051a 0x6c3dd80090ffe 0x13e2bb804e81cb 0x1eec07281bd0bbd) (w 0x39600d80090ffe 0xa342cd88ff17d1 0x189445d85c901d3 0x13c00d83bb0756)) (q (w 0x3d63d2881103fe 0x10aa00fc01f1119 0x4862d785ab0876 0xdcc39b8bb70849) (w 0x554039808a824b 0x2640928a6901f2 0x203c40988170ab2 0xdcc385880d1022)))) (q (q (q (w 0x13c2e481530c52 0x482039c5c90a42 0x142c10180030d96 0xeec38e828d0aaa) (w 0x3cc0a986290d62 0x2d4407840b01f2 0x204402785c900e6 0x1cc11b80f480e7)) (q (w 0x67406b40738b02 0xb0c3af8169004a 0x203c40988ff0086 0xeec31287a50036) (w 0x1484045c28d009e 0x1234110407380e6 0x1ce03985c8816b 0x35e0de82f50a65))) (q (q (w 0x3a207ac57b00e5 0xeec31281ff0036 0x1e9402783ab1176 0x15d440880f50b92) (w 0x10e41b2407380e6 0x1ce03987ce81d3 0x3f407c80f3058d 0x49627d821481eb)) (q (w 0x55416180830be1 0x242209dc3bb0c4a 0xa3c141812506a2 0x17e416185eb0a5a) (w 0x1f543d987d3037a 0x4961dd86f50c4a 0x12c10d861d064d 0x3e40b4853309ee))))) (q (q (q (q (w 0x129c00f413d81e6 0x13438a401f8be6 0x322026c07f02da 0x2ba203fc7a5027a) (w 0x151c250812d825a 0x17b43ff899b0146 0x1cc07380fd0c12 0x52e00d87b30293)) (q (w 0x1f6443783290ee1 0x23cc1ff80670146 0x1ecc3e980730296 0x13c00d81530c52) (w 0x15242c0807e8297 0x6c3d9804f0fa6 0x25e408887a480ff 0x52c3e5807f026e))) (q (q (w 0x1f5c03981530c52 0x6c0a487ba80ff 0x1cc0338a328223 0x2a20a5c1110816) (w 0x102a054c07309da 0x52c3ff80a9021e 0x1eec088807f00e6 0x121419440a98036)) (q (w 0x204c40788150ef2 0x2c3c5208050821f 0x22c06a41118bda 0x3f43ff81110f4a) (w 0x1eec054807f00e6 0x23c04541118036 0x1cc00d840b0f76 0x15d403f80a90222)))) (q (q (q (w 0x22e1cb87f080ff 0x1e9429083af02ca 0x1b0c34487cf01ca 0x1cc2bf81530756) (w 0x1fc3dd8009009e 0x1d5a03fc5750036 0xe43ab408f820a 0x1ffa054c7d30f96)) (q (w 0x28c03380e5821e 0x1cc00d87bb07fe 0x3f40754067809e 0x52420540a38c12) (w 0x19c519801b0f76 0x1e444c3844a81d7 0xe0c1a383d9075a 0x101c5e88bf708ea))) (q (q (w 0x28cc2c2806f02e6 0x243ff87bb01fa 0x3ac03680730036 0x392033c07300ce) (w 0x66c0e489370356 0x13c039801b0f76 0x3f41a187fe80db 0x66c00d87bb0c12)) (q (w 0x19c036849700e6 0x23c05487a481cb 0x243ff804f0fae 0x2af406b880e811f) (w 0xeac34487a500a6 0x14c5ec8a2080a7 0x1ffc07e806d011e 0x6c3dd80e50012))))))) (q (q (q (q (q (q (w 0x1ffa027c067009e 0x102c30480fd05d6 0x1eec0278a3300e6 0x290426f40538036) (w 0x141c4b18b0f1626 0x18a4051815b00be 0x1cc00d81530816 0x13c519806700fe)) (q (w 0x14e00d87bb00a6 0x1eec03985ed0815 0x28cc00d805300db 0x95c6504053809e) (w 0x3f42c283af0f4a 0x1eec0048a330ffe 0x1fe03f80730036 0x1fa047c3af0f49))) (q (q (w 0x1e4029804f00ce 0x1ffc3dd80fd0b0a 0x13c51980530012 0x280a027c01b00ce) (w 0x2af409440538336 0x15e4510849680cf 0x1eec4f4860900a6 0x14e02780730036)) (q (w 0x18a402f88970259 0x54c07380a30c12 0x13c0298a330816 0x17e00d87bb00e6) (w 0x3f42c28a0300cd 0x17c00487ff0f76 0x28cc027801b0af2 0x5cc036404f80a6)))) (q (q (q (w 0x6c0298a33009e 0x14e1448696809f 0x17e3fa83cd0ff5 0x18da029c0531609) (w 0x1ea033c42f0992 0x1b63e58757153a 0x1e92039c5571461 0x84c3d2407983a6)) (q (w 0x1fe13287a480f7 0x1e92051c22b1411 0x2b8c3d240918122 0x35e57687a48153) (w 0x122a072c22b0771 0x7c3d240eb8456 0x41608c87a4803f 0x1ffa087c2370f49))) (q (q (w 0xa2c04041118012 0x15940c085028103 0x13c015411982e6 0x1f6c2d984fc825b) (w 0x52e02787e08293 0x17942f084e5162d 0x56e027800c829f 0x11d40b0814f0ffd)) (q (w 0x6f426d841f0586 0x1fa43ee80c5051a 0x13c3e487e50fc6 0xeac34483730dbe) (w 0xeec38e81530d86 0x53a0afc8b7018b 0x3fc3094161894e 0x5843ff828b02c7))))) (q (q (q (q (w 0xa5c14e82d90f02 0x1fe41288a930586 0x57c41287d70e32 0x1a2445d82b3018a) (w 0x15fc1dd871d0756 0x195a062c12d0dc2 0x2ca0afc2f903ee 0x1f8c3f487dd15a6)) (q (w 0x54c361804f0fca 0x269c03988388167 0x186a039c7d10f96 0xa2c0fb82c302c6) (w 0xb5c1688073051a 0x21cc02381f50236 0x93c28781bd09ee 0xb5c168815e80e7))) (q (q (w 0x1cc3e9828d0236 0x179c09685cd0a92 0x20454940738222 0x1f5c040c7190ff2) (w 0x1a6c15980b300e6 0x1a2445d83730e16 0x54c36183ab0c56 0x44437083bb0e3a)) (q (w 0x1712039c57f018a 0x12cc4a884030e92 0x168c06040b38232 0x46602787c90baa) (w 0x10c16182b10eb1 0x1a243f287e9037a 0x168c030415f8756 0x57c45b87190586)))) (q (q (q (w 0xacc0278119051a 0x1a2403984ed0bce 0x1f2208cc6e10756 0x53a0afc04f076a) (w 0xe64522414f893e 0xb0c0a787ff0072 0x1f943f487dd037a 0x1c741d586890566)) (q (w 0x72a01cc28d0776 0x229452a806d043a 0x4b437080730fa6 0x184a036c11902e6) (w 0x13dc14582c3001e 0x7dc32b861b037a 0xb5c16881d705f2 0xa34088824f0236))) (q (q (w 0x229401c8081029f 0x4640b9811100da 0x17342a482b3009e 0xdcc34d80730bce) (w 0x1c741d5862b0d12 0xe609686e10776 0x108c28d811d0b19 0x39c238846d068e)) (q (w 0x1bd41d586890586 0x21e440b406d8776 0x1ce01c814b1026 0x1332036c4a700d9) (w 0x3160628081809e 0x33a08cc1990355 0x19440b40cf86f6 0x1f3c0a580390a92)))))) (q (q (q (q (q (w 0x60c0d5875680cb 0xf1203bc17300ee 0x82a08ec17317e2 0x7b403b80590356) (w 0x4b40628039009e 0x19401cc1730296 0x75c309405980e6 0x1ce14580ff00cb)) (q (w 0x1f22062c2970586 0x16203bc04f00ee 0x1f2a01cc5750072 0xe202cc7d3184e) (w 0x1a6201cc04f06f2 0x1a8c344862b154a 0x3fc0dd82c282c3 0x59612782ee82c7))) (q (q (w 0x110201ec04f0079 0x1c7c482850b0432 0x240c09f809305a2 0x3f452386b11386) (w 0x1bfc1d5868910e2 0xeec38e828d07ae 0x1784253820c82d3 0x142c2d585b107d6)) (q (w 0x203c1dd871d051a 0x52c01c8811009e 0x440b4881082f7 0x5ec3ff8a470bbe) (w 0x1a6c0a5881301b2 0xeac344887106e6 0x1f3c09685cd0072 0x4cc09f852081b3)))) (q (q (q (w 0xa3408883ab0d12 0x16ac1eb86ff0432 0x1c7428585af0852 0x4ce088828d0776) (w 0x5a602784cd01b1 0xaa0a6c14d1049 0x5a4015c04f0166 0x2840a4417b81b2)) (q (w 0xacc03b804f0fb2 0x3640b483730e52 0x704483407782f6 0x110c28b842903be) (w 0x8640d085af0b76 0x1f9c31685fd09e2 0xacc3f287ed0fba 0xa341eb86ff0dea))) (q (q (w 0x1d92050c3bb0e3a 0x5cc55181830356 0x524099880e8293 0x13c08880a1102e) (w 0x5a40bd8473025a 0xe406c800900ee 0x2c12050c15f00ef 0x18b42ff82f70b1e)) (q (w 0xacc3f287e90fce 0x36445b882a81b3 0xf5c37f80770142 0xeac45d83bb0dea) (w 0x227a099c04f0072 0xbc099415f91fe 0x1f22050c0770142 0xeac45d804f01b2))))) (q (q (q (q (w 0xf5c37f83bb0dea 0x11ea06cc0770072 0x116c48485af0546 0x14b407f80f7113e) (w 0x1f5c09281bd0d2e 0x1f4c15685f90faa 0x1bd41d588bb0566 0x1dc01c83bb0e3a)) (q (w 0xb6c08d40f781b2 0xdcc34d882b029e 0x1c741d5862b0d12 0x36403b80390776) (w 0x28408880f70bce 0x28408880f7005e 0xf643e540a180ee 0xe1c1e383db00de))) (q (q (w 0x26144a28235068e 0x1f5c3ed81bd0d2e 0x1c2c3e982ad0faa 0x1bd41d588bb06e6) (w 0xe41eb86ff0776 0x3de05080d900ee 0x5840de80c50221 0xbc41788230266)) (q (w 0x36405080f7051a 0x22ec344862b00ee 0x13c1bc80390756 0x4fc008809280ef) (w 0x177c07e8a470d62 0x60c0d5876a8023 0x27a049c1730b8e 0x13c200406980d2)))) (q (q (q (w 0x7e41218872813f 0x142c1cd83808143 0xa3437a83ab0c56 0x32062c3bb0e3a) (w 0x52c03b804f0af2 0x3660948076801b 0x18b40ff81bd00a5 0x1bfc37a87e70fca)) (q (w 0x192029c3bb07ae 0x1cc3ff40658516 0xb0c3bf829700da 0x1a2445d81bd005e) (w 0xb6414683ab0c56 0x1ce2bb807680db 0xe040608253152d 0xab43e9809f05b2))) (q (q (w 0x162c01c804f0f92 0x342e685e700ee 0x4b41dd871d0dea 0x3641f58052813f) (w 0x27c2f38039009e 0x1c841cd865280a7 0x18b415284410552 0x18ac3f380270fca)) (q (w 0xeec38e86f50756 0x3de24f88d08183 0x3f400880c502e1 0xeac315868910e2) (w 0x1dc2c580f70ffe 0xa3402980c1001a 0x179c09685cd013e 0x208a006c04f0072))))))))) (q (q (q (q (q (q (q (q (w 0x304006806d09a2 0x13c04f828d00a6 0x4b42e685e70072 0xf4006c0770aee) (w 0xeac34489c28023 0x44146800d0222 0x3040628034807b 0x13c008828d007a)) (q (w 0x17342f380770b16 0x3401c8811025a 0x36039800d0056 0xfac16882d7180d) (w 0xab43e981bd0142 0x162c02787d50f92 0x1bd41d588bb00ee 0x1f9a008c0390776))) (q (q (w 0x582015c28d09a2 0xbc417882300da 0x173406c80110056 0x3402783ab025a) (w 0x15e402c40118072 0xeec37a8077055a 0x4408880d90072 0x6f40328296806b)) (q (w 0xbc417882302c2 0xd4146802b02c6 0x18ac06c80110222 0x13c1d588bb0d12) (w 0x360398039001a 0x26b43b640118f76 0x100c1ba85c48057 0x11ca017c173114e)))) (q (q (q (w 0x20401ac14b04d2 0x52c08e81ce8073 0x4b402780350072 0x157445140358af2) (w 0xf601a815a8073 0x2ffc37540538296 0x1bdc0ec87390ffa 0x26942f2405987ce)) (q (w 0x4b4008849f020a 0x2c5c2f2406580a6 0x127c47981c904fa 0x39c086803500a6) (w 0x441d5887100ca 0x16643ad4065825a 0x4640c4822480db 0x1ce096801100a6))) (q (q (w 0x1b0401a897700d9 0x1f3c03987e107ce 0x203c03287ff009e 0xef454b40659026) (w 0x272036c065009e 0x13c0368119116e 0x194096814b00a6 0x103a036c6bd00cb)) (q (w 0x46032801106d2 0x13c04e811904d5 0x1b409680110756 0x224015401180a6) (w 0x204008402b9276 0x41c03c82cc80cb 0x190c2278bde80db 0x6ac2e284b31792))))) (q (q (q (q (w 0x4b40b9804f00ca 0x258c1a240658022 0x2fcc2598b1306f6 0x13c44283030806) (w 0x440968173006a 0x196094801180ca 0x129c63c80eb0599 0x1abc07480ee80e7)) (q (w 0x1ba427483df15c2 0x1b4c09f80730ffe 0x9dc07388710d82 0xeac1f381530192) (w 0x2b4c3f28011026e 0x1f243ee87b50fc6 0xd4006804f007a 0x27a401a808c801b))) (q (q (w 0x2b2c06a403d8022 0x1de00889e9006a 0xf403b808903a1 0x344f483ab10e2) (w 0x36008812d00ca 0x2c0201ec0350fe1 0x127c00880350a7e 0x13c01e811507b6)) (q (w 0x48c0738471068e 0x14c24f8065006a 0x13c1364077825a 0x4642134081806a) (w 0x18a4015893b152e 0x2040c9803d14ca 0xae0278a650c52 0xd4032800d025a)))) (q (q (q (w 0x3603b87ff00a6 0xae09680350055 0x3400884b500a5 0xac3ff4035825a) (w 0x14c44786bd006a 0x4b4008800d0a76 0xc7402784cd001b 0x360068011009e)) (q (w 0x29ca008c2e30149 0x8a40a9402b8d5a 0x1e3422687fc806b 0x2d04221403d8fe6) (w 0x32027c829105e 0xc3c006405385e6 0x1f0c1bf883080cb 0x131a03bc3730d36))) (q (q (w 0x20620f83c71586 0x2d417184dd0ba1 0x13ec41a408d86e6 0x24442e9409d904e) (w 0x1f04416882f03e6 0x1f1a04fc3730e52 0x1c242a989b30102 0xdcc36f850b09f6)) (q (w 0x249c37b83ab10e2 0x1fd2040c0b507ce 0x204052c8290a8a 0x154c1e18ac28103) (w 0x20cc0a6812f0992 0x1b7c04087c30ff2 0x2061d5887106e6 0x176204ec09d1061)))))) (q (q (q (q (q (w 0x2b5a05ac8190bf6 0x5b40aa80b702ce 0x90410d80dd00de 0x26cc08181b30032) (w 0x1c2c28585290bea 0x1bdc1d5887106e6 0x204052805307ce 0x218c24380388033)) (q (w 0x138c1be81b90506 0x5341ce8b67066e 0x1f0c3fc88251066 0xdcc39b86df0032) (w 0xeec38e83e70dee 0x1741bf87c68033 0x2d440d4039834e 0x29614a800c80bb))) (q (q (w 0x3205ac3090019 0xc4400640c18626 0x356108800c818b 0x3206cc3050019) (w 0xc3400640e9828a 0x3be0a1800c81d7 0x3207bc3190019 0x14c10440ff860e)) (q (w 0x41602982928207 0x32083c0530409 0x1ec006410d830a 0x456185800c80f7) (w 0x32091c2990019 0xc5c00641258602 0x4be18a800c825b 0xada051c0a30019)))) (q (q (q (w 0x35c006413380a6 0x4fe5b1800c81af 0x5020a1cb790019 0x394006414180a6) (w 0x516505800c81cb 0x320a5c1570019 0x14c15f400d94ea 0x14e029813c829f)) (q (w 0x2e405d82af0b5d 0x1bc0f8413d81e6 0x21c407e8a470586 0x105c01141578d12) (w 0x58636b802282b7 0xabc3e38a670b51 0x5a6503882682c7 0xf8c20f808d1029))) (q (q (w 0xcc403b8c1714c2 0xeac35180f7101a 0x1943f083730dbe 0x23603284cd08e6) (w 0xe601c837f0f85 0x2040b8c0eb0f21 0xd2040c09d0dc2 0x24088847f184a)) (q (w 0x204404e808102f7 0xe2040c6e100ba 0x1f840c0c3ab0d46 0x1f840c3809f013a) (w 0x7d402e84730102 0x5c202ec08d0dc2 0x5ec40a86e10032 0x20543708811101a))))) (q (q (q (q (w 0x60440a401988e6 0x61c370809f0fc2 0x17440680190fc2 0x49c3f84019811a) (w 0x1abc5b886d880bb 0x10f42a6804506ce 0x21420f850b08ea 0x204c407881109b6)) (q (w 0xeac43887bb0fe2 0xf9c49383730dbe 0x1b842f383bb0e3a 0x10f42158a36808b) (w 0x107c285871f0d96 0x1345f0800309b6 0x1fc4409880f1022 0x1b7c1d588710f76))) (q (q (w 0x4f40a986c306e6 0x5b400783bb0e3a 0x1734229804502d6 0xeac43886e10bce) (w 0x204c0fe880e801f 0x4c23e84770fe2 0x1b0c369800f0ffe 0x11cc1b981530dbe)) (q (w 0x1be44df400f8032 0x41a009cbe101ea 0x26410d88c90cc6 0x13ec2ac8b610982) (w 0x204419b841f009a 0x21c43f88813101e 0xdcc38586df0756 0x6640b81530d86)))) (q (q (q (w 0x3e00784730dc2 0x2034007810f0999 0xdfc3f0400f8252 0x3c09483e8808b) (w 0x4b40d84081901a 0x11cc00c815b035a 0x4a400780810dc2 0x3c00d84cd101a)) (q (w 0x6601c83ec801f 0xe612280710661 0xdcc34d80650fc2 0x3c094881300e3) (w 0x1c403b87e08103 0x18a4012816e80e3 0x13ec408402582a6 0x1de409880f102e))) (q (q (w 0x236370808583ea 0x92040c0810252 0x17b416140999726 0x3fc012827f0b3e) (w 0x23c19c8b930366 0x23e1d5868901ba 0x1fc4c4800d0361 0x2d40d8407f811e)) (q (w 0x1bc06b8098811f 0x20403fc47300fe 0x1a6c01c4081801e 0x1c4007403986e6) (w 0x6404f40718102 0xdcc34d808100e2 0x6609488150dc2 0x190c14d81470225))))))) (q (q (q (q (q (q (w 0x1ed2038c4a10392 0x23a01cc7c30072 0x16841bf83ed171e 0x19402280388103) (w 0xad41b9869b001e 0x18a4007840b02da 0x11cc00c813502a6 0xdfc08a83ec8073)) (q (w 0x128403885a10102 0x5b43ff80e70c12 0x3c62987bb0816 0xdcc34d8019026a) (w 0x11cc37081530c52 0xba00cc1290072 0x97402e402f80ca 0x1bdc00c800902e6))) (q (q (w 0xe6370847307ce 0x3c07b812b0295 0x203a022c0390032 0x44404f81ed00b2) (w 0x205423986e1008a 0x6600c80390252 0x7d4032812900ed 0xe600786e100fe)) (q (w 0x39c30485ed003d 0x3c3dd840b047e 0x7e00c8039026a 0xc8201cca13022d) (w 0x2a5c409877904be 0x7c3dd87e10baa 0x111c4d44045801e 0xe624f835b0072)))) (q (q (q (w 0xd042f2837713ed 0xe624f80391602 0x3fc13f80af02ad 0x1eec03b81f50756) (w 0x11401c87ff0fc2 0x1b84007801908e6 0xe411f401f803e 0x3c00f813508e6)) (q (w 0x33a00fc1290032 0x1354049403980ca 0x2cc0f687e10292 0x140c25f85070072) (w 0x1b84094803982e6 0x1160078019003e 0x12cc1fd84730069 0x3c00c804508ea))) (q (q (w 0x6600f80090222 0xfac1748b5d0ef1 0x10c200fc01b07da 0xb2201ac14b1562) (w 0x49406081b1082e 0x116046810d0032 0x1bc06e82410b39 0x6c16680e702de)) (q (w 0x3a038c3ab10e2 0x1f8403880f7006a 0x4b407f813f082e 0xd600c80450036) (w 0x1de4036810b0711 0x7c09183eb05d2 0x6c3f088150012 0xf9c37b803500ba))))) (q (q (q (q (w 0x7e00c86e108e6 0x4340d881ad00ed 0x640ad86e103ea 0x4b409f80fe806b) (w 0x1b64fe82c8808b 0x12cc3a78baf0ed9 0x5fc0bc8183095e 0x3e370800f0072)) (q (w 0xd4022816100d9 0x4a400c801f02b6 0x2a45c2800a803f 0xf9c37b847300ba) (w 0x1b8400c80d900f6 0x102a01ac129003e 0x6400f813510fa 0x24455084028073))) (q (q (w 0x31409781b10016 0x5cc00c801b02b2 0x1e4400f80e901de 0x6c3f0803902f2) (w 0x102a005c019006a 0x17201ac079181e 0x102c07380350712 0x48c1f386f7026a)) (q (w 0x1b840058473003e 0x2402e400b8032 0xf9c37b84730016 0x1f82005c1290dc2) (w 0x6400d8039001e 0x4b40b0400f8016 0x2c0ad800f027e 0x2e35e81290032)))) (q (q (q (w 0x7a2007c38b0c39 0x661f388ad157a 0x36c0338cf719a5 0x7c5d08024803f) (w 0x3ac52f8791003a 0x6c400c8275166a 0x7d400580d50afe 0x1940fa807700ca)) (q (w 0x25c240880c803b 0x26341fd81730346 0x203200fc7ff166a 0x2c5a012c4750316) (w 0x942f085e516ca 0x26340d1801f15ca 0x15fc00c8cdd166a 0x7d400580d50362))) (q (q (w 0x21200cc01d00ca 0x22a00cc01900ca 0x7655e81530d86 0x1da2012c3d51021) (w 0x320a01ac8270086 0x1f1c414882f168e 0x250400f801c8073 0x6c400380d30196)) (q (w 0x4540a280ff0afe 0x68c0128816800f 0x45407581b1131a 0xdcc39b80651026) (w 0x10c3af4007800e 0x1c409880f0f76 0x1fa2003c00b0032 0x2c45cd4019810e)))))) (q (q (q (q (q (w 0x57c3f0401d8e32 0x7400583e7115a 0x554029816c803f 0x1142bf8ad2808b) (w 0x18a42a487e50f6a 0x1c00580a714ca 0x1ed41e087e680a7 0x29c02ec7e50fd6)) (q (w 0x14c00c83e70dee 0x1a200cc0070016 0x3c43b985a71562 0x14a402b82c30eb2) (w 0x1fac07e8043037a 0x18941b987290fca 0x2302021c00b0776 0x46c1e980951562))) (q (q (w 0x1a6c021800b030e 0x743dd811106e6 0x4443dd83bb0c4a 0x10e003800b0032) (w 0x6f4475857f09e1 0x1bdc3f287eb00ba 0xeec312801d07ce 0x46c0448a6080a7)) (q (w 0xcba02bc24f09ee 0x19e413805d85b6 0xdcc34d857f00ae 0xd202bc24f0f76) (w 0x21dc0378109006e 0x203c0b9800b09ee 0x15640b28847049e 0x61c1b9870b0016)))) (q (q (q (w 0x139c02c87fa806b 0x27c01c803500ce 0x93c0bc80570f22 0x4443dd801d00a6) (w 0x1bdc31280190012 0x2c02183e70776 0x1c3f04019800e 0x93c439880e803b)) (q (w 0x2c45b801c806b 0x22b401a401d9026 0xb4415e403587ce 0x2cc26640378506) (w 0x5f45d382468073 0xf9c456853309e6 0x7d407f4043837a 0xa3c141804300a7))) (q (q (w 0x6f45cd82c304fe 0x3f41dd86250fca 0x2a9c08c87948087 0x15e00581bd0c0a) (w 0xb0c44f827f00a5 0x61c0bc818300ae 0x1eec08880fd0086 0xeec31283e7115a)) (q (w 0x13aa021c1ed0016 0x10c00e40538292 0x15d4003c019000e 0xa0c2db80268033) (w 0x4ec09e80f91212 0x6f42988443042a 0x1fac3da87e70bfe 0x1c741f386f70fca))))) (q (q (q (q (w 0xdfc5af401d8776 0x9e00583730d36 0x29cc443828f174d 0x8542214057905a) (w 0x14cc439805700b3 0x189401b83e7115a 0x92448440578776 0x13dc022813d01f2)) (q (w 0x1c740a9862902aa 0x19e1dd8625006e 0x15c033822f152d 0x24245d3823a80af) (w 0xb041478a7301f2 0xb6c443873503b6 0x15c41388230362 0x179c0198027006e))) (q (q (w 0xeec31283e7115a 0x4419840278016 0x17642a983a3152e 0x461b9869b0bce) (w 0x16aa02bc22d0a69 0x4042db867d029e 0xd2c034c9090006 0x5543db813d002e)) (q (w 0xdcc34d822f0af2 0x1f0410083bb0e3a 0x15c28c85310a3a 0xf9c37b82af0756) (w 0x1f0400885350f7e 0x9c3df82af0f8a 0x6400e800b0756 0x2c00380650bce)))) (q (q (q (w 0x2f9c5f086f88023 0x8540ed813b0402 0x6f401986970362 0x1f943da87e70c5a) (w 0xf9c37b85e70b16 0x9e2bc87f6803b 0x6f4299808900b2 0x142c050838080af)) (q (w 0x2241178027085a 0x162c0de805700ce 0xf9c37b88ad0b9a 0x1ffa013c3bb0e3a) (w 0xbfc07e877d18f2 0x6c42bc87f5026e 0x9e2f38033004e 0x154c0df83a3142d))) (q (q (w 0xf9c456823b0bb2 0x7401387ba8067 0x19400885cd0aea 0x112008c0070016) (w 0xaf200ec1530c52 0x342013c28305aa 0x8040fc850b0c3a 0x14cc00e813d01f2)) (q (w 0x1c741f386f702aa 0xeec31281bd004e 0x13cc10f831a808b 0xa3c0dc89090bb2) (w 0x15e43fb805f0a16 0x9c02280830112 0x1c7431283e70dee 0x11600581bd0776)))))))) (q (q (q (q (q (q (w 0x78c100861f1809 0x13dc299813d01f2 0x14641dd871d02aa 0x15e1f386f7037a) (w 0x15c04485790ff5 0x162c0228169105a 0x17dc37c40458016 0x163421b83710a6e)) (q (w 0xae415d87a904f6 0x16cc1b98729036a 0xb740f1827a80bf 0x9c11c823b1212) (w 0x4f407c802780be 0x54c3148155148e 0xf9c45683730e52 0x208c1dd871d0c4a))) (q (q (w 0x15e43fa405f8b66 0x209c414805f0112 0x1162c5800b008a 0x4c42ae8049120d) (w 0x12629985d90aa6 0x21a419a83a91399 0x6fc00b844280bf 0x5540b6816700be)) (q (w 0x33439b81530c52 0xdcc39483e70dee 0x19e2bc8b3080bf 0x1f1453387c100be) (w 0x1efc0b187c7055e 0x641dd871d008a 0x1b600880070016 0xdb41a981e51735)))) (q (q (q (w 0x6f434b851917ce 0x74285805680df 0xaa44848048803b 0xb0416180bd0542) (w 0x110c1b680130816 0x1fdc3fe850b1906 0x20c044807d0af2 0x17342c581bd003a)) (q (w 0xeec31283e70dee 0x4400c880f0016 0x14e2008c00700da 0x8e400b836d03c6) (w 0x1eea009c44300d6 0x86c28f40118022 0x13dc299832d03c2 0x5e40bf80308033))) (q (q (w 0x62018c7e509c2 0x90419c80210136 0x660b9858b09ee 0x22430185790185) (w 0xb0416182830032 0x1eec07e8173037a 0x2c1dd86250222 0x6430180308033)) (q (w 0x1e0088173000e 0xd43f04011816a 0x1c00681f51026 0x463dd80110016) (w 0xf9a00cc36d01e9 0x15d4008402192ae 0xd6079815c8063 0x12605a8a970fc9))))) (q (q (q (q (w 0x129c3ca819101c1 0x2f843ff877d0272 0x291c0b680e701da 0x15e0a9862902aa) (w 0x15c1188035174d 0x168c5398a6d0ec6 0x11402480b50fca 0x18940088007053e)) (q (w 0x304018800b0776 0xccc3f34049800e 0x1bf4037850b016a 0x20c044861f0d6a) (w 0x17340de858b006a 0x1c11184f7008e 0xf9c37b83730d36 0x2c02483bb0c4a))) (q (q (w 0x11e0088031008a 0x1f443d857915a5 0xa7c01a801d0106 0x6f41dd86250b16) (w 0x1142e68047016a 0x1240188011000e 0x7600380c10016 0x8040fc813d036d)) (q (w 0x22b4010823902aa 0x861dd871d07ce 0x4c3da8243036d 0x162c14f85cd016a) (w 0x58c533805e806b 0x4f40b380350f8a 0x19c0aa816d0042 0x54c314829f0f8e)))) (q (q (q (w 0xeec38e83e7115a 0xd63e082af0f7e 0x1efc14f80670041 0x5c28e40218f82) (w 0x4f40b3861d036e 0x54c314815502da 0xeec38e83e70dee 0x8bc10a851c808b)) (q (w 0x90c53980450462 0x179c01080b50f6a 0x1efc15787c1006a 0xc41f386f7003a) (w 0x1c14f800b0022 0x4405a831e8023 0x189400f401d800e 0x7d405a83bb0086))) (q (q (w 0x1eec0888007001a 0x1e005801d0022 0x2caa006c6350361 0x15fc3ad8775033a) (w 0x102c06480b501da 0x4d40a986290c76 0x463dd800b000e 0x15fc56983b101c5)) (q (w 0x18a4003813502da 0xdcc34d801114ca 0x3d2008c00b0aea 0x7664184430a56) (w 0x53434b80190a31 0x7e0de83e70dee 0x7c0de801d1021 0x3241f386f70af2)))))) (w 0x18a40b6807d0816 0x44407813502a6 0xec00b000e 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220453289410566),(3,15436529818),(4,1761313),(5,46),(6,869293695404605585),(7,14942344628300608061446),(8,129208052793376),(9,411081039932325263510818261913462139633674),(12,3874167575286294700042),(13,1581239),(14,1035941725962952736),(17,16711606438),(18,114857251076368389788115057),(19,18883422540508457941350593579413783716834573400385253160370182),(20,1035928528602734689),(21,25390246441301327309316143),(22,136905372655817),(23,139103322103841),(25,168798665355199339559292754966804099612682),(27,1396151622304178214),(28,139104932593697),(29,123314234066868357900632096),(30,76170591704893950937120800),(31,30408524570062091048859392059753218058),(32,534850550383464911527149207686),(38,100955857984391787460165643),(39,76170960747889306391732262),(40,9298172441276224823319),(41,9187532496580391739425),(42,76169927378895325261996079),(44,4575274472068100735014),(45,2398324453952643661847),(46,66524816007216),(47,20771641892935784046596875621843075086),(48,76473413347497387160166416),(49,299616854535100679027463176198),(50,2072769),(52,18582182821589607719669966042003783903257334919416812102828038),(57,616566985831221806749401137199),(58,37783396267782815871025167),(73,76171514127685822959853601),(81,9335106441476708581423),(82,12282405043),(85,1666460520423522354),(86,55497419014480169915064668454085869582),(90,1581237),(99,74962256262181963698995232),(100,43433863675930),(113,1080977167783157775),(114,9335106444225487724591),(117,1581213),(123,2072733),(127,11946770586),(129,1342130966025822218),(130,1378131176279400466),(136,704545),(140,136904298438801),(142,9187491972435854729249),(143,2957639),(144,13652112885100960956434),(150,2072749),(153,168229104672791),(155,43433863675926),(160,126115634181390342),(161,100616858034311),(169,428),(170,2147663886),(179,58830448975883),(180,1117021365884354659),(182,157232310468622),(184,1581084),(211,68727597834347),(219,31131758528153741401669642),(230,9187491972433707212945),(243,13873068553797801017460),(246,131954281152545),(286,12886081569),(308,131945757794336),(313,1693419988130267224),(315,436892599731879950),(316,8855365002462174257199),(381,100954161302771771527184398),(382,1855549571292651552),(385,105563586428961),(400,139103321661456),(402,15033663521),(410,208915598835820),(431,1040450275608043655),(441,413),(450,58488567355921001171205125268318715929),(452,8486470661086043586694),(455,50184320121860138040179832348880232454),(457,896321884332351535),(469,432),(477,420),(478,1080969473349263407),(499,424),(501,4362534944),(502,9298276037814302277696),(517,2147696662),(519,1499200),(520,1139543211977154769),(545,58830784872486),(573,7785431122),(612,563003285104230429),(614,15033958433),(617,68727597793372),(625,12987052816778052313120),(648,1974350),(658,66527433523256),(666,238048629882912),(674,4612194978516896579613),(681,58830449360938),(689,33853944816841031007174696),(706,1745010702),(710,7785300018),(721,35737282281489),(732,10469515297),(738,105563586494497),(748,59380809392170),(782,222652312666118),(783,224851335921670),(788,3514655),(790,1053968769527603264),(814,3186983),(817,3186987),(829,3186995),(833,3219787),(836,3547447),(849,3547457),(853,3318099),(865,3514703),(890,3449191),(891,3481959),(902,1666400589724663858),(906,12322934001327489499150),(910,3449203),(924,1135043459364593742),(1060,12322888959833657655343),(1070,11806425149669892284448),(1071,1288059731944095769),(1097,3514721),(1115,62126769430560),(1117,3547439),(1156,32340684347767820887670790),(1179,123705595469969),(1180,1711436585461702748),(1185,136904768757964),(1186,111225787599529898595065903),(1216,1441220604597829664),(1243,136904701575337),(1266,203421664575586),(1295,1121523315238314134),(1302,136905372663977),(1315,1288077325875019790),(1326,138555177107636),(1333,11806479223652350337056),(1334,1747432393037717551),(1337,1819489987075645487),(1347,15975704552955713871886),(1348,1288072927291588630),(1355,4362469408),(1368,139103321661585),(1374,113259361722383),(1379,1612347497450889254),(1385,927847080649941007),(1388,127558852591782),(1408,75264118786712700137881800),(1413,12886179873),(1420,16443400338),(1429,106114952986769),(1434,106114214731921),(1439,1504245711217672239),(1453,1612416766884765734),(1458,138554908500148),(1459,1135039055613829232),(1464,224852074258438),(1488,1008919572671488015),(1511,6510092344),(1520,213858702778378),(1523,891425031574052344718489354278),(1529,1121520016233332893),(1601,13208350699117684908079),(1634,13824811023),(1652,9298240005716868702286),(1663,15053052124237174284313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1fdc64180190885 0x1bdc40781bd003a 0x1f420580c907ce 0x440a9862902da) (w 0x460058007026a 0x1eea00cc8b70fcd 0x22dc3fc40118022 0x4404485830fba)) (q (w 0x19400885770016 0xa0c2a58120803b 0x92c3f189090e2a 0x1b0c3b987e91562) (w 0x3b41dd871d02a6 0xc36583bd01fa 0x3e400580f30402 0xdc539401f82aa))) (q (q (w 0x80413c861d003e 0x3cc344823b0472 0xeac45d815501f2 0xd1c17d401f8016) (w 0x129c29280c68043 0x2b64238852708ea 0x1843c084ed0042 0x168c29a885d04f2)) (q (w 0x7c0d982b90fc2 0x54c36183730d36 0x160c1d580ed01ce 0x2c0aa80fd0ffe) (w 0x7c00c882a803f 0x662bb80650016 0x6200fc05b0471 0x15f43dd8011003a)))) (q (q (q (w 0xbf441840198022 0x761b98a97049e 0x2c62010c57d0021 0x17840208b6501be) (w 0x1fb44db835f08da 0x20cc3c288b7094e 0xb444c04031943e 0x2cfc1c58be114da)) (q (w 0x1e042538471068e 0x39c00f824f1056 0x3ac012401f81da 0x14440983730e6e) (w 0x1a8c361801f0fc2 0x18a452387ff0062 0x55407380ed02a6 0x6401083ab1176))) (q (q (w 0x7e3f8800b0022 0x1322012c0b51655 0xf442f8b7119fe 0x68c3ba878d1742) (w 0x2b4c012819d032e 0x22407187fd116e 0x6400f8abd0106 0x7e00581530c52)) (q (w 0x18a42a2804d0281 0x2032012c1530d86 0x3e4079802500a2 0x54c314816d02aa) (w 0x20c45b38026804b 0x205c1f680251056 0x741b987290d12 0x3cc1d588bb0a26))))) (q (q (q (q (w 0x291c3ff815501f2 0x7600581530c52 0x1ff467487390669 0x33141b98737003a) (w 0x8400c8011003e 0x242411d40198016 0x442bb8018803b 0x463dd80110b06)) (q (w 0x2241d58a87026d 0x7e1c28bce8033 0x9a4010c40f0021 0x50c16640258016) (w 0xc602f847a804f 0x48201ac5770049 0x187c13f86cb0076 0x6cc0df82cf0006))) (q (q (w 0x39c05b81670026 0x32413b88bb0e3a 0x18b41d583bb026e 0x2b4c3f387e30fca) (w 0xe2e6801b0fba 0x59c019822d0025 0xeac45d80b70a16 0x162c408880f006f)) (q (w 0x4dc06485e70b9a 0x2b201dc0890aea 0x2014411803d8696 0x10605b81530d86) (w 0xc00c82430075 0x942c58575006a 0x94288800b0022 0x4c0d980228077)))) (q (q (q (w 0x15a42d2404382ce 0x150451689430822 0x39c16580a50362 0x2c00c81370482) (w 0x4401d87f1025a 0x224c00f403b804a 0x20bc40d877f02a6 0x10e2858042803f)) (q (w 0x4dc05b85cd003e 0x6412482430192 0x6604483ab1176 0x6cc52e8b5b0081) (w 0x1cc1658023014a 0x1bd4073880f0032 0x162c1dd81370192 0x7200cc0890aea))) (q (q (w 0x924536865d038e 0xdb408f8352803b 0x8c42218ac717ce 0x279200fc50b0106) (w 0x6cc0db82cf0b76 0x39c05b81670026 0x92400f815502da 0x54c314850b0486)) (q (w 0x1c7437a83ab1176 0x59c01f401f8776 0x54c31485cd02da 0xe3434186fa8047) (w 0x17642a98be70ab6 0x8c03e822f0462 0x1bd454b8249003e 0x1fdc3fe83bb0a16)))))) (q (q (q (q (q (w 0x162c00180190fea 0xe4a001c5750b9a 0x127c580847107b6 0xf44024019805a) (w 0x32405b81530d86 0x10c0058089026e 0x39c05b880f0032 0xeac09b80c91176)) (q (w 0x15d404485cd0036 0xc3f8800b0b16 0x4400580350076 0x19741c74003804a) (w 0x9245398a6d0c3a 0x8ec2a585aa8033 0x5c00a8105167e 0x76536801d0cf6))) (q (q (w 0x5400fc1030475 0x29b400c86630002 0x72000c243016e 0xeec38e81530d86) (w 0x5604483ab1176 0x1c3200cc5750049 0x55403a80bf017a 0x761dd871d0816)) (q (w 0x8e05c80bb0b19 0xae2db85b50055 0x209c29a8243006d 0x2240648137105a) (w 0xac055402d8756 0x14051827f0a6a 0x224c014827709c6 0x2241dd871d02a6)))) (q (q (q (w 0x203406481350756 0x9c1c44005805a 0xc840f34027825a 0x2042014c3730e52) (w 0x1ffc42480fb001e 0x14d401485b714e6 0xeac0a986c30b46 0x2c09b80c9016e)) (q (w 0x394002880f004e 0x4d409b80e70036 0x2c2c5802d0192 0x13c1a78068800b) (w 0x59c019822d0886 0x14d428582430492 0xb40028829105e 0x22409b80c9016e))) (q (q (w 0xeac351858b0566 0x1600583bb0e3a 0x9fc00b80630b55 0x7d411680ff0886) (w 0x59c12182490066 0x5b429a8135016e 0x54c31483ab02aa 0x3e28583bb0e3a)) (q (w 0x2a5c117823100b1 0x1fd43fd87f7001e 0x162c0088019000a 0xc01a800b004a) (w 0x29ac00040058042 0x22ec35188270a6a 0x3e05b803c8003 0xcec21c856309a5))))) (q (q (q (q (w 0x19ec082870d0856 0x9245398a6d0d56 0x1a8c53585350486 0x1b0c159800f002f) (w 0x2241dd871d02a6 0x4dc06480b70756 0x6dc331801e801f 0x22ec29a824314da)) (q (w 0x400788148033 0xacc04481370192 0x152400583ab0b16 0x115c28a82728003) (w 0x8ec082870d0b56 0x29b4025867b002e 0x18a40b685350032 0xdcc39488bb02a6))) (q (q (w 0x1a8c53583bb0e3a 0x3e00e80230756 0x1ce400e802300ea 0x152400087f50ff6) (w 0x179c005858b0566 0x16ac09983ea8003 0x6dc30e85bb0cfe 0x59c1218013037e)) (q (w 0x20b441381690a6a 0x22ec04483bb0e3a 0x4dc06480b70756 0x208c00a85348027) (w 0x4dc06480b70756 0x3c2858030802b 0x29ac00a800f8b66 0x1a8c04480130b66)))) (q (q (q (w 0x8c03a40138756 0x1fec39c800f003a 0x179c00080130fea 0xc01a8021000a) (w 0x162c00882b30016 0x15e40124001804a 0x24c41040018002 0x2c2c08c823c8007)) (q (w 0x2054127805c800b 0x2042007c00b1026 0x205c3c881511272 0x18a43f888131512) (w 0x461b9873702a6 0x3f43f0806501d6 0x2c00081110f76 0x2fcc26640138afa))) (q (q (w 0x44001894507b6 0x5cc0f680530072 0x4441b9870b01fa 0x40c3832b0016) (w 0x1eec2be8013001e 0x33142c240038aee 0x408887bb01fa 0xc00381350016)) (q (w 0x1332003c40f0007 0x6c002400f8036 0x160008003001e 0x79a008c5b90001) (w 0x24dc11e40098012 0x1daa004c5b30012 0x20540048055126e 0x60c08883730e52))))))) (q (q (w 0x6c002801101ee 0xc0058007001e 0x133400040038002 0x40758324800b) (w 0x7341814005800a 0x1e0b9811d0b8a 0x2042004c57f0005 0x204c40b8815034e)) (q (w 0x14003802f0012 0x32002c0010006 0x1de43af80b5166a 0x5c40b9817502ee) (w 0xc2bc8001000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h45 h55 h57 h59 h61 h79 h92 h94 h95 h97 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2500257 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4115,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1039,Z2043,(R u63 Z3266 63)⟩,⟨Z316,Z1236,Z2230,Z3561⟩,⟨Z536,(R u94 Z1478 94),(R (R Z2482 u111 111) u128 128),Z3806⟩,⟨(R u15 Z784 15),(R u98 Z1839 98),(R u127 (R u119 Z2847 119) 127),Z3936⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4140,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u94 (R u82 Z1107 82) 94),Z2063,Z3328⟩,⟨Z378,(R u18 Z1290 18),Z2256,Z3618⟩,⟨Z595,(R u94 Z1541 94),Z2630,Z3847⟩,⟨Z822,(R u34 Z1910 34),(R u119 Z2888 119),Z4019⟩⟩,⟨⟨Z194,Z1182,(R u34 Z2137 34),Z3452⟩,⟨(R u1 Z426 1),(R (R Z1366 u31 31) u59 59),Z2341,Z3684⟩,⟨(R Z643 u45 45),(R u98 Z1736 98),Z2691,Z3880⟩,⟨Z937,Z1958,(R Z2991 u50 50),Z4045⟩⟩,⟨⟨Z262,Z1205,(R Z2195 u59 59),Z3505⟩,⟨Z497,Z1406,(R u63 Z2388 63),Z3759⟩,⟨Z719,(R Z1794 u97 97),Z2768,Z3909⟩,⟨(R u18 Z981 18),Z2017,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R Z4069 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4122,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1048 u17 17),Z2047,(R u63 Z3270 63)⟩,⟨(R u15 Z320 15),(R u57 Z1245 57),Z2236,Z3579⟩,⟨Z547,(R u94 Z1527 94),(R Z2487 u128 128),Z3823⟩,⟨Z788,Z1855,(R u119 Z2855 119),Z3945⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4157,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1121 82),(R u57 Z2080 57),Z3337⟩,⟨Z401,(R u94 (R u82 Z1319 82) 94),Z2261,Z3633⟩,⟨Z609,(R u94 Z1552 94),Z2652,Z3858⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1922 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4028⟩⟩,⟨⟨(R u1 Z207 1),Z1187,(R u98 Z2152 98),Z3463⟩,⟨(R u65 Z443 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2345,Z3697⟩,⟨(R (R Z667 u79 79) u109 109),Z1751,Z2700,Z3884⟩,⟨Z948,(R Z1979 u55 55),(R (R Z3015 u114 114) u121 121),Z4050⟩⟩,⟨⟨(R Z294 u66 66),Z1214,Z2211,Z3525⟩,⟨(R u15 Z513 15),Z1413,(R u63 (R u15 Z2401 15) 63),Z3764⟩,⟨(R u15 Z735 15),(R u34 Z1800 34),Z2793,Z3916⟩,⟨(R u82 Z999 82),Z2025,(R Z3198 u61 61),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4128 u45 45) u109 109),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1058,Z2054,(R u63 Z3274 63)⟩,⟨Z332,(R u57 Z1254 57),Z2242,Z3593⟩,⟨(R Z559 u79 79),(R u94 Z1532 94),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3829⟩,⟨Z814,Z1882,Z2874,(R (R Z3951 u45 45) u109 109)⟩⟩,⟨⟨⟨Z172,Z4163,Z172,Z172⟩,Z1135,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3392⟩,⟨Z405,(R u94 (R u82 Z1332 82) 94),Z2267,Z3642⟩,⟨(R Z616 u92 92),(R (R Z1629 u30 30) u31 31),Z2656,Z3864⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1938 98),Z2965,Z4033⟩⟩,⟨⟨(R u65 Z227 65),Z1192,(R u98 Z2161 98),Z3488⟩,⟨(R u65 Z450 65),Z1395,Z2367,Z3719⟩,⟨Z675,Z1766,(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨Z953,(R u119 Z1987 119),Z3091,Z4056⟩⟩,⟨⟨(R u15 Z302 15),Z1222,(R (R Z2221 u111 111) u123 123),Z3540⟩,⟨Z522,Z1418,Z2450,Z3784⟩,⟨(R (R u15 Z750 15) u31 31),(R u34 Z1813 34),(R Z2804 u114 114),Z3924⟩,⟨(R u82 Z1012 82),Z2029,Z3220,(R (R Z4104 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4135,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,Z2059,Z3321⟩,⟨(R Z351 u79 79),Z1273,Z2252,Z3613⟩,⟨Z573,(R u94 Z1536 94),(R (R Z2616 u55 55) u59 59),Z3833⟩,⟨Z818,(R (R Z1900 u97 97) u109 109),(R Z2880 u55 55),Z3957⟩⟩,⟨⟨Z187,(R (R Z1154 u31 31) u55 55),(R u34 Z2122 34),Z3405⟩,⟨(R u1 Z420 1),Z1349,Z2271,Z3665⟩,⟨(R u15 Z620 15),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2673 u50 50),Z3874⟩,⟨Z926,(R u98 Z1948 98),(R u57 Z2971 57),Z4039⟩⟩,⟨⟨(R u65 Z239 65),Z1199,Z2179,Z3495⟩,⟨Z460,Z1400,Z2371,Z3745⟩,⟨(R u94 Z703 94),Z1780,Z2755,Z3903⟩,⟨(R Z966 u81 81),(R Z2006 u111 111),(R Z3096 u59 59),Z4063⟩⟩,⟨⟨(R u15 Z309 15),Z1227,Z2226,Z3547⟩,⟨(R u15 Z529 15),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2460,Z3793⟩,⟨(R u15 Z780 15),(R u98 Z1829 98),(R u127 (R u119 Z2840 119) 127),(R (R Z3930 u45 45) u109 109)⟩,⟨Z1027,Z2039,(R (R Z3224 u125 125) u128 128),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4118,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1043,Z2044,(R u63 Z3267 63)⟩,⟨(R u15 Z317 15),(R u57 Z1239 57),Z2231,Z3566⟩,⟨Z541,(R u94 Z1479 94),(R (R Z2484 u111 111) u128 128),Z3810⟩,⟨(R u15 Z785 15),(R u98 Z1840 98),(R u127 (R u119 Z2849 119) 127),Z3938⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4153,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u94 (R u82 Z1113 82) 94),Z2064,Z3331⟩,⟨Z392,(R u18 Z1297 18),Z2257,Z3619⟩,⟨Z598,(R u94 Z1542 94),(R u119 Z2639 119),Z3848⟩,⟨Z823,(R u34 Z1911 34),(R u119 Z2891 119),Z4022⟩⟩,⟨⟨(R u1 Z195 1),Z1184,(R u98 Z2145 98),Z3456⟩,⟨Z429,(R (R Z1367 u31 31) u59 59),Z2342,Z3686⟩,⟨Z650,(R u98 Z1739 98),Z2692,Z3881⟩,⟨(R Z938 u17 17),Z1962,Z3003,Z4046⟩⟩,⟨⟨Z275,Z1208,(R Z2196 u59 59),Z3517⟩,⟨Z501,Z1407,(R u63 Z2390 63),Z3760⟩,⟨(R u15 Z725 15),(R Z1795 u97 97),(R Z2776 u50 50),Z3912⟩,⟨(R u18 Z983 18),Z2019,(R (R Z3121 u92 92) u123 123),Z4070⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4123,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1051,Z2051,(R u63 Z3271 63)⟩,⟨Z323,Z1247,Z2239,Z3582⟩,⟨Z548,(R u94 Z1528 94),(R u57 Z2499 57),Z3826⟩,⟨Z790,Z1868,Z2859,Z3946⟩⟩,⟨⟨⟨Z139,Z4158,Z139,Z139⟩,Z1129,(R (R Z2086 u33 33) u45 45),Z3339⟩,⟨Z402,(R u82 Z1322 82),Z2262,Z3635⟩,⟨(R Z612 u92 92),Z1606,Z2653,Z3860⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4029⟩⟩,⟨⟨(R u1 Z211 1),Z1189,(R u98 Z2154 98),Z3464⟩,⟨(R u65 Z446 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2348,Z3703⟩,⟨(R (R Z668 u79 79) u109 109),Z1763,Z2719,Z3885⟩,⟨Z949,(R Z1982 u55 55),(R (R Z3016 u114 114) u121 121),Z4053⟩⟩,⟨⟨(R Z296 u66 66),Z1215,(R (R Z2217 u111 111) u123 123),Z3536⟩,⟨(R u15 Z517 15),Z1414,(R u63 (R u15 Z2402 15) 63),Z3765⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 Z1801 34),Z2794,Z3917⟩,⟨(R u82 Z1000 82),Z2026,(R (R Z3199 u30 30) u61 61),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4129 u45 45) u109 109),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1063,Z2055,Z3317⟩,⟨Z333,(R Z1256 u17 17),Z2243,Z3594⟩,⟨(R Z560 u79 79),(R u94 Z1533 94),Z2594,Z3830⟩,⟨Z815,Z1888,Z2875,Z3952⟩⟩,⟨⟨⟨Z173,Z4164,Z173,Z173⟩,Z1141,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3395⟩,⟨Z406,Z1341,Z2268,Z3644⟩,⟨(R Z617 u92 92),(R (R Z1630 u30 30) u31 31),Z2664,Z3866⟩,⟨Z917,(R u98 Z1942 98),(R u57 Z2966 57),Z4034⟩⟩,⟨⟨(R u65 Z231 65),Z1196,Z2170,Z3489⟩,⟨(R u65 Z452 65),Z1397,Z2368,Z3722⟩,⟨(R Z692 u30 30),(R Z1768 u33 33),(R (R Z2726 u55 55) u61 61),Z3900⟩,⟨Z960,(R u119 Z1990 119),(R Z3092 u59 59),Z4059⟩⟩,⟨⟨(R u15 Z305 15),Z1223,(R (R Z2222 u111 111) u123 123),Z3542⟩,⟨(R u15 Z524 15),Z1447,Z2456,Z3786⟩,⟨Z777,(R u98 Z1826 98),(R Z2805 u114 114),Z3925⟩,⟨(R Z1021 u92 92),Z2030,(R u94 Z3221 94),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4136,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1077 18),Z2060,Z3323⟩,⟨Z353,(R (R Z1285 u81 81) u121 121),Z2253,Z3614⟩,⟨Z574,(R u94 Z1538 94),(R (R Z2619 u55 55) u59 59),Z3835⟩,⟨Z819,(R (R Z1903 u97 97) u109 109),(R Z2881 u55 55),Z3959⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),Z3424⟩,⟨(R u1 Z421 1),Z1355,Z2273,Z3670⟩,⟨(R u15 Z621 15),(R u34 Z1723 34),Z2678,Z3875⟩,⟨Z934,(R u98 Z1949 98),(R u57 Z2972 57),(R (R Z4040 u45 45) u109 109)⟩⟩,⟨⟨Z244,Z1200,Z2185,Z3496⟩,⟨Z471,Z1401,(R Z2378 u109 109),Z3749⟩,⟨(R u94 Z707 94),Z1789,Z2761,Z3906⟩,⟨Z970,Z2011,Z3111,Z4064⟩⟩,⟨⟨Z310,Z1228,Z2227,Z3553⟩,⟨(R u15 Z530 15),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2472,Z3794⟩,⟨(R u15 Z781 15),(R u98 Z1836 98),(R u127 (R u119 Z2841 119) 127),Z3931⟩,⟨Z1032,Z2040,(R u63 Z3235 63),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4119,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1044 u17 17),Z2045,(R u63 Z3268 63)⟩,⟨(R u15 Z318 15),Z1241,Z2233,Z3574⟩,⟨Z542,Z1490,(R (R Z2485 u111 111) u128 128),Z3813⟩,⟨(R u15 Z786 15),(R u98 Z1841 98),(R u127 (R u119 Z2850 119) 127),Z3939⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4154,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u94 (R u82 Z1119 82) 94),(R u57 Z2067 57),Z3333⟩,⟨Z395,(R u18 Z1303 18),Z2258,Z3620⟩,⟨Z600,(R u94 Z1546 94),(R Z2644 u123 123),Z3849⟩,⟨(R Z824 u79 79),(R u34 Z1916 34),(R Z2911 u128 128),(R (R Z4024 u45 45) u109 109)⟩⟩,⟨⟨(R u1 Z205 1),Z1185,(R u98 Z2148 98),Z3460⟩,⟨(R u65 Z434 65),Z1381,Z2343,Z3688⟩,⟨Z652,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2693,Z3882⟩,⟨(R Z940 u17 17),Z1965,Z3004,Z4048⟩⟩,⟨⟨Z282,Z1210,Z2200,Z3521⟩,⟨(R Z510 u66 66),Z1410,(R u63 (R u15 Z2392 15) 63),Z3762⟩,⟨(R u15 Z726 15),(R Z1796 u97 97),(R Z2779 u50 50),Z3913⟩,⟨(R u18 Z985 18),Z2020,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4073⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4124 u45 45) u109 109),Z88,Z88⟩,Z1052,Z2052,(R u63 Z3272 63)⟩,⟨Z329,(R u57 Z1248 57),Z2240,Z3589⟩,⟨Z554,(R u94 Z1529 94),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3827⟩,⟨Z792,(R (R Z1874 u33 33) u45 45),Z2870,Z3949⟩⟩,⟨⟨⟨Z158,Z4160,Z158,Z158⟩,Z1130,Z2094,Z3341⟩,⟨Z403,(R u82 Z1323 82),Z2265,Z3639⟩,⟨(R Z614 u92 92),Z1623,Z2654,Z3861⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4030⟩⟩,⟨⟨(R u1 Z212 1),Z1190,(R u98 Z2157 98),Z3465⟩,⟨(R u65 Z447 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2349,Z3704⟩,⟨(R (R Z670 u79 79) u109 109),Z1764,(R (R Z2721 u55 55) u61 61),Z3886⟩,⟨Z951,(R Z1983 u55 55),Z3071,Z4054⟩⟩,⟨⟨(R Z299 u66 66),Z1216,(R (R Z2219 u111 111) u123 123),Z3538⟩,⟨(R u15 Z518 15),Z1415,Z2435,Z3773⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 Z1802 34),(R Z2801 u114 114),Z3918⟩,⟨(R u82 Z1008 82),Z2027,(R (R Z3200 u30 30) u61 61),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4131 u45 45) u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1071 u81 81),Z2057,Z3318⟩,⟨(R Z347 u79 79),Z1262,Z2247,Z3595⟩,⟨(R Z564 u79 79),(R u94 Z1534 94),Z2598,Z3831⟩,⟨Z816,Z1894,Z2877,Z3955⟩⟩,⟨⟨⟨Z175,Z4167,Z175,Z175⟩,(R (R Z1151 u31 31) u55 55),Z2117,Z3397⟩,⟨(R u1 Z408 1),Z1343,Z2269,Z3651⟩,⟨Z618,(R Z1631 u31 31),Z2665,Z3868⟩,⟨Z922,(R u98 Z1943 98),(R u57 Z2968 57),Z4035⟩⟩,⟨⟨(R u65 Z233 65),Z1197,Z2172,Z3491⟩,⟨Z455,Z1398,Z2369,Z3724⟩,⟨(R Z694 u30 30),(R Z1770 u33 33),(R Z2751 u125 125),Z3901⟩,⟨Z961,(R u119 Z1994 119),(R Z3093 u59 59),Z4060⟩⟩,⟨⟨Z307,Z1225,Z2223,Z3543⟩,⟨(R u15 Z525 15),Z1464,Z2458,Z3787⟩,⟨(R u15 Z778 15),(R u98 Z1827 98),(R u127 (R u119 Z2834 119) 127),Z3928⟩,⟨Z1023,Z2031,(R u94 Z3222 94),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4137,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1083 18),Z2061,Z3325⟩,⟨Z374,(R (R Z1286 u81 81) u121 121),Z2254,Z3616⟩,⟨Z575,(R u94 Z1539 94),(R (R Z2620 u55 55) u59 59),Z3837⟩,⟨Z820,Z1905,(R Z2883 u55 55),Z3960⟩⟩,⟨⟨(R Z190 u66 66),(R u119 Z1162 119),(R u34 Z2128 34),Z3434⟩,⟨(R u1 Z423 1),(R (R Z1363 u31 31) u59 59),Z2275,Z3680⟩,⟨(R u15 Z630 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2682,Z3876⟩,⟨Z935,(R u98 Z1950 98),Z2977,Z4041⟩⟩,⟨⟨Z249,Z1201,(R Z2191 u59 59),Z3498⟩,⟨Z486,Z1403,(R Z2379 u109 109),Z3756⟩,⟨(R u94 Z714 94),Z1790,Z2762,Z3907⟩,⟨(R u18 Z972 18),Z2013,(R (R Z3118 u123 123) u128 128),Z4067⟩⟩,⟨⟨(R u15 Z314 15),Z1231,Z2228,Z3559⟩,⟨(R u15 Z531 15),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2474,Z3800⟩,⟨(R u15 Z782 15),(R u98 Z1837 98),(R u127 (R u119 Z2843 119) 127),Z3934⟩,⟨Z1037,Z2041,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1046 u17 17),Z2046,(R u63 Z3269 63)⟩,⟨Z319,(R u57 Z1242 57),Z2235,Z3575⟩,⟨Z546,(R (R Z1499 u95 95) u125 125),(R (R Z2486 u111 111) u128 128),Z3817⟩,⟨(R u15 Z787 15),Z1852,(R u127 (R u119 Z2852 119) 127),Z3944⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u94 (R u82 Z1120 82) 94),(R u57 Z2074 57),Z3335⟩,⟨Z400,(R Z1311 u30 30),Z2259,Z3632⟩,⟨Z604,(R u94 Z1551 94),Z2647,Z3854⟩,⟨(R Z825 u79 79),(R u34 Z1918 34),(R u57 Z2921 57),Z4025⟩⟩,⟨⟨(R u1 Z206 1),Z1186,(R u98 Z2151 98),Z3462⟩,⟨(R u65 Z440 65),(R (R Z1388 u92 92) u95 95),Z2344,Z3692⟩,⟨(R (R Z666 u79 79) u109 109),Z1746,(R Z2696 u114 114),Z3883⟩,⟨(R Z941 u17 17),Z1971,Z3007,Z4049⟩⟩,⟨⟨Z288,Z1213,Z2205,Z3524⟩,⟨Z512,Z1412,(R u63 Z2399 63),Z3763⟩,⟨(R u15 Z729 15),Z1799,Z2787,Z3914⟩,⟨(R u82 Z997 82),Z2021,Z3177,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4127 u45 45) u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1057,Z2053,(R u63 Z3273 63)⟩,⟨Z330,(R u57 Z1251 57),Z2241,Z3591⟩,⟨Z558,(R u94 Z1530 94),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3828⟩,⟨Z793,(R (R Z1877 u33 33) u45 45),Z2872,Z3950⟩⟩,⟨⟨⟨Z159,Z4161,Z159,Z159⟩,Z1132,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3385⟩,⟨Z404,(R u94 (R u82 Z1331 82) 94),Z2266,Z3641⟩,⟨(R Z615 u92 92),(R (R Z1628 u30 30) u31 31),Z2655,Z3862⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4032⟩⟩,⟨⟨(R u65 Z221 65),Z1191,(R u98 Z2160 98),Z3467⟩,⟨(R u65 Z449 65),(R (R Z1393 u95 95) u123 123),(R Z2354 u45 45),Z3718⟩,⟨Z671,Z1765,(R (R Z2722 u55 55) u61 61),Z3895⟩,⟨Z952,(R Z1984 u55 55),Z3087,(R (R Z4055 u45 45) u109 109)⟩⟩,⟨⟨Z300,Z1217,(R Z2220 u123 123),Z3539⟩,⟨(R u15 Z519 15),Z1416,Z2446,Z3774⟩,⟨(R (R u15 Z749 15) u31 31),(R u34 Z1810 34),(R Z2802 u114 114),Z3923⟩,⟨(R u82 Z1009 82),Z2028,(R (R Z3201 u30 30) u61 61),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4132 u45 45) u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1072 u81 81),Z2058,Z3319⟩,⟨(R Z350 u79 79),Z1264,Z2250,Z3596⟩,⟨Z565,(R u94 Z1535 94),(R (R Z2615 u55 55) u59 59),Z3832⟩,⟨Z817,(R (R Z1899 u97 97) u109 109),Z2878,Z3956⟩⟩,⟨⟨Z185,(R (R Z1153 u31 31) u55 55),(R u34 Z2119 34),Z3399⟩,⟨(R u1 Z417 1),Z1344,Z2270,Z3663⟩,⟨(R u15 Z619 15),(R u94 Z1646 94),(R Z2670 u50 50),Z3873⟩,⟨Z924,(R u98 Z1944 98),(R u57 Z2969 57),Z4038⟩⟩,⟨⟨(R u65 Z238 65),Z1198,Z2174,Z3493⟩,⟨Z459,Z1399,Z2370,Z3726⟩,⟨(R Z695 u30 30),Z1777,Z2753,Z3902⟩,⟨Z963,(R u119 Z2003 119),(R Z3094 u59 59),Z4061⟩⟩,⟨⟨(R u15 Z308 15),Z1226,Z2224,Z3546⟩,⟨Z528,(R (R Z1468 u30 30) u31 31),Z2459,Z3789⟩,⟨(R u15 Z779 15),(R u98 Z1828 98),(R u127 (R u119 Z2837 119) 127),Z3929⟩,⟨Z1025,Z2034,(R u94 Z3223 94),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4139,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),Z2062,Z3327⟩,⟨Z377,Z1288,Z2255,Z3617⟩,⟨Z588,(R u94 Z1540 94),(R u119 Z2627 119),Z3842⟩,⟨Z821,(R u34 Z1906 34),(R Z2884 u55 55),Z4017⟩⟩,⟨⟨(R Z191 u66 66),(R Z1176 u95 95),(R u34 Z2134 34),Z3445⟩,⟨(R u1 Z424 1),(R (R Z1364 u31 31) u59 59),Z2329,Z3683⟩,⟨(R u15 Z632 15),(R u98 Z1735 98),Z2690,Z3878⟩,⟨Z936,Z1955,Z2978,Z4044⟩⟩,⟨⟨Z261,Z1202,(R Z2193 u59 59),Z3500⟩,⟨Z488,Z1404,(R Z2380 u109 109),Z3758⟩,⟨(R u94 Z716 94),Z1792,Z2767,(R (R Z3908 u45 45) u109 109)⟩,⟨(R u18 Z974 18),Z2016,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4068⟩⟩,⟨⟨(R u15 Z315 15),Z1235,Z2229,Z3560⟩,⟨Z532,(R (R Z1473 u31 31) u61 61),Z2479,Z3803⟩,⟨(R u15 Z783 15),(R u98 Z1838 98),(R u127 (R u119 Z2846 119) 127),Z3935⟩,⟨Z1038,Z2042,(R u63 Z3265 63),(R (R Z4114 u45 45) u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
