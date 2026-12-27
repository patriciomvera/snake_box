import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2441957 : Store4 := (node (node (node (node (node (lf 2113554) (lf 14832738461) (lf 2113554) (lf 2113554)) (node (lf 10805813401) (lf 13577380161132188991568) (lf 10805813401) (lf 10805813401)) (node (lf 101167352135830) (lf 3227941) (lf 101167352135830) (lf 101167352135830)) (node (lf 7181279307) (lf 136349911810076) (lf 7181279307) (lf 7181279307))) (node (node (lf 14026907785) (lf 16242229475) (lf 14026907785) (lf 14026907785)) (node (lf 1400875) (lf 1666395090623021106) (lf 1400875) (lf 1400875)) (node (lf 16711622809) (lf 3342667) (lf 16711622809) (lf 16711622809)) (node (lf 7583965261) (lf 1966192) (lf 7583965261) (lf 7583965261))) (node (node (lf 204823) (lf 136905372803303) (lf 204823) (lf 204823)) (node (lf 62126769446957) (lf 13872528070709319761976) (lf 62126769446957) (lf 62126769446957)) (node (lf 4362575901) (lf 3482023) (lf 4362575901) (lf 4362575901)) (lf 5973385299)) (node (node (lf 3959660571) (lf 1941613) (lf 3959660571) (lf 3959660571)) (node (lf 133603213631667) (lf 8658034801) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745097) (lf 3506559) (lf 1745097) (lf 1745097)) (lf 5973385241))) (node (node (node (lf 9799024774) (lf 14967054497) (lf 9799024774) (lf 9799024774)) (node (lf 1581217) (lf 132507192074449) (lf 1581217) (lf 1581217)) (node (lf 35737953558569) (lf 3424567) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315497035) (lf 105565599039546) (lf 7315497035) (lf 7315497035))) (node (node (lf 1812111379) (lf 1612345298024710182) (lf 1812111379) (lf 1812111379)) (node (lf 15772115115) (lf 134156727894194) (lf 15772115115) (lf 15772115115)) (node (lf 103916399583387) (lf 3490135) (lf 103916399583387) (lf 103916399583387)) (node (lf 16174948557) (lf 136354877866086) (lf 16174948557) (lf 16174948557))) (node (node (lf 100615582834823) (lf 136355549880550) (lf 100615582834823) (lf 100615582834823)) (node (lf 1974449) (lf 7852630109) (lf 1974449) (lf 1974449)) (node (lf 35738222010417) (lf 3424633) (lf 35738222010417) (lf 35738222010417)) (lf 16443416787)) (node (node (lf 102265051635858) (lf 7584194637) (lf 102265051635858) (lf 102265051635858)) (node (lf 1466517) (lf 3293443) (lf 1466517) (lf 1466517)) (node (lf 598087) (lf 102264782405656) (lf 598087) (lf 598087)) (lf 16711885013))) (node (node (node (lf 891803995751907463) (lf 122060556337312) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 15503646887) (lf 1085498367919587504) (lf 15503646887) (lf 15503646887)) (node (lf 66524816023593) (lf 3350935) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906480331) (lf 136351925076026) (lf 15906480331) (lf 15906480331))) (node (node (lf 12013723795) (lf 1071984270166999238) (lf 12013723795) (lf 12013723795)) (node (lf 4094042157) (lf 8121131123) (lf 4094042157) (lf 4094042157)) (node (lf 103366643761306) (lf 3514795) (lf 103366643761306) (lf 103366643761306)) (lf 1974481)) (node (node (lf 48930482233367) (lf 1925227) (lf 48930482233367) (lf 48930482233367)) (node (lf 1378164162030886930) (lf 1711438234930348092) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 11806492703664571285536) (lf 3375485) (lf 11806492703664571285536) (lf 11806492703664571285536)) (lf 9003002018649834406036)) (node (node (lf 8117414157133615890572) (lf 15906717900) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2007225) (lf 3514795) (lf 2007225) (lf 2007225)) (node (lf 14027399367) (lf 131951596797976) (lf 14027399367) (lf 14027399367)) (lf 14564270233))) (node (node (node (lf 13624369291) (lf 63229100089443) (lf 13624369291) (lf 13624369291)) (node (lf 7046766631) (lf 1990771) (lf 7046766631) (lf 7046766631)) (node (lf 136902151184567) (lf 3178821) (lf 136902151184567) (lf 136902151184567)) (node (lf 663627) (lf 131954281152576) (lf 663627) (lf 663627))) (node (node (lf 14161436819) (lf 1908841) (lf 14161436819) (lf 14161436819)) (node (lf 15973351594) (lf 16712114389) (lf 15973351594) (lf 15973351594)) (node (lf 35738222026781) (lf 3391851) (lf 35738222026781) (lf 35738222026781)) (lf 1522279351851835410)) (node (node (lf 7969714099905612644488) (lf 130307900137643) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824083) (lf 1949918) (lf 12550824083) (lf 12550824083)) (node (lf 106115489988768) (lf 3383707) (lf 106115489988768) (lf 106115489988768)) (lf 188022394503190)) (node (node (lf 2214830105) (lf 1974511) (lf 2214830105) (lf 2214830105)) (node (lf 1396146674501730326) (lf 3359007) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 15638077641) (lf 105563585773596) (lf 15638077641) (lf 15638077641)) (lf 6241820701)))) (node (node (node (node (lf 1138823) (lf 14967087321) (lf 1138823) (lf 1138823)) (node (lf 1319069) (lf 13577380161132188991536) (lf 1319069) (lf 1319069)) (node (lf 101167352037526) (lf 3309861) (lf 101167352037526) (lf 101167352037526)) (node (lf 181426532745291) (lf 1490998) (lf 181426532745291) (lf 181426532745291))) (node (node (lf 114361021759628) (lf 16242262243) (lf 114361021759628) (lf 114361021759628)) (node (lf 58827831877675) (lf 134706483585203) (lf 58827831877675) (lf 58827831877675)) (node (lf 33539064487963) (lf 3490127) (lf 33539064487963) (lf 33539064487963)) (node (lf 7583965257) (lf 1982578) (lf 7583965257) (lf 7583965257))) (node (node (lf 3691175955) (lf 132506789404873) (lf 3691175955) (lf 3691175955)) (node (lf 62126769446953) (lf 136905574121688) (lf 62126769446953) (lf 62126769446953)) (node (lf 12953559227) (lf 3424627) (lf 12953559227) (lf 12953559227)) (lf 6241853525)) (node (node (lf 3959644179) (lf 7584194667) (lf 3959644179) (lf 3959644179)) (node (lf 133603213598867) (lf 8657969217) (lf 133603213598867) (lf 133603213598867)) (node (lf 1745101) (lf 3539327) (lf 1745101) (lf 1745101)) (lf 8120901705))) (node (node (node (lf 11208417415) (lf 14966988961) (lf 11208417415) (lf 11208417415)) (node (lf 19596148776) (lf 132507057856721) (lf 19596148776) (lf 19596148776)) (node (lf 35737953558553) (lf 3522871) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241787981) (lf 1523770) (lf 6241787981) (lf 6241787981))) (node (node (lf 3422773267) (lf 128108608643271) (lf 3422773267) (lf 3422773267)) (node (lf 15771984011) (lf 134156727763122) (lf 15771984011) (lf 15771984011)) (node (lf 102816351084699) (lf 3539287) (lf 102816351084699) (lf 102816351084699)) (node (lf 16174948553) (lf 131957099724906) (lf 16174948553) (lf 16174948553))) (node (node (lf 83573018345606) (lf 131957033582792) (lf 83573018345606) (lf 83573018345606)) (node (lf 16174817457) (lf 7852630077) (lf 16174817457) (lf 16174817457)) (node (lf 35737953509409) (lf 3449251) (lf 35737953509409) (lf 35737953509409)) (lf 14832836821)) (node (node (lf 102265051635850) (lf 7584194605) (lf 102265051635850) (lf 102265051635850)) (node (lf 2007219) (lf 3326211) (lf 2007219) (lf 2007219)) (node (lf 843847) (lf 105563317338136) (lf 843847) (lf 843847)) (lf 14564368537))) (node (node (node (lf 13490135177) (lf 122060287901856) (lf 13490135177) (lf 13490135177)) (node (lf 15503515783) (lf 1085498367919390896) (lf 15503515783) (lf 15503515783)) (node (lf 66524816023577) (lf 3375425) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906513101) (lf 1572928) (lf 15906513101) (lf 15906513101))) (node (node (lf 14161207443) (lf 1071984270166999206) (lf 14161207443) (lf 14161207443)) (node (lf 7315267629) (lf 8121131093) (lf 7315267629) (lf 7315267629)) (node (lf 102816283967642) (lf 3309923) (lf 102816283967642) (lf 102816283967642)) (lf 1728595)) (node (node (lf 48932092911641) (lf 1630362445917470762) (lf 48932092911641) (lf 48932092911641)) (node (lf 12550856883) (lf 1711438234393477180) (lf 12550856883) (lf 12550856883)) (node (lf 11806492703664302850080) (lf 3391869) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 5973368903)) (node (node (lf 221207) (lf 16108069068) (lf 221207) (lf 221207)) (node (lf 2007229) (lf 3547567) (lf 2007229) (lf 2007229)) (node (lf 14564270279) (lf 136349643374616) (lf 14564270279) (lf 14564270279)) (lf 16711884953))) (node (node (node (lf 13624500363) (lf 194621209395299) (lf 13624500363) (lf 13624500363)) (node (lf 3825606697) (lf 64329148424243) (lf 3825606697) (lf 3825606697)) (node (lf 136901614297241) (lf 3227973) (lf 136901614297241) (lf 136901614297241)) (node (lf 614471) (lf 136352327729216) (lf 614471) (lf 614471))) (node (node (lf 10537345173) (lf 66528037642343) (lf 10537345173) (lf 10537345173)) (node (lf 15973351590) (lf 13872528070710125199448) (lf 15973351590) (lf 15973351590)) (node (lf 4362575931) (lf 3457387) (lf 4362575931) (lf 4362575931)) (lf 14228807826)) (node (node (lf 7969822190145161560200) (lf 1071986469458690250) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16308986035) (lf 1056889) (lf 16308986035) (lf 16308986035)) (node (lf 106115221553312) (lf 3408255) (lf 106115221553312) (lf 106115221553312)) (lf 188021991850006)) (node (node (lf 4362346525) (lf 16040943847) (lf 4362346525) (lf 4362346525)) (node (lf 1396146124410372118) (lf 3490079) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15638143177) (lf 1277980) (lf 15638143177) (lf 15638143177)) (lf 6241755165)))) (node (node (node (node (lf 1204359) (lf 14967087313) (lf 1204359) (lf 1204359)) (node (lf 1319065) (lf 13577380161132188794928) (lf 1319065) (lf 1319065)) (node (lf 100617260679318) (lf 3244331) (lf 100617260679318) (lf 100617260679318)) (node (lf 13691871370) (lf 126456051843126) (lf 13691871370) (lf 13691871370))) (node (node (lf 114361021759624) (lf 1612345848116297798) (lf 114361021759624) (lf 114361021759624)) (node (lf 163834346438699) (lf 133605898215603) (lf 163834346438699) (lf 163834346438699)) (node (lf 1414163272303001642) (lf 3342675) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 16174948557) (lf 2031736) (lf 16174948557) (lf 16174948557))) (node (node (lf 450583) (lf 136904835915977) (lf 450583) (lf 450583)) (node (lf 1581233) (lf 136905573990584) (lf 1581233) (lf 1581233)) (node (lf 12685107357) (lf 3252619) (lf 12685107357) (lf 12685107357)) (lf 14564368595)) (node (node (lf 102814874558611) (lf 7315742797) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515699) (lf 3162371) (lf 1515699) (lf 1515699)) (node (lf 14228750536) (lf 85772107743256) (lf 14228750536) (lf 14228750536)) (lf 5973286937))) (node (node (node (lf 13355901063) (lf 122060556402896) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 132507057856689) (lf 1368103) (lf 1368103)) (node (lf 66524816023607) (lf 3391803) (lf 66524816023607) (lf 66524816023607)) (node (lf 14027432139) (lf 126456320278586) (lf 14027432139) (lf 14027432139))) (node (node (lf 5570256915) (lf 128108608643239) (lf 5570256915) (lf 5570256915)) (node (lf 128655344099466) (lf 133605831098546) (lf 128655344099466) (lf 128655344099466)) (node (lf 103366643826858) (lf 3244381) (lf 103366643826858) (lf 103366643826858)) (node (lf 1712329) (lf 136355146301546) (lf 1712329) (lf 1712329))) (node (node (lf 100065759912082) (lf 136355080093896) (lf 100065759912082) (lf 100065759912082)) (node (lf 1466419) (lf 1711438234930479196) (lf 1466419) (lf 1466419)) (node (lf 11806492703664571351088) (lf 3539321) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 16443449557)) (node (node (lf 102264984453258) (lf 7315497005) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548473) (lf 3449251) (lf 1548473) (lf 1548473)) (node (lf 13423403142) (lf 1245208) (lf 13423403142) (lf 13423403142)) (lf 136903762026649))) (node (node (node (lf 10403029131) (lf 120960776274080) (lf 10403029131) (lf 10403029131)) (node (lf 127005875298439) (lf 1085498367650955440) (lf 127005875298439) (lf 127005875298439)) (node (lf 12416639129) (lf 3522881) (lf 12416639129) (lf 12416639129)) (node (lf 15906611405) (lf 126456722931776) (lf 15906611405) (lf 15906611405))) (node (node (lf 12013756563) (lf 1071984270166769830) (lf 12013756563) (lf 12013756563)) (node (lf 11879669927) (lf 136905641320661) (lf 11879669927) (lf 11879669927)) (node (lf 1548349) (lf 3424615) (lf 1548349) (lf 1548349)) (lf 7718215763)) (node (node (lf 84628054252200188107210772) (lf 1630362445917274154) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12282388627) (lf 3129472) (lf 12282388627) (lf 12282388627)) (node (lf 106115490054320) (lf 3416479) (lf 106115490054320) (lf 106115490054320)) (lf 188022394601542)) (node (node (lf 157232310468630) (lf 16175194347) (lf 157232310468630) (lf 157232310468630)) (node (lf 31339772796951) (lf 3383707) (lf 31339772796951) (lf 31339772796951)) (node (lf 15638012103) (lf 100066027552796) (lf 15638012103) (lf 15638012103)) (lf 136903761928345))) (node (node (node (lf 10537246859) (lf 133606435250403) (lf 10537246859) (lf 10537246859)) (node (lf 3288670217) (lf 63228563054643) (lf 3288670217) (lf 3288670217)) (node (lf 12953526425) (lf 3293509) (lf 12953526425) (lf 12953526425)) (node (lf 183623811153990) (lf 1884262) (lf 183623811153990) (lf 183623811153990))) (node (node (lf 1237015) (lf 66528037642313) (lf 1237015) (lf 1237015)) (node (lf 15973302438) (lf 13872528070710125199416) (lf 15973302438) (lf 15973302438)) (node (lf 4094124061) (lf 3375473) (lf 4094124061) (lf 4094124061)) (lf 16242073746)) (node (node (lf 1269787) (lf 1071986469458690218) (lf 1269787) (lf 1269787)) (node (lf 16308920467) (lf 1056881) (lf 16308920467) (lf 16308920467)) (node (lf 178126521466952) (lf 3441023) (lf 178126521466952) (lf 178126521466952)) (lf 1777753)) (node (node (lf 4362346521) (lf 1958123) (lf 4362346521) (lf 4362346521)) (node (lf 100617327796375) (lf 3522847) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638012041) (lf 126454307012636) (lf 15638012041) (lf 15638012041)) (lf 1567303803253391388)))) (node (node (node (node (lf 1204363) (lf 14967054545) (lf 1204363) (lf 1204363)) (node (lf 12953329817) (lf 13577380161131920359472) (lf 12953329817) (lf 12953329817)) (node (lf 1515577) (lf 3309875) (lf 1515577) (lf 1515577)) (node (lf 6241755211) (lf 128655075131446) (lf 6241755211) (lf 6241755211))) (node (node (lf 1204243) (lf 1612345848116068390) (lf 1204243) (lf 1204243)) (node (lf 12550758539) (lf 134156727894226) (lf 12550758539) (lf 12550758539)) (node (lf 1414163272303001626) (lf 3424599) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1712333) (lf 128658296356966) (lf 1712333) (lf 1712333))) (node (node (lf 100615582834835) (lf 136905372803273) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174817457) (lf 136904768684216) (lf 16174817457) (lf 16174817457)) (node (lf 1581121) (lf 3375481) (lf 1581121) (lf 1581121)) (lf 14832804051)) (node (node (lf 102814874558603) (lf 7315742765) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548467) (lf 3187075) (lf 1548467) (lf 1548467)) (node (lf 1630279) (lf 100065759117336) (lf 1630279) (lf 1630279)) (lf 8120901657))) (node (node (node (lf 13356032135) (lf 122060556402848) (lf 13356032135) (lf 13356032135)) (node (lf 12282290311) (lf 1085498367919587536) (lf 12282290311) (lf 12282290311)) (node (lf 35737953443865) (lf 3522875) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832738507) (lf 128655343566906) (lf 14832738507) (lf 14832738507))) (node (node (lf 10403111059) (lf 128108608413863) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 2007157) (lf 3288703019) (lf 3288703019)) (node (lf 103366643826842) (lf 3318163) (lf 103366643826842) (lf 103366643826842)) (node (lf 16174948553) (lf 136355548954736) (lf 16174948553) (lf 16174948553))) (node (node (lf 100065759912070) (lf 136355549880520) (lf 100065759912070) (lf 100065759912070)) (node (lf 63225878470707) (lf 1711438234930479164) (lf 63225878470707) (lf 63225878470707)) (node (lf 11806492703664571351072) (lf 3187075) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 16443482325)) (node (node (lf 8117414157133615939732) (lf 132507057873101) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515669) (lf 3482023) (lf 1515669) (lf 1515669)) (node (lf 7047159881) (lf 126454038577176) (lf 7047159881) (lf 7047159881)) (lf 16711885001))) (node (node (node (lf 11476885643) (lf 1859683) (lf 11476885643) (lf 11476885643)) (node (lf 126456052375686) (lf 1085497268139327664) (lf 126456052375686) (lf 126456052375686)) (node (lf 16711622839) (lf 3547567) (lf 16711622839) (lf 16711622839)) (node (lf 15906480269) (lf 128655746220096) (lf 15906480269) (lf 15906480269))) (node (node (lf 14161240211) (lf 1071983720075411622) (lf 14161240211) (lf 14161240211)) (node (lf 11812552870) (lf 16712114419) (lf 11812552870) (lf 11812552870)) (node (lf 35738222026797) (lf 3457383) (lf 35738222026797) (lf 35738222026797)) (lf 7718199315)) (node (node (lf 84628054252200188107210760) (lf 130307900334251) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16308953267) (lf 1958111) (lf 16308953267) (lf 16308953267)) (node (lf 106115490054304) (lf 3359103) (lf 106115490054304) (lf 106115490054304)) (lf 188022394601494)) (node (node (lf 1318945) (lf 16175194343) (lf 1318945) (lf 1318945)) (node (lf 1396146674501828630) (lf 3490073) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 14564335817) (lf 102265050841116) (lf 14564335817) (lf 14564335817)) (lf 1810525))) (node (node (node (lf 13758603405) (lf 15705358563) (lf 13758603405) (lf 13758603405)) (node (lf 7046832169) (lf 1666395641519816786) (lf 7046832169) (lf 7046832169)) (node (lf 16711688377) (lf 3342661) (lf 16711688377) (lf 16711688377)) (node (lf 1712209) (lf 1917034) (lf 1712209) (lf 1712209))) (node (node (lf 1677910035) (lf 66528037642281) (lf 1677910035) (lf 1677910035)) (node (lf 1450033) (lf 13872528070710125068344) (lf 1450033) (lf 1450033)) (node (lf 4362575917) (lf 3457393) (lf 4362575917) (lf 4362575917)) (lf 1744981)) (node (node (lf 1946378259) (lf 1071985919098699946) (lf 1946378259) (lf 1946378259)) (node (lf 102816619585683) (lf 1056833) (lf 102816619585683) (lf 102816619585683)) (node (lf 1679561) (lf 3473791) (lf 1679561) (lf 1679561)) (lf 8120901717)) (node (node (lf 10805813401) (lf 1958119) (lf 10805813401) (lf 10805813401)) (node (lf 101167352135846) (lf 3178789) (lf 101167352135846) (lf 101167352135846)) (node (lf 8560262142083443769480) (lf 131951865233436) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 14832803997)))))
set_option maxRecDepth 65536 in
private def p2441957 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4189835905f1 0xec61ac831285f3 0x4ba18ac2f30629 0xd2c1a443b380ba) (w 0xed610e82308693 0xb521dbc23b0575 0xd5a17ac2f506ae 0xcbc18143b986b2)) (q (w 0xc0e0ae808b063a 0x8a4177c2ef066d 0xcde1dc83468453 0x41c08043b985aa) (w 0xd5c1ac833c8777 0xbf21acc2d5050e 0x2a405e43bd85e6 0x1240478102877f))) (q (q (w 0xf0e1b082d48783 0xf1616a82f306c5 0x24c11a42fd85fa 0xece09a83b2878f) (w 0x57419683450635 0x6ac10941fd83fa 0xc8e19883228637 0xc32176c2ed0611)) (q (w 0xd7416a430986aa 0xcb61e2830a861b 0x1a6035800700d1 0xd4a035c34b064d) (w 0xbc417d432786aa 0xbee08d810085e3 0x2f21aec31902b9 0x31c0aa43c5814e)))) (q (q (q (w 0xf2604880ba82ab 0xd5a1e5c0910179 0xd5e16a81510762 0x9321d8c2d70789) (w 0xf16149829102f2 0x4021b0c33106c1 0xa5206fc04701be 0x9ca1e6c17702f6)) (q (w 0x2fc05d43cf8326 0xd0e1a5834287a3 0xf4e07280ed025d 0xbfc1a7c34f05c9) (w 0xe5a1eac08b0002 0x21ebc3ad021a 0xc3a172c2e705ca 0x6412f42e785e6))) (q (q (w 0xd0419d4019802e 0xc3e1aa833885e7 0x89219cc2e70249 0x98c169433b8472) (w 0xf6e131828487b3 0xde219ac34b0669 0x7bc0b2413d827a 0xb0c07882c68697)) (q (w 0xf7e0f382be87bb 0xf861ca8219072d 0x2f21f1c24b0585 0x3b40ac40bd8156) (w 0xd3c18c43e582b6 0x59218cc15d0002 0x38408241ab8356 0xf9e0708132869f))))) (q (q (q (q (w 0x1d21f4c1cf054d 0x38415643eb8082 0xfbe06a810087db 0xcde16a8337057d) (w 0x5040a743f18562 0xd7c16a43f385be 0x5921a0c34106bf 0xd2a0f8c1f103d6)) (q (w 0x6940d5434b83d2 0x3ac079812c8357 0xfde030807487eb 0x1d2196c32d01ed) (w 0xd6c16a43f985fa 0xd4e1a9835506b7 0x76416a83610651 0xb321b0c16b06ab))) (q (q (w 0xc7c0ae42cd86a6 0xd4e0228354863f 0xd8a194c3310651 0xc5c18542e785ce) (w 0xc5e04381568617 0xa0419fc341067d 0xd5613a82d88683 0xb021fdc04500e9)) (q (w 0x8ec11242c18772 0xff601981008773 0xffe11b800d0209 0x1006119800f02d9) (w 0x93c11844038462 0x101e079812e880b 0xaaa204c2410585 0x572205c2b701ae)))) (q (q (q (w 0x3ac156415d863a 0x6a4149431d854e 0x7b60f682c48353 0x3da173c2e705a9) (w 0xb9c093440d808a 0x40400580fe824f 0xede17083b685cf 0x2174c2e90001)) (q (w 0xbfc045400185d6 0x22e180808a85d7 0xbda16ac36305a9 0xd1404542f78662) (w 0xba619782e88117 0x20aec32f02b9 0x9f405e40018622 0x78c0ef815c817b))) (q (q (w 0xbfe01c81ba82bb 0xaa2180c139029d 0xbd418942ff85fe 0xcbe19f82848623) (w 0xfa2174c2e9060d 0x7241564307838e 0x9dc16c41c98552 0xa3e138828e8663)) (q (w 0x40a19fc0330375 0x20c1084345812a 0x54a1b1c201034e 0x419243e98622) (w 0xcbe131832e881f 0x56605f813502b1 0x75a188c311029d 0x9a418144118082)))))) (q (q (q (q (q (w 0x4ec1ab426b84d6 0xa1c04d82bc8607 0x9ec1da4413847e 0x105610e831c876b) (w 0x67220bc21d04b5 0x6e20c3c18b030e 0x32c0ad418b881e 0x60e0c1819c8197)) (q (w 0x106611b81750465 0x106e09980e70261 0x75220ec1ab0421 0x30c0a6441f82d6) (w 0xb44159826b0222 0x9a4140411185a6 0x90c14742698342 0x3fa147c15f04ee))) (q (q (w 0xc1405242b381c2 0x394081408b8116 0x5cc20140a5820a 0x91c1ee43058462) (w 0x108609d814e848f 0xf72211c13b02a1 0xd0c14f442582f2 0x86419d429f861a)) (q (w 0x45c162442782d6 0x514069812e8853 0x10a615b84288857 0x4ba024c0490689) (w 0x36c155434581c2 0xbfc153442d856e 0x10be15c82c485ff 0x3da203c0eb080d)))) (q (q (q (w 0x3cc0ab429b8536 0x1012219c2c50863 0x2a40994435843a 0x10e610e825e886f) (w 0x8fe11e823f04d5 0x59221dc0630001 0xa9a21ec20103fe 0x6ea0e6c1cd038a)) (q (w 0x32405d443f838a 0x7160e2833e8883 0x61219fc0db0259 0x110e12f825d0322) (w 0x105a222c0e3025d 0x92c1ee441784e6 0xc60188008888f 0x2e2053c0a70835))) (q (q (w 0x244081444984f2 0x8d60bd82348897 0x97a226c0e50589 0xbfa0c8c25d0322) (w 0xb7414041cd839a 0xaa40e6844c84bf 0x644139825c839b 0x4ec19c82d4889b)) (q (w 0x2dc13f80968673 0x3c4154444f8172 0x114e13e80b888a3 0xa4414a819304e1) (w 0x115e20c816c88ab 0xe5222cc21d046d 0x874119445b82d6 0x117e01b82aa88bb))))) (q (q (q (q (w 0xa520e3c1c70375 0x9f422144618356 0x9f41df44638152 0x1112232c00b077f) (w 0x24c05d444588be 0x69c0d6816488bf 0xb5c00580ba834f 0xfd400b812e88cf)) (q (w 0xa0a1fac0eb01e6 0x4c02c44698476 0x5840d5828e80b3 0x90413b829088d7) (w 0xa5c13b824c8523 0x6ac10642978526 0xb741318340841b 0x11b60bd824e8683))) (q (q (w 0x11be0b680050375 0x11c60c2800302d9 0x11ce137824302c9 0x8a610c822906bd) (w 0xf2a23ac0eb01fd 0x9fc16c43cb84fe 0x11e613e82d888ef 0xc6a23dc0ab0171)) (q (w 0x16a18dc15f03e2 0x5f402d447d8076 0x108a02dc24d02f6 0xb741ed417b85be) (w 0xf6616e83d882fb 0xfc21edc27d08f5 0xb8420943f185b6 0x134002804e8827)))) (q (q (q (w 0x97400d8184809b 0xb74134401b84b6 0x38e0718444809f 0x10d212ec27b082d) (w 0xb7c181426984f6 0xce616f83388607 0x1002052c08f0149 0x25a200c3b5043a)) (q (w 0x9c2117c00f045e 0x9e416c427182be 0x2b605680b885b3 0x93220bc08d0175) (w 0xdc156424d84e2 0x8cc20c824e84e3 0xc1e18382fe8467 0xe9e1d3823b0759))) (q (q (w 0x4ba211c457046d 0x2a4229402f805e 0x111602f8000886b 0x402229c0e10259) (w 0x2ea22bc00b01a6 0x5dc163447f811e 0x93422a448182f2 0x115604880fe849b)) (q (w 0x9ac11f81e30575 0x33c07b426b85b6 0x35606a80fe81ef 0xe72241c06106f5) (w 0xc05644858432 0x1140208366815b 0x42c03e814e86cf 0xfd40178008890f))))))) (q (q (q (q (q (q (w 0x3fc080800b01e6 0xdba017c0eb01e2 0x384155436f80fa 0x36606c812e87eb) (w 0xa0e15e82cb0505 0xb12165c2f304a5 0x11cc149448983e6 0x12360d882928917)) (q (w 0x69a247c0bf0171 0x1246109820f03fe 0x6ea249c36303e2 0x2da24ac2ad0392) (w 0x47c16240b7811a 0x69c1094497856e 0x10740f4820e8933 0x8440f581a683d3))) (q (q (w 0x47418b449b841e 0xf340ca8164823b 0x18c17241958526 0x10c172406385d6) (w 0x84c100834a8087 0x9d414943178422 0x6560e5819484eb 0x89a0e5c21d0845)) (q (w 0x6bc14a4227811a 0x7d416341af8486 0x3fa0fac11b048a 0x83a149c0e701da) (w 0x21424d43cd8696 0x7fc0d583168937 0x127e08a847c893b 0x342250c10d06e9)))) (q (q (q (w 0x24421140d185d2 0x105e05f841685d3 0x106a015c02b01a1 0xa940e640d18152) (w 0x50c0aa42a38546 0x128e08a8100854b 0x33409344a581a6 0x2340838102894f)) (q (w 0x12a602283828207 0xe001800500d9 0x12ae08080470929 0xee2221c2d70885) (w 0xadc16244ad82d6 0x9bc0d444af8242 0x36c09741a985ae 0xe06250838084df))) (q (q (w 0xc62134c15f04d1 0x3cc15441b5836a 0x8ec160431981ce 0xfbe02383ee8943) (w 0xe821fbc3f706f5 0x9ec21c44b187b2 0x6be13b81ae8873 0xf2213bc27b0801)) (q (w 0xb84234427f84fe 0x100603f84928793 0x1092088c2e30221 0xb74197417782ee) (w 0x83c0f5841c865f 0x7640b5839c83d7 0x93612683c4841f 0x2241e2c0c507c9))))) (q (q (q (q (w 0xf9606383e4883b 0x932062c0c502b5 0x44c1ef424d84f2 0xe601c83fc884b) (w 0x6d201ac03504e1 0x90418241b5836e 0xc16258839e84e3 0xb7616d82dd075d)) (q (w 0xdea0acc15907b1 0x1e41b543af80f6 0x1f41b2407986f2 0xe4c09d830486f3) (w 0x5660ac817c860b 0xde20bec2b70811 0x3240d7437980f6 0x1e61bc8078835f))) (q (q (w 0x221bcc2df0725 0xd1400b83d980ca 0x19c1ec401788a6 0xf66247815280cf) (w 0xbfa1fec11f085d 0xd2c1fe4409856e 0xa4414a819308c2 0x47c15241938482)) (q (w 0x2ec0c98097015a 0x694145801a812f 0x64e10482c4815b 0x5540ad80f306aa) (w 0xb6204bc11f012e 0x4640aa80f30326 0x25e0638279012e 0x4660a880bf04fd)))) (q (q (q (w 0x55608b84750589 0x1d20cac1950425 0xa601f80550052 0xbd418a83510221) (w 0xfe16f813b05aa 0x15604281f10429 0x1d616b809507fd 0x100a042c0f108e9)) (q (w 0xfdc1c541118482 0x6a104c2fd034b 0x8c20c6c25b031a 0x56a0b8c40302e2) (w 0x79c20842318112 0x9fe1e7818c8483 0xecc145c07d07d5 0x1f418a83bd029e))) (q (q (w 0xa9619481da8523 0x2e201ac0350929 0x39c15542fd85ae 0x10f402a40e781e6) (w 0x8c01281970026 0xc6c21e81ea8047 0x65e01b81ba804b 0x36c18c8035025d)) (q (w 0x2a413e83d8806b 0x96040802483d7 0x38c06d81c70555 0x4b4054821e81c7) (w 0x68c0d0831e838f 0x27405883d48343 0xa602b81530052 0x110a02bc2b10599)))))) (q (q (q (q (q (w 0x1ec180409d843a 0xc6603d837e8603 0x53a082c0d30209 0x34c07f40298052) (w 0xd561bc835a8637 0x7621bfc3af0725 0x50c08e43b38952 0x76c0e081b8823b)) (q (w 0x10c17541b983b2 0x10c03183f88087 0x424021c14706f2 0xc4c0a88153026e) (w 0x4260a3837905ea 0x9fa02cc07f00b1 0x20c1e6413785ae 0x128a0a3c43d06c6))) (q (q (w 0x129c08041d981ae 0x7cc163427f807a 0x22406243638236 0xd2e1a582c6818b) (w 0xd1213fc27f07f1 0xd16070810101da 0x117204bc09706f1 0x4541f743cd84f6)) (q (w 0xb7e16f8420879f 0x2b21ecc11f06f1 0xb8c08c40ad8512 0xa0e17082828233) (w 0x1282144c3d905b9 0xb6c02b42e185c2 0x8e03f802280af 0xc2c1fd802b0819)))) (q (q (q (w 0xf9416e407f877a 0x79c17042db8112 0xb8e241838a85bb 0x6a044c0890195) (w 0x1bc03c40cb84e6 0x54038427380ee 0x113200ac06d00d2 0xd5c1c9406985ae)) (q (w 0xef608682de80db 0x95e13a82570891 0x9d609d814106ed 0x6a00ac01500dd) (w 0xb5c10a825b031e 0xf04004418f8426 0xe1212dc115079e 0xadc0e64377808a))) (q (q (w 0x89e11c8226870b 0x75c0ea816b06ed 0xb4c05982ea83ab 0x5460a8814f0136) (w 0x22e09280af0115 0x2be18b81ad028d 0xee2092c11b0911 0x97a18bc16b0432)) (q (w 0x12b41d2425f84c6 0x42c1c94377873a 0x12141cf43d986da 0x10941b643ef86ee) (w 0xfde1bc8393074a 0x9ba1fec27b08b1 0x50c19f43ff8286 0xcfe03e83728287))))) (q (q (q (q (w 0x11fa1b9c32903ad 0xcc1a24411817e 0x3841f68495006e 0x8ce04982328067) (w 0x31c22681430441 0xd16054827d086a 0xaa0cac1950421 0x9e422042118246)) (q (w 0x5660fb815887db 0x72a210c41d0725 0xb940a841cb84f6 0xb5417a831506a2) (w 0xff61fe83a282a3 0xdb40f3c1e70749 0x10be22883a2884b 0x85c14e82ad0745))) (q (q (w 0x6cc1b9429d8366 0xb6e16d8378855b 0xa261bc82890189 0x31c16d811f02b5) (w 0xb6c144809706f2 0xb02063c2d5012f 0x8f40d182870296 0x56e04b82f5067a)) (q (w 0x12a413f84a50715 0x68e04b83f9007a 0xc9418f81690371 0x1cc0a8844503f2) (w 0x17c0a0830d00d6 0xdb2039c299012e 0xf0c17883eb0346 0x9941694151812e)))) (q (q (q (w 0x41c0a8807303f6 0xd44189814107e6 0xe7c1bd809705ea 0x542039c37f0726) (w 0xdfc0a8c311020e 0xf9a0b4c0970726 0x103c0dc40a98152 0x12a4086807f0656)) (q (w 0xb8c02f80a90706 0x5ac0b4805d00c2 0xa640a0839d074a 0x17e039839306fe) (w 0xb8c054838103d5 0x1cc1c9837f00ba 0x1fe04b82f50626 0xf41ba81d906c9))) (q (q (w 0x1fc1fc83fb07d6 0xdfc02f83c305e2 0x3ac17d405f812e 0xf40208365024a) (w 0x54203fc09707f2 0xe4c1bf807f0282 0xfe202fc09700be 0x1fe04b84a906fe)) (q (w 0x1fc02e80d105c5 0x2a4171407f80e6 0x2a603f807300ba 0x17e054805f00fd) (w 0x2440e580d700e9 0x1d6039805f043a 0x8cc0b1828d0035 0xc741e682a30376)))))))) (q (q (q (q (q (q (q (w 0x1422f8093092a 0x113a03fc21d05ae 0x2ac202801b051a 0xbfc004816102c6) (w 0x87416b80eb01ba 0x732054c1cb045e 0x50610e80a901d6 0x9dc0b080eb05fd)) (q (w 0x32a0a0c21d0282 0xb5c13b846102be 0x9a40654151843a 0xa5a0b4c21d05ae) (w 0x5a4056824308e6 0x2d42048151045e 0x72424a8007013a 0x87403f81cb0282))) (q (q (w 0x17e039805f00ea 0x48424482b9034d 0x23407c838280e7 0xa1c05f845f0846) (w 0xc3419e82ed0742 0xd9c16b822305ea 0x440044075812e 0x8ac00e8021006e)) (q (w 0xaac038806f045a 0x82c102805f0552 0x7604b83588023 0x1bc139812f0411) (w 0x69c0e881bd006e 0x8140d883e30022 0x3bc072811f0416 0x45c1b3804d01da)))) (q (q (q (w 0x3c4161817900e6 0x6aa008c097040e 0x81c00882c50572 0xc6c048824a8043) (w 0x81c00882c70902 0xfec1c140378042 0x1d402e814b009b 0x92c07580f3025e)) (q (w 0x25c1e182f10472 0x741408261031a 0xb14039819f05ae 0x4416382390902) (w 0xe4c01b8021040e 0xe8404b82f5067a 0x8b41df40378042 0xb1c01b82230442))) (q (q (w 0xe3a01bc2070022 0x2ec116818d00c6 0xb5c145824b0682 0x2fc1e182f10902) (w 0xcf414080b304c2 0x8400e80c305ea 0x81c00882c70472 0xe4c1b68097033e)) (q (w 0x1cc01080370742 0x44162820b0862 0x4416282b7040e 0xe9c1d54011840e) (w 0x6b4008824e803b 0x4dc1cf40218362 0x5c41ce823b0682 0xb5c1d283a10042))))) (q (q (q (q (w 0x860d88011033e 0x60c0c381890599 0xc8c0ce80010642 0xe4a000c0970786) (w 0xb3c05f81490462 0xfc4083826b050a 0x104c0db800103a6 0x8741d182b1053e)) (q (w 0xd1c1a8833506ee 0xe8417a830d067a 0x69c0df8217074a 0x67c00881b10042) (w 0xbf2000c09704a2 0xbcc12980bf0142 0xe7c1af8263065e 0x40cf8021042e))) (q (q (w 0x60d883a1012e 0x4604d80cf0115 0xe8a010c21d0709 0x36c1d1403781ae) (w 0x1ce06e83a280df 0xe8a03ac2a90745 0xaac1d1407f854e 0x27610e83a28117)) (q (w 0x54a056c2990445 0x25c0a640b3812e 0x36e04b82be81af 0xaf206ec0970575) (w 0x25c16740ed812e 0x48604b82d081df 0xe8a070c0e10745 0x25c0a7412f856a)))) (q (q (q (w 0x50614c8220826f 0xcb20a4c31d0745 0xd3c1d1414d812e 0x54620583a2829f) (w 0xe8a0a9c09706a5 0xed41d14171882a 0x60e04b82f482f3 0xc320c3c097066d)) (q (w 0x25c1ad4189812e 0x67604b83c2831b 0xe8a0cfc09706bd 0x25c1fc41a38392) (w 0x6ae17f83a2834f 0xe8a0d6c4290745 0x25c11441b984ba 0x6f613b83a28377))) (q (q (w 0xf7a0dfc2b30745 0xfd41d141c9812e 0x73621683a28397 0x121a093c097024d) (w 0x25c1ab41d1812e 0x7ae24a83a283a7 0xe8a0fcc4390745 0x25c16041fb8956)) (q (w 0x5e00b83a2840b 0xe8a103c26f0745 0x25c1f442098546 0x87624b83a28417) (w 0xe8a110c0970601 0x25c0144035806a 0x88e04b83608053 0xe8a114c0970521)))))) (q (q (q (q (q (w 0x39c1d140e381c6 0x8ae18383a281cf 0xc42116c09704fd 0x25c036422f812e) (w 0x25e1ff83a280db 0xe8a0a1c1430745 0x5f41d140338066 0x8c625783a282fb)) (q (w 0xe8a0ecc1d90745 0x5a41d140a98152 0x17e02f83a282d3 0x3b2010c0210745) (w 0xabc09042338562 0x67c10c82ca847b 0x92e0c183128487 0x15602a80010935))) (q (q (w 0x8c206bc24b01ad 0x334045424b83e6 0x1fe0d9807e849f 0x8ba12ec0830921) (w 0x2fc0e942658276 0x5ce0b9823483a7 0x2b211ac2af049d 0x93e00484230156)) (q (w 0x5ce122817307b9 0x91a134c2a50339 0xf72088c11104e2 0x9d409e426b848a) (w 0x90e1318242827b 0x372116c1070459 0x9d41c440dd83ba 0x59c0ed413d827a)))) (q (q (q (w 0x62a0edc1b3007a 0x88c13481c1005a 0xc6a016c1a702d6 0x10320c5c11708ae) (w 0x42c0e8828b0246 0xb7c008817a8247 0xf4405940118276 0x24c1fe417b862a)) (q (w 0x74607581ea8383 0x5240f582090151 0x122c0b440a9813a 0x2d403980210346) (w 0x405480070886 0x5e404e827b08ee 0xff404881c107fa 0x6ac00381d08043))) (q (q (w 0x9ec0c881f9030a 0x11c40fc4007813a 0x584010827b0322 0x5c2003c09d000e) (w 0x6c0af807388de 0x2a6010809d04f6 0x9ec05481630035 0xa3405d401b813a)) (q (w 0x9ec0b681bd001e 0x58c0dc81610042 0x3e003801b04b2 0x1ce00780730041) (w 0x5d40dc80b508c1 0x27413d815f0832 0x1c00d82590042 0x362003c073001e))))) (q (q (q (q (w 0x514103400f828a 0xe4c03e836c8037 0x1ce08582648043 0x8ba00bc145002d) (w 0x174068409d845a 0x10041b840a987f6 0x3e032800e816b 0x10f2032c07d0169)) (q (w 0x53202cc21500b2 0x7a205ac187046a 0x95c10f40bb893a 0x52604683ec81b3) (w 0x54408b8039087d 0xa6c06d4039835a 0x6ec0f540db821a 0x82a07ec08d01fa))) (q (q (w 0xb5c20e80210822 0xdbc11d828282a3 0xc4c05980d7067e 0x10440c18347067a) (w 0xdac16e839a81af 0x10741d080d7072a 0x35e16b8107022a 0x5441b681130749)) (q (w 0x10741c980d70782 0x8408a804881af 0x4ec0c183130232 0x35c20e838b0742) (w 0x23c1f640d78842 0xf0206bc0d702a3 0x1b20afc0d70236 0x3a400a8273027a)))) (q (q (q (w 0x5540c982e70406 0x10741498085022e 0x57c06b8003000a 0x2940058467017e) (w 0x119405682368007 0xb5c0828095001a 0x2ca002c0950006 0x71410a807705f2)) (q (w 0x21402e808b01c6 0x119c05f82930856 0xf407084210002 0x2540df8107029e) (w 0x1074002805f0006 0x2e1f783a0800b 0xcc006c19f05de 0xc0c58005043e))) (q (q (w 0xc04783bf02a2 0xc4c16f838a8007 0xabc03f40058306 0xc6200ac3b7083e) (w 0x69a032c39900ca 0x15a036c12701ea 0xb5c23d407f83ee 0x42420b80fa810b)) (q (w 0x23e063830b019e 0x22e07880e50115 0xb1204ac1130841 0x3ba017c117005e) (w 0xd74175826d027e 0xe4c002810f05ca 0x9c0c18351083a 0x3ac080804b005e))))))) (q (q (q (q (q (q (w 0x77408b82c5055e 0x7840f28003084a 0x41c219400586da 0x48c07b80830726) (w 0xbc40d283830716 0xc2c0c18313033a 0xd9c21281dd018e 0x101c1624005800a)) (q (w 0xbc41f5402787a6 0x174013402f833a 0x7740028027805e 0x10ca002c36d084a) (w 0x1f403b8393023e 0xdb4002842503ba 0x140ee81ac800b 0xb41ce402f83ce))) (q (q (w 0x6840ac8392805b 0xe7c091843b042a 0xc2c24180830742 0xbc4189833d06a2) (w 0x31c0d3817d000e 0xe2c016819d0306 0x774020802f0706 0x79c00281e10002)) (q (w 0x12e066829c805f 0x7740f38027005d 0x5cc21e402786da 0x9c03b821500be) (w 0x77400281e70002 0x12c134402f85ae 0x8e41ca845b044a 0x23410e83dd005e)))) (q (q (q (w 0x624185833501f2 0x14403e814d018e 0x79c0d6838300a6 0xdb401381dd000a) (w 0xabc0d981ca800b 0xcac1a682410392 0x9e08980e10452 0x69c04f80b100c5)) (q (w 0x44c102820b045e 0x67415680b4805f 0xd1c15883f68097 0x1461d28183083a) (w 0xdba029c2230729 0xe2a04fc0530446 0x9e1c9802f004e 0x254013804b0705))) (q (q (w 0x9e0288005074a 0x104013807d0841 0x36c0eb4027883a 0xbe1a482ed00d6) (w 0x93a013c02706d9 0x41c1e5809101aa 0xca41898029041e 0x60c00182f705e2)) (q (w 0x10416b8393033a 0xc4c014404b800a 0x60c1ec82f705e2 0x12c1c98383033a) (w 0x9a002c0050082 0x532014c0050072 0xe4c091810b0056 0x69c17883130616))))) (q (q (q (q (w 0x1040ce8183018e 0x1601480050706 0xa60bd808d01f1 0x312002c0210009) (w 0xdb40028027023e 0xec406f8008800b 0x1416b817b020e 0x112c023824e8043)) (q (w 0x5ec08383cb0092 0x9e048800505ae 0xae1c9802f0749 0x552017c25b0009) (w 0x1408d82c7044e 0x1060a481ba8073 0x1082024c2d70881 0x212013c0c7004e))) (q (q (w 0xe2c0048303017e 0x260018005079e 0x118c0698019086d 0x241c9404b85ae) (w 0x2601381410096 0x1403480ab04b5 0xc16b82e8804f 0x146004804b815a)) (q (w 0x1060b58041073d 0xe2c0dd810305bd 0x5ac0c18313073e 0x1a6004839d0726) (w 0x24020c0410739 0x77401c406b80a2 0x1a401e822307de 0xe840b58189066a)))) (q (q (q (w 0x1ac0048051073a 0x11c07e80208073 0x2b400284a5073e 0xc1c9816b018e) (w 0xe40048051073a 0x324011848c8013 0x400282d7034a 0x24254819d05e2)) (q (w 0x8405483828043 0x86004819d05e2 0xc240c183130021 0x4341c94011831a) (w 0xd1c15880ed0706 0x8e400483a50306 0x2b423581110806 0x102011c2d70042))) (q (q (w 0xe2a010c0230042 0xe0c05483930022 0x240ce82f104a2 0xe4c047838a8023) (w 0x241c1804505ae 0x97c0b781b48047 0x6640c083b304d2 0x106c05082550336)) (q (w 0x174011839f04c6 0xcf41c1804507f6 0x63418783290306 0x441d0819d05e2) (w 0xba004c0090042 0xc2008c0c9010a 0x4542258455017a 0x8600180050122)))))) (q (q (q (q (q (w 0x440108141004d 0x85415880dc8043 0x100c21e83a50472 0x416b846b0222) (w 0x2340244023815a 0x8c1ce816b0376 0x8e1cf8183068e 0xd8a013c0210095)) (q (w 0xfbc0b582190676 0x8c1d08027073a 0x14010837f073e 0x240c4833500ee) (w 0x6a421e80548043 0xdfc00280c9035e 0x15c1d240278012 0x7dc21e8261048e))) (q (q (w 0x83c0ee8215031e 0xca403b80270282 0x841c18045033a 0x9e004837f0002) (w 0x7cc135843d0429 0x1fa017c001000a 0x7740768215047e 0xac08682b103be)) (q (w 0x60c1a38189074a 0x32a015c393008a 0xbc10a81410402 0x9c1d0802b03e6) (w 0x400282d706fe 0x24010838300ee 0xe7421383dc804f 0xe8401581f3005e)))) (q (q (q (w 0x9c1bf839f0046 0x400280210706 0x240c4833500ee 0x1404383c48013) (w 0x3fa004c0090043 0x140488115006e 0xc2c01440238012 0x2400d402785ae)) (q (w 0x3c21f82308053 0x3e0048005039a 0xd40378145038d 0x4341d2402b8012) (w 0x1140638393004e 0xbe01180278706 0x4841fd82110819 0x31c19382f10616))) (q (q (w 0x41c1578355033a 0x9141c1834b0586 0x7fc100816503ea 0xbc0f9821503ee) (w 0x2402f80810002 0x574199402f800a 0x13c10b821b002a 0xe840b5823b0772)) (q (w 0x560048391071a 0xc0c05f83db04b5 0x4400a8393000a 0xca419e8347066a) (w 0xbc0ce81830312 0x2401b401184a2 0x1421781fa802b 0x4410f80150012))))) (q (q (q (q (w 0x92a008c027005e 0x107400880050012 0x2400180168023 0x69c02e80288007) (w 0x440018383008a 0x1408e800900be 0x7c03840118022 0x7c40eb81b301ce)) (q (w 0x4004821503ba 0x1401d801100ee 0xa3c182838a802b 0x17c00081f7087a) (w 0x241aa8327000e 0x2400a805e800f 0x6741948045000e 0xf400a40078706))) (q (q (w 0x56004800503b2 0x127a003c023000d 0x4403b80050026 0x80c21e800900be) (w 0x17c00a800900be 0x560ce83290012 0x36402d80f10455 0x416b80c9052a)) (q (w 0xec003801100ee 0x5e004805f000a 0x11f40bf81db0115 0x5c124801300b2) (w 0x1dc00080050076 0x1c0ce83290022 0x2402f843d0406 0xea408680b4802f)))) (q (q (q (w 0x75402982230366 0x400b821503ba 0x1c0ce832900ee 0x2400a8383008a) (w 0x24002824b0022 0x19c04983ec800f 0x2402f80070036 0x65c045847c802b)) (q (w 0x1dc00480050036 0x7fc21e80130022 0x1c02f80050406 0xf1c03340058012) (w 0xb5c004801b08da 0x8540ee815302ce 0x1dc0008015000a 0x17c00380030706))) (q (q (w 0x17a000c0110012 0x400380090056 0x1c004805f001e 0xe19880018042) (w 0xb62002c00108f1 0x941b640078002 0x41c9837f00fa 0xe2c09d81188013)) (q (w 0x3e06383150742 0x3c008c3bd0705 0xe2c1d280c7062a 0x10041b6400f8006) (w 0x4007807d06fe 0x423b400f8726 0xe2c00883a48027 0x192008c0c7062a))))))))) (q (q (q (q (q (q (w 0x30c02140158002 0x88200bc1090182 0xc4c030813900da 0x99c129401b8306) (w 0x3041d0401f8146 0xc0c04d8063004a 0xb7c089836d05c6 0xe9400081830626)) (q (w 0x441c5813b013a 0x860fb823c8023 0xdba008c0110725 0x4403d837d0802) (w 0xf22007c001001e 0xedc17082c90296 0x9e0f1815a8047 0xfc0fe81c30045))) (q (q (w 0xd1c19e8027009e 0x241d0823b0306 0x4403d838b074a 0x7b2004c393001e) (w 0x4109400f825e 0x8e000820c8023 0x1002013c0010935 0x401240298002)) (q (w 0xae0008146804b 0x2ba017c0010931 0x40ca40318002 0xe600080ba806b) (w 0x22000c00104b9 0x20c018403b883a 0x1060bb8446807f 0xe2c20e80170725)))) (q (q (q (w 0x2641ea40178742 0xa840dd8225036e 0xe5c1f0845b003e 0x6341878335072a) (w 0x7e0c48343019e 0xce405f80a10171 0x1dc01840438606 0x5c20e837f0076)) (q (w 0x107400f8388802f 0x20c01c401f800a 0xc4c00b8137027a 0x9e402140478306) (w 0xe2c067801f002e 0xec01883ae8087 0x7e0218077003e 0x107400480470711))) (q (q (w 0x4f401080228087 0x940f98489001e 0x10c083810b06d2 0x60c1a8801f0012) (w 0x2600b841d0712 0x1cc1bd802506d9 0x2421080170036 0xdfc01c803a8013)) (q (w 0x5c0048077083a 0x6c406480348013 0xc00b400f84f2 0xbbc18b40038012) (w 0xc1c14009833e 0x120c09e809c802f 0x5c210841d007e 0xba00bc38b0076))))) (q (q (q (q (w 0x7cc0928027039e 0x1dc20e803100f2 0xc00b83830076 0x674194820e8007) (w 0x6e0688002802f 0xeb400e83d70465 0x760c18347070e 0xa00fc12b0005)) (q (w 0x4c40014021825a 0x9609980028047 0xa013c1290005 0x118c001402f814e) (w 0xd606980028063 0xa01cc41b0005 0x50c001403b812e 0x10e1a28002807f))) (q (q (w 0x3ea001c0330005 0xce1858045016e 0x6613e80190061 0xc2005c1410016) (w 0x660a08019005e 0x92017c11f0111 0xf401a81a700ba 0xf607980748063)) (q (w 0xe841ce8243073d 0x6c024c0a1008f 0x12c064824c8097 0xb200dc0390036) (w 0x6c016c383008a 0x674178804c8037 0xf601e80208097 0x6c025c05d0095)))) (q (q (q (w 0x13605080388037 0x11c007c077001d 0xe72027c0050036 0x2600e80150012) (w 0x2a00ac04d009d 0xbbc00d807707ca 0xe92005c015033e 0x6c005800f0012)) (q (w 0x77404f4009800a 0xe0c02280010052 0x6c01d800186fe 0x10bc0ab400b8012) (w 0xfc03b801f004e 0x24002821f0036 0x600d80010016 0x4050802f008d))) (q (q (w 0x12c01d80430072 0x4d40e980328013 0x31c0128023019a 0xe4c1c180470142) (w 0x1c02580090032 0x1040084009805a 0x24007800b80ee 0xd9c00b40098002)) (q (w 0x400481dd03e6 0x402480028003 0xd92001c005043e 0x1ec0f781f30056) (w 0xa004c00b00fa 0x14006400b800e 0x3401b803c801b 0x2c002821f0002)))))) (q (w 0xc41dd4005800e 0x107409a8393045e 0xc01080010006 0xc00483928007) (w 0x401a8005083a 0x13000e 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2441957 : (runProg 5 (evenMask 217) (s2441957,get4 s2441957 0) p2441957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h7 h15 h31 h43 h45 h55 h59 h61 h62 h79 h84 h86 h95 h103 h107 h109 h112 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u39 := (R (R (R Z4104 u45 45) u103 103) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u90 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have u72 := (R (R (R Z3908 u8 8) u45 45) u109 109)
  have u87 := (R (R (R Z4024 u23 23) u45 45) u109 109)
  have good : Claims4 f s2441957 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),(R u112 Z2370 112),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R u112 Z816 112),(R Z2880 u55 55),(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3491,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u39 Z1855 39),Z3959,(R u39 Z1855 39),(R u39 Z1855 39)⟩⟩,⟨⟨(R u72 Z392 72),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1023,(R (R Z2938 u59 59) u61 61),Z1023,Z1023⟩,⟨(R u90 Z1436 90),Z3670,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u39 Z2014 39),(R (R Z4129 u45 45) u109 109),(R u39 Z2014 39),(R u39 Z2014 39)⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z2678,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨Z1197,(R Z3096 u59 59),Z1197,Z1197⟩,⟨(R u62 Z1516 62),Z3830,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u34 Z2119 34)⟩,⟨⟨(R u15 Z621 15),Z2753,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1274,(R u63 Z3269 63),Z1274,Z1274⟩,⟨(R u98 Z1736 98),Z3885,(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R u43 Z2227 43)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u112 Z2468 112),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u112 (R u72 Z823 72) 112),Z2891,(R u112 (R u72 Z823 72) 112),(R u112 (R u72 Z823 72) 112)⟩,⟨Z1399,Z3575,Z1399,Z1399⟩,⟨(R u34 Z1911 34),Z4050,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z2620 u55 55) u59 59),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u87 Z1064 87),(R (R Z2960 u123 123) u125 125),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1481,Z3722,Z1481,Z1481⟩,⟨(R u72 Z2053 72),Z4156,(R u72 Z2053 72),(R u72 Z2053 72)⟩⟩,⟨⟨Z546,(R (R Z2695 u84 84) u114 114),Z546,Z546⟩,⟨(R u87 (R u72 Z1218 72) 87),(R u62 Z3194 62),(R u87 (R u72 Z1218 72) 87),(R u87 (R u72 Z1218 72) 87)⟩,⟨Z1617,Z3860,Z1617,Z1617⟩,(R u98 Z2151 98)⟩,⟨⟨(R (R Z667 u79 79) u109 109),(R u62 Z2767 62),(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z3325,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u43 (R u39 Z1751 39) 43),Z3924,(R u43 (R u39 Z1751 39) 43),(R u43 (R u39 Z1751 39) 43)⟩,(R u112 Z2261 112)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R u112 Z2485 112) u128 128),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u87 Z961 87),(R Z2907 u128 128),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1412,Z3613,Z1412,Z1412⟩,⟨(R u98 Z1937 98),Z4063,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u65 Z446 65),(R Z2641 u123 123),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u18 Z1087 18),(R u62 Z2966 62),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3763,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u112 (R u72 Z2057 72) 112)⟩,⟨⟨Z572,Z2700,Z572,Z572⟩,⟨(R (R Z1260 u17 17) u26 26),(R u62 (R Z3200 u61 61) 62),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R Z1630 u31 31),Z3873,(R Z1630 u31 31),(R Z1630 u31 31)⟩,Z2166⟩,⟨⟨Z723,(R (R (R Z2804 u86 86) u114 114) u126 126),Z723,Z723⟩,⟨(R u90 (R u82 Z1329 82) 90),Z3337,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u98 Z1826 98),Z3936,(R u98 Z1826 98),(R u98 Z1826 98)⟩,(R u112 Z2267 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z2499,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z974 18),Z2912,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1427,Z3632,Z1427,Z1427⟩,⟨(R u39 (R u7 Z1962 7) 39),Z4075,(R u39 (R u7 Z1962 7) 39),(R u39 (R u7 Z1962 7) 39)⟩⟩,⟨⟨(R u65 Z452 65),Z2647,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u87 (R Z1179 u71 71) 87) u95 95),(R u90 Z3007 90),(R (R u87 (R Z1179 u71 71) 87) u95 95),(R (R u87 (R Z1179 u71 71) 87) u95 95)⟩,⟨Z1503,Z3803,Z1503,Z1503⟩,(R (R Z2089 u33 33) u45 45)⟩,⟨⟨Z613,Z2736,Z613,Z613⟩,⟨(R u90 Z1267 90),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3881,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,(R (R (R u43 Z2195 43) u47 47) u59 59)⟩,⟨⟨(R u15 Z778 15),(R u127 (R u87 Z2841 87) 127),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3460,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1837 98),Z3946,(R u98 Z1837 98),(R u98 Z1837 98)⟩,(R u62 Z2348 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u112 Z2462 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u112 (R u72 Z818 72) 112),(R Z2881 u55 55),(R u112 (R u72 Z818 72) 112),(R u112 (R u72 Z818 72) 112)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3495,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R (R Z1877 u5 5) u33 33) u45 45),(R (R Z4040 u45 45) u109 109),(R (R (R Z1877 u5 5) u33 33) u45 45),(R (R (R Z1877 u5 5) u33 33) u45 45)⟩⟩,⟨⟨(R u72 (R Z403 u71 71) 72),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u72 (R Z403 u71 71) 72),(R u72 (R Z403 u71 71) 72)⟩,⟨Z1032,Z2948,Z1032,Z1032⟩,⟨Z1453,Z3686,Z1453,Z1453⟩,⟨(R u39 Z2017 39),(R (R Z4130 u45 45) u109 109),(R u39 Z2017 39),(R u39 Z2017 39)⟩⟩,⟨⟨(R u15 Z524 15),Z2679,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1200,(R (R Z3118 u123 123) u128 128),Z1200,Z1200⟩,⟨(R u90 Z1527 90),Z3837,(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u34 Z2128 34)⟩,⟨⟨(R u15 Z630 15),(R u62 Z2755 62),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1280,(R u63 Z3273 63),Z1280,Z1280⟩,⟨(R u98 Z1739 98),Z3886,(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R u43 Z2231 43)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u112 Z2470 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),Z2897,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨Z1400,Z3579,Z1400,Z1400⟩,⟨(R u34 Z1916 34),(R (R Z4055 u45 45) u109 109),(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨(R u1 Z423 1),Z2623,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u87 Z1065 87),(R (R Z2961 u123 123) u125 125),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z1490,Z3724,Z1490,Z1490⟩,⟨(R u112 Z2054 112),Z4158,(R u112 Z2054 112),(R u112 Z2054 112)⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R (R Z2696 u84 84) u114 114),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨(R u72 Z1228 72),(R u62 Z3195 62),(R u72 Z1228 72),(R u72 Z1228 72)⟩,⟨Z1623,Z3861,Z1623,Z1623⟩,(R u98 Z2154 98)⟩,⟨⟨(R (R Z668 u79 79) u109 109),(R u62 Z2768 62),(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z3327,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u43 (R u39 Z1763 39) 43),Z3925,(R u43 (R u39 Z1763 39) 43),(R u43 (R u39 Z1763 39) 43)⟩,(R u112 Z2262 112)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R u112 Z2486 112) u128 128),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u87 Z962 87),(R Z2909 u128 128),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z1413,Z3614,Z1413,Z1413⟩,⟨(R u98 Z1943 98),(R (R Z4069 u45 45) u109 109),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u65 Z447 65),(R Z2642 u123 123),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u18 Z1089 18),(R u62 Z2977 62),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3773,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2064⟩,⟨⟨Z584,(R (R Z2722 u55 55) u61 61),Z584,Z584⟩,⟨(R u90 Z1262 90),(R u62 (R Z3201 u61 61) 62),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z1631 u31 31),Z3874,(R Z1631 u31 31),(R Z1631 u31 31)⟩,(R u43 Z2172 43)⟩,⟨⟨(R u15 (R u7 Z735 7) 15),(R (R (R Z2805 u86 86) u114 114) u126 126),(R u15 (R u7 Z735 7) 15),(R u15 (R u7 Z735 7) 15)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z3339,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u98 Z1827 98),Z3938,(R u98 Z1827 98),(R u98 Z1827 98)⟩,(R u112 Z2268 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z981 18),Z2922,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1430,Z3635,Z1430,Z1430⟩,⟨(R u39 (R u7 Z1971 7) 39),Z4077,(R u39 (R u7 Z1971 7) 39),(R u39 (R u7 Z1971 7) 39)⟩⟩,⟨⟨(R u90 Z497 90),Z2652,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R u87 (R Z1180 u71 71) 87) u95 95),(R Z3092 u59 59),(R (R u87 (R Z1180 u71 71) 87) u95 95),(R (R u87 (R Z1180 u71 71) 87) u95 95)⟩,⟨(R u62 Z1504 62),Z3806,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R (R (R Z2112 u97 97) u107 107) u109 109)⟩,⟨⟨Z617,(R Z2747 u125 125),Z617,Z617⟩,⟨(R u90 Z1268 90),(R u63 (R u62 Z3265 62) 63),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3882,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,(R (R (R u43 Z2196 43) u47 47) u59 59)⟩,⟨⟨(R u15 Z780 15),(R u127 Z2843 127),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3465,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1839 98),(R (R Z3951 u45 45) u109 109),(R u98 Z1839 98),(R u98 Z1839 98)⟩,(R u62 Z2349 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z2463 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 (R u72 Z821 72) 112),(R Z2883 u55 55),(R u112 (R u72 Z821 72) 112),(R u112 (R u72 Z821 72) 112)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3521,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R (R Z1900 u97 97) u103 103) u109 109),Z4044,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R (R Z1900 u97 97) u103 103) u109 109)⟩⟩,⟨⟨(R u72 (R Z404 u71 71) 72),(R (R Z2615 u55 55) u59 59),(R u72 (R Z404 u71 71) 72),(R u72 (R Z404 u71 71) 72)⟩,⟨(R (R (R Z1046 u5 5) u17 17) u23 23),Z2958,(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R (R Z1046 u5 5) u17 17) u23 23)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3706,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u112 Z2051 112),(R (R Z4131 u45 45) u109 109),(R u112 Z2051 112),(R u112 Z2051 112)⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z2681,(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨(R u87 (R u72 Z1216 72) 87),(R (R Z3120 u123 123) u128 128),(R u87 (R u72 Z1216 72) 87),(R u87 (R u72 Z1216 72) 87)⟩,⟨(R u90 Z1532 90),Z3854,(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u98 Z2145 98)⟩,⟨⟨Z650,(R u62 Z2761 62),Z650,Z650⟩,⟨(R u90 (R u82 Z1316 82) 90),Z3317,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3918,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,(R u43 Z2232 43)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R u112 Z2482 112) u128 128),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z917,Z2898,Z917,Z917⟩,⟨Z1401,Z3591,Z1401,Z1401⟩,⟨(R u98 Z1932 98),Z4059,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u1 Z424 1),Z2624,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2964 u123 123) u125 125),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3745,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u112 (R u72 Z2055 72) 112),Z4160,(R u112 (R u72 Z2055 72) 112),(R u112 (R u72 Z2055 72) 112)⟩⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R (R Z2697 u84 84) u114 114),(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,⟨Z1235,(R u62 (R Z3198 u61 61) 62),Z1235,Z1235⟩,⟨(R Z1628 u31 31),Z3864,(R Z1628 u31 31),(R Z1628 u31 31)⟩,(R u98 Z2157 98)⟩,⟨⟨(R (R Z670 u79 79) u109 109),(R u62 Z2773 62),(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z3333,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R Z3930 u45 45) u109 109),(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R (R Z1794 u97 97) u103 103) u107 107)⟩,Z2265⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R u112 Z2487 112) u128 128),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z963,(R Z2910 u128 128),Z963,Z963⟩,⟨(R u90 Z1423 90),Z3619,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u98 Z1948 98),Z4073,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R u65 Z449 65),(R Z2645 u123 123),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u87 Z1156 87),Z2994,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1500,Z3787,Z1500,Z1500⟩,(R u43 Z2067 43)⟩,⟨⟨Z588,(R (R Z2724 u55 55) u61 61),Z588,Z588⟩,⟨(R u90 Z1264 90),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3875,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,(R (R (R u43 Z2191 43) u47 47) u59 59)⟩,⟨⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u127 Z2834 127),(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1344,Z3341,Z1344,Z1344⟩,⟨(R u98 Z1828 98),Z3944,(R u98 Z1828 98),(R u98 Z1828 98)⟩,Z2269⟩⟩,⟨⟨⟨(R u72 Z275 72),Z2525,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u18 Z982 18),Z2932,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u90 Z1432 90),Z3639,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z4127 u45 45) u109 109),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩⟩,⟨⟨Z512,Z2664,Z512,Z512⟩,⟨(R (R u87 (R Z1181 u71 71) 87) u95 95),(R Z3093 u59 59),(R (R u87 (R Z1181 u71 71) 87) u95 95),(R (R u87 (R Z1181 u71 71) 87) u95 95)⟩,⟨(R u62 Z1510 62),Z3826,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R (R Z2116 u97 97) u107 107) u109 109)⟩,⟨⟨Z618,(R Z2748 u125 125),Z618,Z618⟩,⟨(R u90 Z1271 90),(R u63 (R u62 Z3266 62) 63),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3883,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,Z2223⟩,⟨⟨(R u15 Z783 15),(R u127 (R u87 Z2847 87) 127),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1381,Z3467,Z1381,Z1381⟩,⟨(R u98 Z1841 98),Z3955,(R u98 Z1841 98),(R u98 Z1841 98)⟩,(R (R Z2351 u45 45) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u112 Z2466 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u112 Z822 112),(R Z2884 u55 55),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1394,Z3560,Z1394,Z1394⟩,⟨(R u34 Z1910 34),Z4045,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨Z406,(R (R Z2619 u55 55) u59 59),Z406,Z406⟩,⟨(R u87 Z1063 87),(R (R Z2959 u123 123) u125 125),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3719,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u112 (R u72 Z2052 72) 112),Z4153,(R u112 (R u72 Z2052 72) 112),(R u112 (R u72 Z2052 72) 112)⟩⟩,⟨⟨Z541,Z2690,Z541,Z541⟩,⟨(R u87 Z1217 87),(R (R Z3122 u123 123) u128 128),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1606,Z3858,Z1606,Z1606⟩,(R u98 Z2148 98)⟩,⟨⟨Z652,(R u62 Z2762 62),Z652,Z652⟩,⟨(R u90 (R u82 Z1319 82) 90),Z3318,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z1746,Z3923,Z1746,Z1746⟩,(R u43 Z2233 43)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u112 Z2484 112) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z960 87),(R Z2906 u128 128),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1411,Z3596,Z1411,Z1411⟩,⟨(R u98 Z1936 98),Z4060,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2630,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u18 Z1077 18),Z2965,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3756,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u72 Z2056 72),Z4163,(R u72 Z2056 72),(R u72 Z2056 72)⟩⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R (R Z2699 u84 84) u114 114),(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,⟨Z1248,(R u62 (R Z3199 u61 61) 62),Z1248,Z1248⟩,⟨(R Z1629 u31 31),Z3866,(R Z1629 u31 31),(R Z1629 u31 31)⟩,(R u98 Z2160 98)⟩,⟨⟨Z720,Z2782,Z720,Z720⟩,⟨(R u90 (R u82 Z1328 82) 90),Z3335,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u34 Z1813 34),Z3934,(R u34 Z1813 34),(R u34 Z1813 34)⟩,(R u112 Z2266 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z2488,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z2911 u128 128),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 Z1424 90),Z3620,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u98 Z1950 98),Z4074,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩,⟨⟨(R u65 Z450 65),(R Z2646 u123 123),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u87 (R Z1176 u71 71) 87) u95 95),(R u90 Z2995 90),(R (R u87 (R Z1176 u71 71) 87) u95 95),(R (R u87 (R Z1176 u71 71) 87) u95 95)⟩,⟨Z1502,Z3789,Z1502,Z1502⟩,(R u43 Z2080 43)⟩,⟨⟨Z590,Z2733,Z590,Z590⟩,⟨(R u90 Z1265 90),(R u127 Z3260 127),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3880,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,(R (R (R u43 Z2193 43) u47 47) u59 59)⟩,⟨⟨Z777,(R u127 Z2837 127),Z777,Z777⟩,⟨(R (R Z1364 u31 31) u59 59),Z3437,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1836 98),Z3945,(R u98 Z1836 98),(R u98 Z1836 98)⟩,Z2329⟩⟩,⟨⟨⟨(R u72 Z288 72),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u18 Z983 18),(R (R Z2933 u59 59) u61 61),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u90 Z1433 90),Z3641,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2011,(R (R Z4128 u45 45) u109 109),Z2011,Z2011⟩⟩,⟨⟨(R u15 Z513 15),Z2665,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1182,(R Z3094 u59 59),Z1182,Z1182⟩,⟨(R u62 Z1515 62),Z3829,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2117⟩,⟨⟨(R u15 Z619 15),(R Z2752 u125 125),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1273,(R u63 (R u62 Z3268 62) 63),Z1273,Z1273⟩,⟨(R u98 Z1735 98),Z3884,(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R u43 Z2226 43)⟩,⟨⟨(R u72 Z814 72),(R u127 (R u87 Z2850 87) 127),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3488,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1850,Z3957,Z1850,Z1850⟩,(R u112 Z2368 112)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2441957 ok2441957)
