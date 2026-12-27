import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2577775 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62125695688721) (lf 1777753) (lf 9664413712)) (node (lf 113811198713999) (lf 136902151184537) (lf 66528037642343) (lf 12214550582)) (node (lf 88520954929289) (lf 1745091) (lf 138005018468531) (lf 131956831289446)) (node (lf 30239724199943) (lf 114912858300559) (lf 2048222) (lf 30239724199943))) (node (node (lf 10134610055) (lf 63225610018867) (lf 51133398212635) (lf 126454038577176)) (node (lf 114909770817673) (lf 138001394393267) (lf 549498535348551722) (lf 131953878499386)) (node (lf 1269787) (lf 8486430125394151096454) (lf 8121147447) (lf 1269787)) (node (lf 7046897705) (lf 132505178595533) (lf 3293449) (lf 7046897705))) (node (node (lf 9597722763) (lf 65424767508519) (lf 14832730268) (lf 133051376877596)) (node (lf 12013707411) (lf 68723839311925) (lf 68726792478797) (lf 737347)) (node (lf 103914654638221) (lf 15638012041) (lf 136905574121688) (lf 103914654638221)) (node (lf 1053944579064422538) (lf 133604958691475) (lf 3260741) (lf 1053944579064422538))) (node (node (lf 112710479126669) (lf 828762948696850582) (lf 860261) (lf 11677491246)) (node (lf 3691192343) (lf 869298094524989600) (lf 132506990739664) (lf 133054732320846)) (node (lf 88521223381137) (lf 14832738507) (lf 16846315755) (lf 88521223381137)) (node (lf 26391433494542) (lf 16443416725) (lf 3285391) (lf 26391433494542)))) (node (node (node (lf 1204363) (lf 12953460911) (lf 5973286937) (lf 131951059927056)) (node (lf 927820697673220230) (lf 136352328261784) (lf 108807751456828358694338600) (lf 131953610063926)) (node (lf 119307817394325) (lf 116561924391106) (lf 1126034063570387122) (lf 131957099724906)) (node (lf 100617059360903) (lf 999913480378728590) (lf 8658067521) (lf 100617059360903))) (node (node (lf 13355901063) (lf 102816619585683) (lf 549489187821797402) (lf 136349643374616)) (node (lf 7674566190327676371080) (lf 846779546229620890) (lf 130307900334251) (lf 13087801408)) (node (lf 3959644179) (lf 5973352521) (lf 13798705064518622167094) (lf 3959644179)) (node (lf 58827831861259) (lf 132505178595473) (lf 3309861) (lf 58827831861259))) (node (node (lf 11476787339) (lf 65424633159703) (lf 8590688344) (lf 12482723875)) (node (lf 12013756563) (lf 12685107357) (lf 16175177963) (lf 16107724912)) (node (lf 8117288054694580748428) (lf 129206509478091) (lf 136904768684216) (lf 8117288054694580748428)) (node (lf 1941675) (lf 7852433491) (lf 3162451) (lf 1941675))) (node (node (lf 3154255887) (lf 35737953558569) (lf 65427989127207) (lf 11677769774)) (node (lf 100615582834835) (lf 106115221553312) (lf 1085497268139327664) (lf 15435874394)) (node (lf 88521156264080) (lf 15906513101) (lf 68727732084797) (lf 88521156264080)) (node (lf 97318524477583) (lf 14967054535) (lf 3252619) (lf 97318524477583)))) (node (node (node (lf 1105927) (lf 132504104607919) (lf 14564368537) (lf 85772107743256)) (node (lf 1187857) (lf 67623924949019) (lf 136904835915977) (lf 105565599039546)) (node (lf 101715631349897) (lf 13893181639) (lf 68727597867123) (lf 133057014022256)) (node (lf 100067236438150) (lf 5436465229) (lf 1056881) (lf 100067236438150))) (node (node (lf 84122371432583) (lf 102266796662930) (lf 8389369947) (lf 102265050841116)) (node (lf 7674638256168252833928) (lf 9224218816401005428890) (lf 1126029664987136202) (lf 126456722931776)) (node (lf 6107389979) (lf 14564270279) (lf 66528440295513) (lf 6107389979)) (node (lf 15772016811) (lf 941365585509941392) (lf 3162419) (lf 15772016811))) (node (node (lf 13624500363) (lf 531455546046595094) (lf 63229100089443) (lf 15435874339)) (node (lf 46730922074131) (lf 35738222010417) (lf 576522881959002192) (lf 16644595832)) (node (lf 8117414157133615890572) (lf 1053955576194228418) (lf 8389615707) (lf 8117414157133615890572)) (node (lf 1548429) (lf 14832804051) (lf 3211609) (lf 1548429))) (node (node (lf 5301723147) (lf 35737953542169) (lf 128108608643239) (lf 133052584837166)) (node (lf 12282175639) (lf 811075) (lf 138005152948451) (lf 16643981402)) (node (lf 319523) (lf 8707854109071898132620) (lf 4722929499901061333052) (lf 319523)) (node (lf 96768768688270) (lf 14967005335) (lf 9663963152) (lf 96768768688270)))) (node (node (node (lf 9597689991) (lf 16174686353) (lf 136903762026649) (lf 105563317338136)) (node (lf 114909770817679) (lf 549472143847800858) (lf 136355080093896) (lf 12482986042)) (node (lf 7969822190145161576596) (lf 15503843527) (lf 16443654356) (lf 16241361010)) (node (lf 1035927981531652230) (lf 62127843434513) (lf 3187075) (lf 1035927981531652230))) (node (node (lf 109961364447366) (lf 7852171315) (lf 8389369933) (lf 10469720092)) (node (lf 5570256915) (lf 35738222026781) (lf 1126029114627145898) (lf 136352327729216)) (node (lf 102265051635858) (lf 15638077641) (lf 136905641238745) (lf 102265051635858)) (node (lf 102816082649227) (lf 1728595) (lf 3350935) (lf 102816082649227))) (node (node (lf 112709673787531) (lf 101717107859607) (lf 128658297348290) (lf 1015843)) (node (lf 116558702747794) (lf 70373106712624) (lf 132507057856721) (lf 13825253454)) (node (lf 213014) (lf 1679437) (lf 8255332411) (lf 213014)) (node (lf 1433647) (lf 16443449557) (lf 3342691) (lf 1433647))) (node (node (lf 96216999387275) (lf 94300641405253634983526424) (lf 127558852821158) (lf 105565330604086)) (node (lf 1253401) (lf 1859779) (lf 134706483716275) (lf 16241279077)) (node (lf 1315106070263562274) (lf 43985767317518) (lf 1056887) (lf 1315106070263562274)) (node (lf 35737416622121) (lf 122060287918230) (lf 105562780467216) (lf 35737416622121))))) (node (node (node (node (lf 1138823) (lf 35737416572945) (lf 8120901717) (lf 9664503824)) (node (lf 113811198697611) (lf 105565532897432) (lf 62129454243913) (lf 12214640694)) (node (lf 101715631349911) (lf 1679561) (lf 133605898215603) (lf 133056342933606)) (node (lf 56628540203047) (lf 114912858267791) (lf 8658067577) (lf 56628540203047))) (node (node (lf 11208351879) (lf 63225878470707) (lf 549489738181656650) (lf 128653061865496)) (node (lf 114910844559497) (lf 102816351084699) (lf 549498535348355114) (lf 133053390143546)) (node (lf 3959660571) (lf 1646665) (lf 7986896999) (lf 3959660571)) (node (lf 1400875) (lf 114912858316945) (lf 3162391) (lf 1400875))) (node (node (lf 10403029131) (lf 65424767508503) (lf 1827023) (lf 136349911810076)) (node (lf 10403111059) (lf 68723839311901) (lf 68727060930637) (lf 1597530)) (node (lf 121506840682637) (lf 8560262142083443769480) (lf 136905574121656) (lf 121506840682637)) (node (lf 1450155) (lf 16309182611) (lf 3293509) (lf 1450155))) (node (node (lf 13758505101) (lf 101167352037526) (lf 893029) (lf 13087653934)) (node (lf 3691175955) (lf 106115490054320) (lf 132506990739632) (lf 136353267253326)) (node (lf 106113677893785) (lf 15906480331) (lf 16846315707) (lf 106113677893785)) (node (lf 25841342136334) (lf 14967054547) (lf 3309941) (lf 25841342136334)))) (node (node (node (lf 1597579) (lf 11879702673) (lf 8120901657) (lf 133050571571216)) (node (lf 927837190414786698) (lf 1531963) (lf 108807751488355205353373736) (lf 133053121708086)) (node (lf 101715094446217) (lf 1630279) (lf 1099011914909499570) (lf 133056611369066)) (node (lf 127005875364007) (lf 999913480378695822) (lf 8658034801) (lf 127005875364007))) (node (node (lf 13356032135) (lf 133603213631667) (lf 1810525) (lf 10201563160)) (node (lf 7674638247921714299016) (lf 1126003273486450858) (lf 138004481728715) (lf 113262583201856)) (node (lf 6107127827) (lf 7047094345) (lf 2039929) (lf 6107127827)) (node (lf 10994736881380117200906) (lf 132505178579089) (lf 3326245) (lf 10994736881380117200906))) (node (node (lf 13624270987) (lf 252231819058266134) (lf 8590688336) (lf 12885426211)) (node (lf 14161240211) (lf 12953559197) (lf 15906726093) (lf 16241279043)) (node (lf 8117414157133615939732) (lf 113813212455051) (lf 2056315) (lf 8117414157133615939732)) (node (lf 1548465) (lf 6241853525) (lf 3277139) (lf 1548465))) (node (node (lf 5301739535) (lf 35737953558553) (lf 531481937547378726) (lf 126455514972206)) (node (lf 10268893331) (lf 581699) (lf 1990771) (lf 15704342618)) (node (lf 105563922071704) (lf 14027432077) (lf 68727732019261) (lf 105563922071704)) (node (lf 96218744414351) (lf 14967054487) (lf 3187075) (lf 96218744414351)))) (node (node (node (lf 1543626759) (lf 132503030849681) (lf 16711885001) (lf 95667712540696)) (node (lf 88520417992845) (lf 67623924883483) (lf 136905372803273) (lf 12482797626)) (node (lf 119309428072601) (lf 127007486189767) (lf 68727597867061) (lf 136355548954736)) (node (lf 126456052433063) (lf 5436465225) (lf 8657969217) (lf 126456052433063))) (node (node (lf 110510650499207) (lf 133053122240658) (lf 6241869853) (lf 105563585773596)) (node (lf 1812127763) (lf 1126002723126591642) (lf 1126029664987136170) (lf 128655746220096)) (node (lf 102814874558611) (lf 15638012103) (lf 66528440164409) (lf 102814874558611)) (node (lf 12550758539) (lf 1080978823360118928) (lf 3309875) (lf 12550758539))) (node (node (lf 7453250302387237781643) (lf 531454995955236886) (lf 106994141352965631956762658) (lf 16107044899)) (node (lf 86321931657363) (lf 576496490458316848) (lf 576522881959002160) (lf 1015875)) (node (lf 1812127759) (lf 927853687049044106) (lf 8389615675) (lf 1812127759)) (node (lf 1941693) (lf 16443416787) (lf 3277145) (lf 1941693))) (node (node (lf 3154239495) (lf 66524816023605) (lf 128108608413863) (lf 136351119769646)) (node (lf 12282159251) (lf 1630403) (lf 138005152948435) (lf 1015898)) (node (lf 352291) (lf 1695823) (lf 4722929499901061201980) (lf 352291)) (node (lf 96768768655502) (lf 14161600663) (lf 95667175669776) (lf 96768768655502)))) (node (node (node (lf 10134560903) (lf 132504104607889) (lf 136903761928345) (lf 13087473688)) (node (lf 114909770817677) (lf 549471593488007194) (lf 136355549880520) (lf 12483076154)) (node (lf 7969822186296669536392) (lf 13893165191) (lf 16645005524) (lf 16644014200)) (node (lf 3825541159) (lf 7583965261) (lf 3293443) (lf 3825541159))) (node (node (lf 1138699) (lf 4094107701) (lf 8389369885) (lf 126454307012636)) (node (lf 5570453523) (lf 68723839311931) (lf 1941613) (lf 12885917760)) (node (lf 102265051635850) (lf 14027399305) (lf 136905641238713) (lf 102265051635850)) (node (lf 129205167055019) (lf 12470512450370236071954) (lf 3178821) (lf 129205167055019))) (node (node (lf 10537246859) (lf 100617327796375) (lf 133056343859394) (lf 100067235512366)) (node (lf 1237015) (lf 106115557171377) (lf 132507057856689) (lf 126457662455886)) (node (lf 213006) (lf 6241755211) (lf 8255266907) (lf 213006)) (node (lf 26941189349391) (lf 14564368533) (lf 3309929) (lf 26941189349391))) (node (node (lf 113809185431691) (lf 106115288719513) (lf 127558852591782) (lf 12214362166)) (node (lf 48932092846103) (lf 11953940565911115726914) (lf 134706483585203) (lf 16643981413)) (node (lf 1368103) (lf 43985767284750) (lf 1007735) (lf 1368103)) (node (lf 62125695688745) (lf 118761350283414) (lf 9664225296) (lf 62125695688745))))) (node (node (node (node (lf 1204359) (lf 62126769446953) (lf 5973385241) (lf 126453501706256)) (node (lf 113811198697607) (lf 136352328261814) (lf 62129454243881) (lf 126456051843126)) (node (lf 119307817394327) (lf 1745097) (lf 1126034063570518226) (lf 136354877866086)) (node (lf 56628003266567) (lf 122609573945487) (lf 8658067569) (lf 56628003266567))) (node (node (lf 13355835527) (lf 63225610002451) (lf 549489738181656602) (lf 131951596797976)) (node (lf 114910844690577) (lf 138001260109995) (lf 549497984988561450) (lf 136351925076026)) (node (lf 6107144219) (lf 5973286983) (lf 7986896951) (lf 6107144219)) (node (lf 58827831894059) (lf 132505178595529) (lf 3178789) (lf 58827831894059))) (node (node (lf 13624254603) (lf 65424633258023) (lf 6241853521) (lf 10469998620)) (node (lf 12013723795) (lf 12953559227) (lf 13429788191944845590604) (lf 15436636262)) (node (lf 121508719763613) (lf 1663051) (lf 136905573990584) (lf 121508719763613)) (node (lf 1548459) (lf 1089987672217763986) (lf 3342661) (lf 1548459))) (node (node (lf 13758603405) (lf 100617260679318) (lf 958565) (lf 113261375242286)) (node (lf 3691175943) (lf 106115490054304) (lf 132506990543024) (lf 13825441870)) (node (lf 106113677893777) (lf 13758980237) (lf 16846250171) (lf 106113677893777)) (node (lf 97318524510375) (lf 14564352199) (lf 3342709) (lf 97318524510375)))) (node (node (node (lf 1597587) (lf 16174686383) (lf 12691900403601361141784) (lf 136349106503696)) (node (lf 927837190414786694) (lf 33539064422427) (lf 136905372803303) (lf 136351656640566)) (node (lf 119307280490633) (lf 56630151012359) (lf 1126033512673722546) (lf 136355146301546)) (node (lf 127005338427527) (lf 999912930287337614) (lf 1056889) (lf 127005338427527))) (node (node (lf 7305658333200028598407) (lf 133602945163411) (lf 6241869909) (lf 95667980976156)) (node (lf 7674638256168252850316) (lf 1126003273486450842) (lf 138004481728683) (lf 12885639232)) (node (lf 3959644171) (lf 7047159881) (lf 66528440393817) (lf 3959644171)) (node (lf 12550791339) (lf 132505178546321) (lf 3326247) (lf 12550791339))) (node (node (lf 11476885643) (lf 531455546046693414) (lf 8590655568) (lf 13825064995)) (node (lf 14161436819) (lf 105565801365660) (lf 16175177933) (lf 16241942642)) (node (lf 8117414157133615939724) (lf 129206375243915) (lf 8389615731) (lf 8117414157133615939724)) (node (lf 1450125) (lf 7852466261) (lf 3342675) (lf 1450125))) (node (node (lf 43433863553039) (lf 66524816023607) (lf 531481387455791142) (lf 128654538260526)) (node (lf 100615582834823) (lf 614467) (lf 64329148424243) (lf 16107044954)) (node (lf 105563922071696) (lf 15906611405) (lf 68727731888189) (lf 105563922071696)) (node (lf 792729753094504590) (lf 14564253847) (lf 3219847) (lf 792729753094504590)))) (node (node (node (lf 2617434119) (lf 12953460881) (lf 14564270233) (lf 100065759117336)) (node (lf 88520417992841) (lf 549472143847866410) (lf 136355549880550) (lf 13087752250)) (node (lf 119309428007049) (lf 15503794375) (lf 112434528969722038816768052) (lf 16107143280)) (node (lf 126455515504774) (lf 7583965263) (lf 1056833) (lf 126455515504774))) (node (node (lf 110511187435657) (lf 133053390676114) (lf 68725718605853) (lf 13087506460)) (node (lf 3422740499) (lf 1548349) (lf 1062978719843958954) (lf 131954281152576)) (node (lf 102814874558603) (lf 13490512009) (lf 4722911483303528431672) (lf 102814874558603)) (node (lf 15772115115) (lf 1080978823360086160) (lf 3326259) (lf 15772115115))) (node (node (lf 86321394720907) (lf 101717107957927) (lf 106994141370980030466244642) (lf 16241279011)) (node (lf 117108525703317) (lf 70373106745400) (lf 576522881958805552) (lf 1597564)) (node (lf 1745010702) (lf 1053954476615417994) (lf 8255332459) (lf 1745010702)) (node (lf 1941645) (lf 14295916693) (lf 3318163) (lf 1941645))) (node (node (lf 5301723143) (lf 35737953443865) (lf 127008828350631) (lf 11677958190)) (node (lf 12282159239) (lf 1663171) (lf 138005152948403) (lf 15435874405)) (node (lf 417827) (lf 44535523139599) (lf 4722929499900524331068) (lf 417827)) (node (lf 96218677297294) (lf 14966907031) (lf 100065222246416) (lf 96218677297294)))) (node (node (node (lf 11208302727) (lf 1080969475564880016) (lf 1117012018828214424) (lf 113259898847256)) (node (lf 114910844559501) (lf 103916399648939) (lf 1925227) (lf 126456320278586)) (node (lf 7969822190145161576584) (lf 127007486173319) (lf 8121147507) (lf 7969822190145161576584)) (node (lf 7046766631) (lf 7583965257) (lf 3326211) (lf 7046766631))) (node (node (lf 2885804043) (lf 7852204085) (lf 14832795852) (lf 128653330300956)) (node (lf 10134659219) (lf 68723570860085) (lf 68727060930667) (lf 13825065027)) (node (lf 102264984453258) (lf 15638143177) (lf 136905641107641) (lf 102264984453258)) (node (lf 129204361715851) (lf 16309199059) (lf 3195205) (lf 129204361715851))) (node (node (lf 13758472331) (lf 101167352135846) (lf 133056612294850) (lf 102266258800686)) (node (lf 1677910035) (lf 106115557171361) (lf 132507057660081) (lf 128656685744206)) (node (lf 180238) (lf 7315628109) (lf 8255266875) (lf 180238)) (node (lf 26391433527334) (lf 16443482325) (lf 3342697) (lf 26391433527334))) (node (node (lf 96216999387271) (lf 136902151184567) (lf 127008761233574) (lf 13087719478)) (node (lf 396330512580509704) (lf 1646787) (lf 138005018599635) (lf 1015909)) (node (lf 30239724216359) (lf 43435675926542) (lf 8590934134) (lf 30239724216359)) (node (lf 35737416622097) (lf 122060287819926) (lf 13087408144) (lf 35737416622097))))) (node (node (node (node (lf 1597575) (lf 62126769446929) (lf 8120901705) (lf 128652524994576)) (node (lf 783705509597364358) (lf 136351858475160) (lf 66528037642281) (lf 128655075131446)) (node (lf 101715631349909) (lf 1745101) (lf 1126034063570518194) (lf 15436054630)) (node (lf 88859811120682653817520134) (lf 999913480378728646) (lf 1056893) (lf 88859811120682653817520134))) (node (node (lf 11208417415) (lf 92487031301390908245950482) (lf 549489738181591066) (lf 133051108442136)) (node (lf 6493974569610265067656) (lf 138001260109979) (lf 130307900334283) (lf 12483264570)) (node (lf 50031738724379) (lf 7047028807) (lf 7986798647) (lf 50031738724379)) (node (lf 58827026554891) (lf 114912858284177) (lf 3195173) (lf 58827026554891))) (node (node (lf 10403045515) (lf 65424633258007) (lf 70374918914128) (lf 12214255651)) (node (lf 14161207443) (lf 106115557187741) (lf 132507057873101) (lf 15705071722)) (node (lf 6936696433977169445004) (lf 58829979639883) (lf 1121530463204868280) (lf 6936696433977169445004)) (node (lf 1400973) (lf 1744981) (lf 3162439) (lf 1400973))) (node (node (lf 1171471) (lf 1515577) (lf 1892455) (lf 11677679662)) (node (lf 10256632912558071889926) (lf 106115489988768) (lf 132506722107568) (lf 827482)) (node (lf 106113677861009) (lf 14832771277) (lf 138004951548090) (lf 106113677861009)) (node (lf 97318524510351) (lf 14564352151) (lf 3162487) (lf 97318524510351)))) (node (node (node (lf 106662426919046) (lf 106114751783057) (lf 16711885013) (lf 9664692240)) (node (lf 927837190347636870) (lf 67624059232283) (lf 132506789404873) (lf 12214829110)) (node (lf 119309428007061) (lf 12027736542807803314182) (lf 2007157) (lf 15704490090)) (node (lf 127005875298439) (lf 1712209) (lf 8658034753) (lf 127005875298439))) (node (node (lf 9740205152083120300038) (lf 133603213598867) (lf 6241869901) (lf 100066027552796)) (node (lf 7674638256168252850312) (lf 1126003273486385306) (lf 138004481532075) (lf 12885729344)) (node (lf 6107127819) (lf 14027399367) (lf 66528440393785) (lf 6107127819)) (node (lf 11745452171) (lf 1080978823360118984) (lf 3162411) (lf 11745452171))) (node (node (lf 13624369291) (lf 531455546046693398) (lf 1859683) (lf 737315)) (node (lf 7748434236364146507923) (lf 1581121) (lf 1974385) (lf 16643981379)) (node (lf 8117414155484147122316) (lf 129206509461643) (lf 8389615723) (lf 8117414155484147122316)) (node (lf 1941681) (lf 14564368595) (lf 3178841) (lf 1941681))) (node (node (lf 3154239499) (lf 66524279136281) (lf 128108608643271) (lf 131953073193006)) (node (lf 10268893319) (lf 680003) (lf 4501537042520553046066) (lf 16241279066)) (node (lf 105563922038928) (lf 14832738445) (lf 4722929499901061333084) (lf 105563922038928)) (node (lf 96768768688294) (lf 14967005383) (lf 83572547584016) (lf 96768768688294)))) (node (node (node (lf 4764917767) (lf 16174817457) (lf 16711884953) (lf 102264782405656)) (node (lf 114908697059465) (lf 549472143847866394) (lf 131957033582792) (lf 113262180548666)) (node (lf 7969714099905612644488) (lf 13490512007) (lf 136905641320661) (lf 136355683172466)) (node (lf 126456052375686) (lf 5436465169) (lf 3162371) (lf 126456052375686))) (node (node (lf 109960827576454) (lf 3825639475) (lf 8389369941) (lf 113260167282716)) (node (lf 5570224147) (lf 35738222026805) (lf 1126029664986939562) (lf 133053792796736)) (node (lf 85772310036618) (lf 14564335817) (lf 4722911483302723125304) (lf 85772310036618)) (node (lf 15771984011) (lf 1080978823225868432) (lf 3211577) (lf 15771984011))) (node (node (lf 9731940491) (lf 101717107957911) (lf 133606435250403) (lf 16643981347)) (node (lf 116558434312338) (lf 70373106745392) (lf 576522881690370096) (lf 13825163342)) (node (lf 1745010702) (lf 1053955576127045770) (lf 8255332443) (lf 1745010702)) (node (lf 1062952877965000844) (lf 14832836821) (lf 3309923) (lf 1062952877965000844))) (node (node (lf 5301985295) (lf 66524816023577) (lf 127558852821190) (lf 102266795671606)) (node (lf 819738705199775878) (lf 1728707) (lf 134706483716307) (lf 16107044965)) (node (lf 811043) (lf 43985767317574) (lf 1056891) (lf 811043)) (node (lf 1450033) (lf 122060287918278) (lf 102264245534736) (lf 1450033)))) (node (node (node (lf 13355786375) (lf 1466419) (lf 67626206978123) (lf 10201284632)) (node (lf 97317584773257) (lf 103916399648923) (lf 549498535348551754) (lf 128655343566906)) (node (lf 7969822190145161560200) (lf 15503777927) (lf 8121147495) (lf 7969822190145161560200)) (node (lf 3825606697) (lf 7583965201) (lf 3350935) (lf 3825606697))) (node (node (lf 2885902347) (lf 1499191) (lf 14832795804) (lf 131951865233436)) (node (lf 10403094675) (lf 68723570860061) (lf 62129722712141) (lf 13826023502)) (node (lf 121506840682651) (lf 14564270217) (lf 136904835801273) (lf 121506840682651)) (node (lf 129205167022219) (lf 14295916691) (lf 3227973) (lf 129205167022219))) (node (node (lf 10537279629) (lf 101167352135830) (lf 827491) (lf 105564793733166)) (node (lf 1677910023) (lf 106115288670369) (lf 132506789224625) (lf 131955220676686)) (node (lf 1745010702) (lf 14027432139) (lf 8255135803) (lf 1745010702)) (node (lf 26391433527310) (lf 14832803989) (lf 3244397) (lf 26391433527310))) (node (node (lf 113809185431687) (lf 136901614297241) (lf 1908841) (lf 113261912113206)) (node (lf 101715094462613) (lf 1679555) (lf 138005018599603) (lf 128658296356966)) (node (lf 56628003282983) (lf 114912858300615) (lf 2056415) (lf 56628003282983)) (node (lf 62126769446959) (lf 122059885166742) (lf 113259361976336) (lf 62126769446959))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c7610082070cbd 0x1c742f981ff0bf1 0x1c7e1ca83768e3b 0xe22390c3370611) (w 0xb62391c38d065e 0x102c310472583fa 0x1ca609881588e4f 0x1892395c6f10d4a)) (q (w 0xe22396c7130816 0x1c9c382472f8746 0x1cc619b841c8e4f 0xc22399c45708ed) (w 0x81c26b4735882a 0x1ba4098869c8e6f 0x1cee2af857c8e73 0x1cf6380839f0c09))) (q (q (w 0xe2a39fc26704bd 0xd7c39047418042 0xc223a2c38b0e87 0xc223a3c3a3074e) (w 0x17a42ef474986e2 0x131617d84c50b7e 0x7722dfc1bb03e9 0x62413145df8306)) (q (w 0xe3c22645e981da 0x1d360ff82d88e97 0x97a3a7c0e904bd 0xe7c226475181b6) (w 0x1d5607783fc8ea7 0x1d5e2ad855d0d31 0xe323acc13102b5 0x148434247458e8a)))) (q (q (q (w 0x149c382475b8a3e 0x77a3adc75b0d1a 0x8bc007475d834a 0x16942f585b08ebf) (w 0x12622d8c179044e 0x7723b0c33308e6 0xaf42b8476383fe 0x138a289c5830a26)) (q (w 0x134a3b2c4e706d2 0xe2243c1fb090e 0xcdc1fe4767803a 0xe841844769865e) (w 0x12da3b5c32f0642 0x5723b6c1f10096 0xaec16a476f81c2 0x11e23b9c5870ee3))) (q (q (w 0x1dde24687758316 0x3a3bcc4170a91 0x1a9a3bdc133026a 0x1dfe34c877d8aa2) (w 0x3a3c0c6c3001d 0x1aa400747838daa 0x1e1e34a800e8f0b 0x1e2617281cb05d1)) (q (w 0x16ac17d859f0b89 0x1e3618c83868f17 0x7ba39ac4110e69 0x2409c478f8316) (w 0x87c14b41398276 0x1b8c290867e8277 0x1e4e33e800e8f23 0xb9a3cac1af03e1))))) (q (q (q (q (w 0x62c13247978412 0x1e6e20b85448f33 0x5e42db85ed0b4d 0x1e7e2a685728f3b) (w 0x16aa3d0c5bb05f5 0x7d22cfc1790b3e 0x95400785ab808e 0x6b415782ab0192)) (q (w 0xb8c0e182aa8f47 0x13415547a5858a 0xbdc1ff47a7855a 0x6ec25b47a985e6) (w 0x147435b47ab8aca 0x148435c47ad8d72 0x84417147af8cf2 0x1ece22b84b28f63))) (q (q (w 0x1c523dac18b03e5 0xe2a3dbc707091a 0xc441c547b98632 0x16542c686b88f77) (w 0x1efe10b82e68f7b 0xe2c1c3804b010d 0x1a7c2af86ea8f83 0x62c23d47c38eae)) (q (w 0x1f1e0c581f48f8b 0x1f2615d82b90c89 0x11f23e5c54d0af9 0x9e23e6c2f305f2) (w 0x16ac157479d8f3a 0x3a2d5c57f0372 0x1ea400747cf8cc6 0x1f4e35f800e8fa3)))) (q (q (q (w 0x20c3eac1b903e1 0x1f6610687648faf 0x10443edc3bf07f1 0x138c19c84988fbb) (w 0x13d411a47df89ca 0x16442c687128fc3 0x3a4114825e8fc7 0xcdc19e84e68fcb)) (q (w 0xcdc1af83b68fcf 0x12da3f4c38b071a 0xeda3f5c1c503a6 0xe2a3f6c305060e) (w 0xb0c16a47ef863a 0xafc0d282988fe3 0x1fd611182968fe7 0x13423fbc4bd0941))) (q (q (w 0xb0c3cf47f98902 0x60c37447fb8876 0x12f42b747fd8d02 0x20060fb81de8fff) (w 0x78a401c2bf0ae9 0x6940f148058346 0x16942f58596900f 0x69c404c1790002)) (q (w 0x203615f879e9017 0x165e2cc85970001 0xe2a2ccc4bd0ae9 0x143c2b8480f8052) (w 0x204615a82d48ae3 0xb62409c1f705ad 0x9b4314481583ee 0xe94184481784d6)))))) (q (q (q (q (q (w 0x206e0c181e29033 0x2076026804f0971 0x207e024804b0971 0x135a410c26d05b1) (w 0x7fc26a48238402 0x88e111824c904b 0x93a126c18303c1 0x72c0f8482781c2)) (q (w 0x17ac2e44829838a 0x11fc29b45bb8b76 0x19bc0fe86088b93 0x20b60ec81ff1057) (w 0x1ae2415c71d1055 0xc441fe426f84de 0x20c625e84d4905f 0x18ca419c3190719))) (q (q (w 0xac1ff4835857e 0xf5c1844837804e 0x20ee18883869073 0x20f6013802b07f9) (w 0xffa41fc49909c1 0x12ec2b748418636 0x21160d286909087 0x1502423c3d10611)) (q (w 0xdfc1fb48498a32 0x213624b85409097 0x992427c4bd09a1 0x186c0074851832a) (w 0x214e14382e48c37 0xaca42ac22b04c9 0xb1415748578456 0x1e2e3c5817890b3)))) (q (q (q (w 0x15ca42dc1cb05c9 0x10d42ba485d8a1e 0x161c2ca86ba90bf 0x10fc183844090c3) (w 0x8ac0da82b2887f 0x1d5639a87548883 0x1bb2431c3dd0a09 0x3d400748658abe)) (q (w 0x8ac286486781e6 0xaec14b48698ac6 0x21b628e857c90d7 0x11ea437c5870af9) (w 0x1412438c339065e 0x16243f8487388ae 0x21d62c782d48fe3 0x127a43bc39506f1))) (q (q (w 0xe224fc54f097a 0x139a43cc01f066a 0x58c172487b891a 0x21fe098842690fb) (w 0x156c1a38125084d 0x139c0e784e09103 0x22161a384a49107 0x634443c1af001d)) (q (w 0x138c26683089113 0x1ac0ad488b8fce 0x223e0918158911b 0x14de240840b0a6d) (w 0xe2448c5630b01 0x224e05880ad0032 0x2256221831907fd 0x225e2a88431084d))))) (q (q (q (q (w 0x22661c580230f81 0x226e02780470711 0x19ac44ec51f0af9 0x22861158506913f) (w 0x120e241839d09a1 0x126a451c5510ccd 0x229e28b88a58992 0xf3c12a85451149)) (q (w 0xc2445385050a0e 0xe5426848a58ac2 0x22ae28d85049153 0x19bc339858b1151) (w 0x644452848f0922 0x198c23b847d08fe 0x15ba452c4bb08ae 0x1634456c4310aa2))) (q (q (w 0x143c28b86730cea 0xfbc18a85050612 0x12ec3328667114a 0x12e4259834f069a) (w 0x229622b85610cc6 0x229428681bf0461 0x22be004856108ae 0x3841fd84110c25)) (q (w 0x4940ac48b181b6 0x1ac1cb83789167 0x22de035815c916b 0x213245cc40f07f5) (w 0x145c20788bb8992 0x22fe2c18674917b 0x1124460c4310ce9 0x23162c386749187)))) (q (q (q (w 0x15f4463c5510ce9 0x196c29386671193 0x19ca465c8af0cd6 0x22bc46588bf117a) (w 0x145c43988bc915f 0x15402948738ac2 0x10cc2f980670c5a 0x12a4224888d02b6)) (q (w 0xf6432e85050262 0x199c2b083fb0882 0x215a220c4430cca 0x110245ec561037e) (w 0x56406d83fb0802 0x199c45e865d0262 0x110c45786630642 0x232e0db88a48883))) (q (q (w 0x1972466c3930899 0xf64284822b0e76 0x233e33380db07f6 0x562468c40b0891) (w 0x48428f8561119e 0x21cc33983210882 0x232c33586630886 0x10c42244441915e)) (q (w 0x22be1cb844c90e7 0x15f2220c8c50881 0x22fc28f88cb8aa2 0x19ac28b86730cea) (w 0x129c33388a50a0a 0x11062b0844100a2 0x1d7c28684a90565 0x56432e81210ac2))))))) (q (q (q (q (q (q (w 0xc8433388b10e52 0x229633184410886 0x199a458c4310add 0x72425c48ad915a) (w 0xfea469c561119f 0x235622188670642 0x142428788ad0ce9 0x2314452865b045a)) (q (w 0x12ec2b088d308ae 0x22963318441001e 0x22fc2a988b10ccd 0x1d7c33986750cba) (w 0x1414286850f0a2e 0x198c22088a5094e 0x199a220c4bb0ac2 0x145c45d84011186))) (q (q (w 0x2296163887c894f 0x22b6333851f1191 0x15f22e2c5c505f5 0x22b433948bb8aa6) (w 0x11e2253c66b094e 0x141445384770056 0x129a453c56108ae 0x110622088a7118a)) (q (w 0x1104253c5610b01 0x229e033815c8883 0x1502456c38f0895 0x10c422348c389b2) (w 0x235e0df875e91a7 0xa61fb802907f1 0x23661c48025070d 0x236e014832107ed)))) (q (q (q (w 0x19ca46ec39509a9 0x9c0ca47f98ff2 0xc2246fc25d04be 0x110633184410996) (w 0x22a2470c1310849 0xd1421148e38b22 0x143c42687f891cb 0x19d421888a30ade)) (q (w 0xf8c3328667072a 0x19ac22084bb0886 0x1fe63378591094e 0xc22473c5850ce9) (w 0x23ae26388e9877a 0x1fe622086630ff2 0x97a476c395088d 0x11fc45448ef818e))) (q (q (w 0xfbc22184770cca 0x19bc3fc84570976 0x13423fcc441094e 0xc7423e48a98a62) (w 0x23ce24d847691e3 0x1fe247ac48d0a81 0x2314220866311d6 0x1fe621884228883)) (q (w 0x98a475c1210849 0x4c432e48f784fa 0x142429e825e91f3 0x23f6098829a91f7) (w 0x23ec10f88d70cba 0x1584331832107f6 0x196c2bd86670886 0x23fe0d1866b0a4e))))) (q (q (q (q (w 0x215447d802b07f5 0x9f432f49018456 0xa6410f82bb04be 0x240432e81310536) (w 0x15ec333856111fe 0x68c33585270cb6 0x23fc0db886691ff 0x11042b08663096e)) (q (w 0x240e33585270cb6 0x2354007822d11f5 0x21fc32e48d590ce 0xd3443388d51202) (w 0x198c2188903068a 0x196c2bd86670ac2 0x232433a866b0a4e 0x198c18484a70cce))) (q (q (w 0x235624b85489193 0x232633788e71191 0xfdc1ff80f10839 0x170e2e182fa91cf) (w 0x232a47dc4310ccd 0x1422480c51f0b16 0x240433549038a36 0x232433786750ce6)) (q (w 0xeac27248c98cce 0x24160e184e49203 0xd241d08907896e 0x198c18488c90ac2) (w 0x1ac1bc49098882 0x17cc1a288b49217 0x13940e18219096e 0x55c0df88f8921b)))) (q (q (q (w 0x23fc03580db10ce 0xd7c1d584b70be6 0x1584293865b121a 0x198c18488c90cea) (w 0x19ac48486650882 0x19d42c388cb094e 0x2426218844a91f3 0xde2486c6730b1a)) (q (w 0x243433a441f883e 0x110447c883f071e 0x100422448c99192 0x16ee2dd82fa91f3) (w 0xd4a464c8c90ccd 0x23fc19084b70006 0x149c32d82571172 0xc1c22086631196))) (q (q (w 0x145c284840f0a8a 0x129c22185611192 0x157c43f48b98cd6 0x19d42c388b890ff) (w 0x232645684e49173 0x23fe2af8127084d 0x227a45cc8b90ccd 0x1441a9489f8aa2)) (q (w 0x19d2486c4b30962 0x199c33988bf113e 0x198c1a9489f9172 0xfda45cc30700a2) (w 0x243e22188bf8632 0x14143d983d91172 0x158422084570962 0xc2c38f48b9913e)))))) (q (q (q (q (q (w 0x197c15d82948e3f 0x70c0da82e30cba 0x244610f81a30a76 0xac007822d0321) (w 0x1544488847708f2 0x71428286751156 0x199c3d9850d00a2 0x115c25886631172)) (q (w 0x227e44f85610882 0xdea43ac27710e9 0x9ac16c48b98616 0x97c013825c9223) (w 0x245613e85449227 0x36222dc2f908b5 0xbdc1e249178182 0xd4e17a8352878b))) (q (q (w 0xd52190c2f30641 0xbd41a8435585ea 0xd5e17a835686a3 0x1e323a1c2f50e85) (w 0xb3c415478d8886 0x1ece2b087b29057 0x144a48cc5950899 0xbac18745138aa6)) (q (w 0x6ae0b981aa85d7 0x122a187c4610911 0x119428a448988c2 0x89e0ba82268917) (w 0x61a1ddc2ef0775 0x5dc229418782e2 0x5de0bb845488a7 0x210222ac0eb0fb9)))) (q (q (q (w 0x16443a945158886 0x121e2c584868fbb 0x16c23b5c2f30ed5 0x154c3f9417582ea) (w 0x1fce2a8886e8b63 0x108a0b9c1731015 0x1654224480b8aa2 0x21ae2a9886a9083)) (q (w 0x1f2a48dc59109a1 0x163429b491d8b12 0x166e2cd80008a6f 0x5e2000c59d0001) (w 0x169c0bc459d8b4a 0x5e62d481788b4b 0xbea2d3c5bd05f5 0x179c29442fb8b82))) (q (q (w 0x16a62f585c68a53 0x16ba2d1c5eb0b45 0x17ac29445af8bd6 0x16962f685a48a53) (w 0xbea2d3c5ed0b4d 0x17542d042fb8bc2 0x166e2ea859a8b43 0x16b22dec5d50b85)) (q (w 0x16e42da45ad8b72 0x62dc80008b6b 0x5da229c2f108a5 0x117c229417785e2) (w 0x5de22f817685e3 0x3a229c2f908b1 0x1b1400745b985f2 0x170e366800e8b83))))) (q (q (q (q (w 0x3a2e3c6c9001d 0x1b4400745d58c6a 0x179e363800e8bc3 0x21ca2f5c5fd001d) (w 0x147c29b45ed8b0e 0x162e2c588a88a6f 0x18d633188e9113d 0x22a61c480490f9d)) (q (w 0x20fc0e7849909cd 0x247e12b823091d3 0x15f2490c0c507f1 0xd1c21149238ab6) (w 0x249e1b684e4924b 0x31c428492985be 0x714156492b800a 0x24be065892d8566))) (q (q (w 0xb5a251c28d0945 0xd1c21449318576 0x218e1e888629267 0x24d628383d30a19) (w 0xd5249bc347093d 0xe2c1c389398096 0x217e15f885e9277 0xb9a49ec51711e9)) (q (w 0x10d4440493f8596 0x250e1cc890a9283 0x14224a2c18f04c5 0x123444149478772) (w 0x1cfe10f873e9293 0x252e246881309cd 0x1f3a4a6c54f0af9 0xffa4a7c0f301ea)))) (q (q (q (w 0xd1c4054951863e 0x254e292857c9017 0x25562ba84bb09c9 0x3a4abc5570af9) (w 0x155c43649598046 0x257602587ce92b7 0xb624afc5550af9 0xd1c1bb496184ce)) (q (w 0x203621a880c92c7 0xb9a4b2c86d0ce5 0x25a610b8967858a 0xfe24b5c5230af9) (w 0x1324271496d8772 0x25c6287854492df 0x35a495c0cd1255 0x25ce0a8814d017e))) (q (q (w 0xeea4bac02507fd 0x239425845bb8b76 0x23b6476866e91cb 0x108a4b2c55712c9) (w 0xee447249778772 0x1602472c89f08ae 0xfbc479497987c6 0x147c33584570b02)) (q (w 0x21b4338889f1196 0x25ee2a886730cda 0x108c18583b907ed 0xfdc06383c492fb) (w 0x123c23b497f87fa 0x86c1734981862a 0x261618a84769307 0x115c4bd83031219)))))))) (q (q (q (q (q (q (q (w 0x12ec25e866d0ac2 0x15f428f858b0cd6 0x19cc1b986630cea 0x19bc1ca89650ce2) (w 0x25ee22b89808b17 0x138a05cc0b90775 0x19d24c3c4e50672 0x11f24c4c4bb0ade)) (q (w 0xf0c3e7831f031e 0x12c4486889f069a 0x198c2b0845712f6 0x225c05c842292f7) (w 0x15bc26082fb0b96 0x19d41a386610cd2 0x196c4c4897b0cda 0x147c290852d0cd6))) (q (q (w 0x100c20383730afa 0x162c33989650ce2 0x130610d84e68173 0x12c205cc0b90891) (w 0x3c41fe452d88ae 0x2e646080b88b17 0x17722e5c0f512a1 0x2e433346618b3e)) (q (w 0x19a62a585808173 0x11e2460c9170235 0x11324a8c47d0666 0x99c16a497b872a) (w 0x14b41b0890c9313 0xc7c1fe490d88ae 0x263609a82ae9317 0x231c333498f837e)))) (q (q (q (w 0x15942c040b98172 0x24be066892e918f 0xaba4c8c1b50971 0x26561628993836a) (w 0x265e182831512fd 0x9724ccc0db02b9 0x10ec225499b8456 0x267e1828848933b)) (q (w 0x12c24d0c21b05d1 0x22b44a549a3919e 0x26961ca844a9297 0xb8a4d3c96b0cd5) (w 0x86c27249a984fa 0x11dc01581909357 0x8d413249ad88f2 0x26c62008544935f))) (q (q (w 0x1d0a4d9c12102b5 0x8641d849b5879e 0x12c24dbc4e309c2 0x124c18449b9898e) (w 0x104c20783089377 0x26fe2008918937b 0x26124e0c49108ed 0x3d44c549858922)) (q (w 0x106c20c83089387 0x271614082e88837 0x23d44e3c3dd1091 0xd9c39049c9891a) (w 0x124c424472187ae 0xa042a449cb860a 0xff42398262939b 0x8ca4e7c0f10a92))))) (q (q (q (q (w 0x274615582af0192 0x274e18283391091 0x26da4eac9570ce1 0x212428783071086) (w 0x210e33a848d11ea 0x210a4dbc22904c9 0x19d421883731396 0x2e433886670aae)) (q (w 0xf4c23983fa9087 0x3c42a4854504c6 0xe5448449d784fe 0x210c33a86670cde) (w 0x19ac29188ca9087 0x199c33a86711086 0x2766098888c9087 0x23b2427c395109d))) (q (q (w 0x199c2188401091a 0x2102476c8430172 0x17cc260865f0802 0xe3c1ca83970cde) (w 0x10c447689db888e 0x19d442184010cce 0x19c43338557134e 0x227c2b089789087)) (q (w 0x23b642180b90826 0x15ec248844111c9 0x239633a84310ac2 0xfea4bcc1b7129d) (w 0x19724d3c89f0666 0xee42128131036a 0x253a4bcc979134e 0x4c44d3865d117a)))) (q (q (q (w 0x108c21383b90242 0x25e425b49a78af6 0x15842bd89a7068a 0x139410c85f292f3) (w 0x108a4d3c38f072e 0x269433749dd8af6 0x10c44bc84410926 0x19ac293865b0cea)) (q (w 0x2e442188ed11ca 0x8ac0da82aa91cb 0x15cc15a82bb0cba 0x25e62b0827d0cbe) (w 0x149c33584571359 0x152428789790cb6 0x10c4472857b0a82 0x19d447688430172))) (q (q (w 0x12f448d48e58cce 0x111a48dc39511db 0x97a4bcc4cd134e 0x10044bc49a787ce) (w 0x246c3378663137a 0x2e4336843108fe 0x100421889da92f3 0xaec4a5497992f2)) (q (w 0x23944bc867493b7 0x27761dc89dc92f3 0x21a432e8131112d 0x149c32d843113ba) (w 0x19bc24684590cd6 0x2e44218663109e 0x210e23f866d068e 0x213e218857b0ffd)))))) (q (q (q (q (q (w 0x10c4225838f1105 0x1504287884f0cde 0x2e433686751086 0x56205cc8e512f2) (w 0x3b44a2484381b6 0x213e11582ac81db 0x199c46580b90ccd 0x132427040b98cea)) (q (w 0x251616282e291cb 0x15f24bcc22b11bd 0xc6423b49dd8a4e 0xe3403d87ec93bf) (w 0x11f422e834f070e 0x253c2a288f504b2 0xc644bf83fd07a6 0x1494335865b117e))) (q (q (w 0x253e33886630a46 0x1d0618d874107f9 0xc224f0c07b0719 0x253c4ea49e387a6) (w 0x253e47c80b90cca 0x13924eac48d0329 0x26b24f2c4c90432 0x199a4f3c54904fe)) (q (w 0x25741c5494f929e 0x27a618c878d0e82 0xff24f5c0c50559 0x22fc18c89e9018e) (w 0x19c44a7896493d3 0xc444bf494f8cce 0x1241c44965860a 0x26e61a489b893db)))) (q (q (q (w 0x1e7a4f7c0f31129 0x8142cf479f8a22 0x227e188889e93e3 0x9f44f9c16505c9) (w 0xaec15f865f0c5a 0x18b615a85630cba 0x15d24fac27d05c9 0x178c245462d8c5a)) (q (w 0xa043c445e38b7a 0x20e61b0883893ef 0x199420088ad13d1 0x216c4e249f98172) (w 0x25b4212485b84fe 0xe7c31685f292db 0x152c293865b0896 0x15f42b0866d097a))) (q (q (w 0x19d4339866f0a96 0xe1a2f9c9f90cd6 0xd3c1c4462d8666 0xf0c07983f88cdf) (w 0xef428b850493f3 0x227e44f83f693f7 0x253c22485f30b01 0x196c18c858a8be7)) (q (w 0x162e28f85210cd6 0x19942c588a30af9 0x102c30984010172 0x162e22485f30cea) (w 0x13822f9c3490e5d 0xe84246878d06c6 0x1cbe2a5857c8c27 0x2062451c349070d))))) (q (q (q (q (w 0x13dc4ef48198742 0x27f624688f5117e 0xfe42a282570a15 0x220a4ffc3bd0a2e) (w 0x280618483a50926 0x199c501c0670eb1 0x22a2502c34b0712 0xc2425b83a10e82)) (q (w 0xef42b086630882 0x20ea220c89f0786 0x2534336483b874a 0x124c1a784408cdb) (w 0xf0c3a088e50f9e 0x227c1de8819113e 0x281450048a98cc6 0x22444ff87cf0cba))) (q (q (w 0x27f4331845913f2 0x10043a086731152 0x19b232ec0b90cca 0x199433984011152) (w 0x31411848e58172 0x28161fc850b0ac6 0x197432d852711c9 0x10044fe866b0cea)) (q (w 0x196e05c86650ce6 0x145c4fd89ff1409 0x196c1d08a01077a 0x198c4fe88a908b2) (w 0x100433980b90cca 0x11662c5894f0892 0xc643c689390715 0x19761de88188cb7)))) (q (q (q (w 0x198e33188bf13d2 0x18d2339c3111275 0xe1a220c4410692 0xc443a0838b12ba) (w 0x227c1e18441074a 0x198c335851f0cda 0x110633a80b90cca 0x220a31ac22f0565)) (q (w 0xc0c2b0893b0666 0x23e422043a5874a 0x110622c858b129e 0x279a22cc361108d) (w 0x198e22b858b891a 0x2e433284430881 0x11062a6896a8173 0x23c2332c48d13bd))) (q (q (w 0xc7423d466b831e 0x23ec33a466d831e 0xf3c1e240b98172 0xff406388be908f) (w 0x225244fc3190886 0x1512454c0cb0186 0xcf447948bf84b2 0xc4c4e048e588ee)) (q (w 0xc441e183f691e3 0x24e63af82ac91f7 0x13824a7c1251119 0x2e2270c30906da) (w 0x9c07b40b9918a 0x25762468476918b 0x14624e0c1f705c5 0x27f62a189e987b2))))))) (q (q (q (q (q (q (w 0x126a4ffc44f08d5 0x25c42b94a05867a 0x281e22b88f292e3 0x282601380c7001d) (w 0x1a3a505c31b07f9 0x10c44204a0d8862 0x2846439868e941f 0xaba509c3190eb5)) (q (w 0x68c0ef4a158372 0x286613b868c942f 0x17b250dc8b907f9 0x115c25c4a1d8816) (w 0xe341d18354943f 0xff41e787449443 0x1a02511c5150636 0x153c2cc4a258862))) (q (q (w 0x289e03b81de8b33 0xb52514c1ff05ad 0x1672515c2730582 0x4bc2cd4a2d83f2) (w 0x9c416a4a2f8256 0x7e40bc4a31856e 0x2896512868e9467 0x7a601181e90321)) (q (w 0x141251ac4330849 0x7ca51bc3d9079e 0x84c0f84a3980fa 0x28f60dd82ae9477) (w 0x28da51fc1fd1261 0x1ca433b4a4188ae 0x11c426f81f29487 0x291e10681f0948b)))) (q (q (q (w 0x7d2524c0830719 0x110c2c04a4b832e 0x293e01581f4949b 0x29460f981c303e9) (w 0xd52529c21303e5 0xd8c1a94a5586be 0x24fa52bc4b90966 0x8bc1564a59842a)) (q (w 0x29762ca857c94b7 0x297e0a680bf02a1 0x298605883411125 0x298e15780c90555) (w 0x52a532c36d107d 0x109a533c14903a2 0x4940ad4427868e 0x29ae0d284a094d3))) (q (q (w 0x29b618d807f0715 0x1502537c17b03c1 0x28241fe49c7938e 0x7240f84a7187ee) (w 0x8343ef44dd89ba 0x29d623f84d694e7 0xff253bc35f0761 0x3140074a79908e)) (q (w 0x29f6118850c94f7 0xff252aca550715 0xc824dac38b136a 0xffc1fc8a7f8662) (w 0x2a0e4de85449503 0x98a542c2071261 0x7242714a878316 0x2a2e0c8847c9513))))) (q (q (q (q (w 0xc6c28a83cf07f9 0x2a3e19e847a951b 0x2a2a548c31908f9 0x6544d74a938632) (w 0x2a5e53c83fe952b 0x5fe0c2817f1011 0x17da0c2c7c905a9 0x11fc2694a998402)) (q (w 0xd9c1db4a9b8a92 0x20cc4da8894953b 0xf943a249b58632 0x85c4a243e5879e) (w 0x2a86228846a953f 0x2a8e19e833307f9 0x14a552c1a50529 0x29fa553c1c903aa))) (q (q (w 0x29fe1ff83f9004a 0x2aa654a8023135d 0x2aae011802508f9 0xfe2556c17b03c5) (w 0x1da43394aaf819a 0x68c25a46738606 0x2ace24684789563 0xd5255ac21f0529)) (q (w 0xc4c5474ab78956 0x2a3e23981948627 0x12e2277c45109dd 0x1cda55cc4b306c6) (w 0x22ea39bc5930732 0x1a42ff4abb8b0a 0xe6426b4abd80ee 0x2b0603b815c957f)))) (q (q (q (w 0x18da561c59112f5 0x2b1e34b8ac58246 0x1c52564c4c90965 0x13c1a94acb8b26) (w 0x74c2c082af0886 0x6d455c84b90966 0x141c28280cd0462 0x2b3e2c284d0959b)) (q (w 0x2b4625981d3055d 0x1ada569c0770d55 0x7ba56ac60b041e 0x11c4ac4ad7838a) (w 0x8ca4acc1f103de 0x2b6615782a90ac6 0x2b6e1578a6312b1 0x6b41574add835a))) (q (q (w 0x2b86106895895bf 0x2b8e28389350a35 0xa12572c3470d59 0xe5c2254ae784aa) (w 0x2bae1a3889695d3 0xaba576c34706f9 0x1b7a577c1ad1052 0x1912578c397073e)) (q (w 0x1f7a579c4310866 0x14dc35a4af58992 0x190c20586108a6f 0x1bc4205861e95ef) (w 0x2a8e551849895f3 0x1d2257dc3971339 0x102c3ee4afd876a 0x167c2ec82f095ff)))))) (q (q (q (q (q (w 0x2c0e1e18a809603 0x992582c20b0c0d 0x159452b4b078312 0x2c2e21884249613) (w 0x1bca52dc56314b5 0x2c3657986390876 0x158c54b4b0f8892 0xaa40628ad8952f)) (q (w 0x2c4e1cf89089623 0x12e2584c1bb1611 0x143c4a34b158376 0x2c5e22784a0928f) (w 0x2c661fc802901ed 0x2c6e555818d03e5 0xda419c84d9075d 0x8401381f2963b))) (q (q (w 0x974590ca7b163f 0x158422d4b2384c6 0x2b22592c4b7096a 0xcf424b4b278362) (w 0x2352594c5430a8a 0x2ca428c83d9060a 0xecc18183b49657 0xed618383b08767)) (q (w 0x2cb60e481cf03dd 0x138a597c4f908b5 0x11c40f74b31891a 0x2cd62ca82d49667) (w 0x77a59bc5951221 0xeb41844b39957a 0x2cf629f8a049677 0xcc619e83310e65)))) (q (q (q (w 0x115c2b088cf0a59 0x233e027813c8e67 0x1c6a59fc27d1289 0x9725a0c5870b1a) (w 0xce424d4b4384fa 0x2d1e0e987de968b 0x8d25a4c27d0a91 0x2d3627d8b4b819a)) (q (w 0x97a5a7c3470e1d 0xd040554b51969a 0xfdc19988da96a7 0x2d5e02481ee96ab) (w 0x9745acc0c50469 0x3c41314b5b84c6 0x2d7e16582e496bb 0x6f43b64b6184f6))) (q (q (w 0x2d5e5ab81f28edb 0x2b3251fc587147d 0xa8412e4acd8ac2 0xd543914b6396b6) (w 0x81c26a4b658606 0xcd401b4b678b26 0xcd61fe811d0056 0x2da634483950cfd)) (q (w 0x16c25b5c59109ad 0x48c14b4b6d8246 0x1dc33f4b6f857e 0x2dce15c82d696e3) (w 0x282222ec2f908b9 0x15842964a0985ee 0x26562b289948a5b 0x20ca520c5611481))))) (q (q (q (q (w 0xbd441c48338886 0x116617b84589073 0x24c24c7c565131d 0x161441849318b12) (w 0x18d62b1863496eb 0x29b241dc4431075 0x110c5464a6d8886 0x1e7e2c1879e951b)) (q (w 0x291a2ccc5850b31 0x3d45834b778362 0x1d062218740960f 0x28aa4b2c44312c9) (w 0x15fc1d24a2b8b06 0x2a5e2bf8a96874b 0x29aa4d2c5911349 0x1c3aa4a6b8aba))) (q (q (w 0x16ee17785ba8eab 0x196a42fc55310bd 0x11942f1465b8886 0x2a162c98a848bc7) (w 0x19ca4c8c5651321 0x110c4da46738886 0xf9617b83e4936b 0x275a5bcc58310d9)) (q (w 0x158448649d7881e 0x2dee2c48572921b 0x5fa511c0071445 0x1634226417182e2) (w 0x2a6e2c28a9a82ff 0x22e04580030119 0x12c4259805106a5 0x120e2c88482811b)))) (q (q (q (w 0x259247dc44311f5 0xf8c1f249658826 0x2de62a68b7887cb 0x288a4cec5871339) (w 0x148c4af4a238886 0x1d362c9874c96fb 0x252a4edc59513b5 0x844ba494b8b2a)) (q (w 0x2dfe1618b7a92eb 0x7b25c0c2670fe1 0x11cc0cb41ed838a 0xe5c3074b838056) (w 0x7240f74b858dca 0x2c0068784970f 0x12be25781f09713 0x11aa5c5c35f06a5))) (q (q (w 0xee45404b8d88fe 0x8d40028194971f 0xff25c9cb631723 0x841314b958642) (w 0x2e660c58b28972f 0x221a5cdc0cb0a19 0x98a443cb89045a 0x1344ac4b899732)) (q (w 0x2e7e256845c973b 0x254623c89510935 0xc3a5d0c1d105cd 0x12342a146618cc2) (w 0x17262e487c49747 0x4da5d2c1ad14c5 0x6c40f74ba78186 0x2eae16287b09753))))))))) (q (q (q (q (q (q (q (q (w 0x24525d6c3410071 0xea40b44baf881e 0x2ece0238ad89763 0x16025dac217167d) (w 0x3c412f4bb787d6 0x2eee2b182aa9773 0x134a5dec22b15c5 0x1409b4bbf897a)) (q (w 0x2f0e0c589509783 0x14625e2c2091289 0xe643704bc787a6 0x14443884bc98c16) (w 0x25043844bcb8e2a 0x1c5437686df0c7e 0x190c21a86f0979b 0xabc0278136979f))) (q (q (w 0xce43164bd194c6 0x82456d462d892e 0xbe417a899097a7 0x2f5621a85989323) (w 0x25ebc4310b31 0xb141724bd981be 0x2f7622188c697b7 0xaba5b0c16316c1)) (q (w 0x1f40fa4bdf8592 0x2f8e1158bba97c3 0x97a5f2c1330551 0x70c1734be781e6) (w 0x2fae1f6847c97d3 0x26da5f6c5650965 0xad415549b781e6 0x2e5e0118b9697df)))) (q (q (q (w 0x2fc619c83370a91 0x20a25f9c22b0a31 0x7d25fac2b3008e 0x8340f74bf78312) (w 0x2fd65fa82aa97f3 0x2f9a5fdc1cb16ad 0x30c12f4bfd8452 0xaa2600c2b317ff)) (q (w 0x12ca5ffc22917fe 0x62c5fc4c03839e 0x301e0c5825c980b 0x15ca604c4430711) (w 0x2d224a3c425128e 0x27a42a44c0b93fa 0x222606c54313d3 0x74c26e82e70132))) (q (q (w 0x85c273800909c6 0x9c141819101ee 0xfd42a4847b04b2 0x1376221848d07d6) (w 0x1422607c2830a89 0x1b5a608c563125e 0x48c31c4c138886 0x305e0ad8759182b)) (q (w 0xa6260cc48d1359 0x15643fa4c1b8aba 0x30560988c148feb 0x88a60ec34710fd) (w 0x2d5a60fc5270306 0x1e1a610c00f032e 0x1b43704c2396ae 0x15642aa869e984b))))) (q (q (q (q (w 0x30a62938702984f 0x30ae33b81a50d0d 0x2342616c58d0af9 0x88a468c6170b1a) (w 0x15fc41e42238a4a 0x30be0928630907b 0x932618c7590f01 0x30ce2fb869d00d2)) (q (w 0x77a61ac06914d1 0x1a40ad4c3780d2 0x30da61dc1311873 0xea42734c3d834a) (w 0x77401e8808987f 0xaec2cc403d83c2 0x31060d181dc9013 0xb52621c3d90a35))) (q (q (w 0x6741874c4584d6 0x3bc007419d88d2 0x1dc0f04c4781d6 0x312e034815c9893) (w 0x89c24585b50bc9 0x143c4d842398472 0xcec04b80368917 0x20b438e86b4812f)) (q (w 0x179625e8a6a8b6b 0xb9a38ec0090461 0x9540f7482d841e 0xc0445549b18556) (w 0x1422626c2f905ee 0x8541734c4f8456 0x314e0c58b2c98a3 0x15e415b827305a5)))) (q (q (q (w 0x7540e780ac85a7 0x315e215814c98ab 0x171262cc2c10b3d 0x233262dc439086e) (w 0x13ac5ad48cd880e 0x1344196844c98bb 0x6e45fa4c5f873a 0x31861a2887e97eb)) (q (w 0x1fba631c2670e99 0xd7426247ef80fe 0x13160de81f086bb 0x7c2632c0790fa9) (w 0x11fc4714c678106 0x31a61a2887691c7 0xb52635c08514a1 0x15ec2b9452f8a5e))) (q (q (w 0x4b42cb452f8a5e 0x31be0fb893098db 0x2cc2638c74b09c9 0x4c414b4c738392) (w 0x31de136877298eb 0x2c4a63cc06703e5 0xafc5ea4b138b0a 0x31ee072859697ab)) (q (w 0xc2263ec24305a9 0xeac1d6841b127a 0x9ac59a4c7f90f6 0x320e2a98b6e9903) (w 0x51a642c06b0edd 0x8c0cb4c87839a 0x322e2c982d89913 0xe225b9c59516e5)))))) (q (q (q (q (q (w 0x15f254ec723153a 0x7fc4984c8d8aba 0x7741228294991f 0xaec2c48988848b) (w 0x11b419384889923 0x154c122432788d6 0xdb418442458576 0x287a235c4e50fce)) (q (w 0x86c61f446d8ac2 0x1f9e0948c6c8913 0xc9a50fc0e318f5 0x1dc0f14c3f82ee) (w 0x1cc037859a98db 0x324e066823098f7 0x251a235c3d708d5 0x251e2a984310262))) (q (q (w 0x280c0c58c6f03e5 0x325e297857c992b 0x154c098813b128d 0x169c2e8840c8277) (w 0x70c0e784b68b4f 0x139c26689ba8ba3 0xeac59d494789ca 0x1ca259dc9471377)) (q (w 0x2d5c5904c9981b6 0x2c860c58a8704ba 0x1f9a591cb571645 0x326e0ae815b002e) (w 0x123e24783ad09cd 0x77a64ec0770eb1 0x9b416a406d80da 0x153c2a886ea993f)))) (q (q (q (w 0x328e2a686ee9943 0x329638d84310de1 0x1bc2653c01d0235 0x1a02654c71b0bda) (w 0x7f44104cab8bda 0x32be410868e995b 0x2f7a4c6c1b91319 0x71c0a74cb1826a)) (q (w 0x32d62bf892c9967 0x32de0e981c9055d 0x7ca65ccb7d0e19 0x7f416b4cbb810a) (w 0xe7c25e8b66997b 0x32ce65982ae96cf 0x32fe21885510ae5 0x151408d8517122d))) (q (q (w 0x330e22b8ab89983 0x328a265c4cb096d 0xb0c31b4ca38aa2 0x331e4d28708998b) (w 0xc22664c50f16f5 0x6ec5f04ccb86b2 0x1b7c24686da97c3 0x333e57485f4999b)) (q (w 0x33460e981cb1661 0x2cea669cb0d0895 0x155c3794cd58432 0x6d42654cd78e32) (w 0x336621886ac8997 0x57266dc5510d59 0x7d266ec0b915a6 0x26451d4cdf810a))))) (q (q (q (q (w 0x55e034815699c3 0x1a22671c39f1061 0xda672c685091a 0xe543044ce78682) (w 0x2162578caf10bfe 0x33a62bf89450386 0x8ac66bcca319ad 0x1e9e2bf87a699d7)) (q (w 0x15fc0a2813f0559 0x33be1ee8bf299db 0x113421883970dad 0x82c0f84cf18892) (w 0x2d4a67ac1ad19e7 0x1e40f84b5397e2 0x205c50c861497e3 0x205c13786189433))) (q (q (w 0x205e246854884df 0x2e8c2a483d917e5 0xe5c3004cf7891a 0x33ee13a817899f3) (w 0x1c2a67ec8ad0155 0x237267fc5570ab6 0x2bc422648dd83fe 0x255e4ab86ac9a03)) (q (w 0x23e2681caf10895 0x7f40364d058856 0x1b8c65685fe80db 0x1b6c29387f29a0f) (w 0x304c684c6e50cfe 0x343655e815a9a17 0x2cec24b4d0f8242 0x145c0058035013e)))) (q (q (q (w 0x298c11981371982 0x15140b0857f0556 0xfec5a983209a23 0x4dc002892f011e) (w 0x344402681c3038e 0x1de420b81610afe 0x1b7c0ff8a9a9a23 0x2bb254dc6e50d56)) (q (w 0x1bb43848d1380ee 0x12ec54d8d15934a 0x27c1fd81d70616 0x4dc66084fb00ae) (w 0x15fc1558a630466 0x330620b854502c2 0x345433f89530dc1 0xc2c237850d19ae))) (q (q (w 0x13409b892f07f6 0x34442468cc10546 0x1de420b81610afe 0x2fc06c492f8172) (w 0x330618280350236 0x2fe05f83e101b1 0x1b7436f84bd1535 0x13dc22e4a9b8dca)) (q (w 0x345418583fb08fa 0x64427284971536 0x330408d80310142 0x2e449781cb03a6) (w 0x105c2a280bf0ef2 0xb0c16b492f82c2 0x269438a863f0d6a 0x125c54d8b5303ee))))))) (q (q (q (q (q (q (w 0x13e428b8a8b19aa 0x2a6e2a280b90466 0x2a6c3d381cb19f9 0x4dc0058057008e) (w 0x3bc075810107ea 0x1de420b8161125e 0x18dc2a88b7e8203 0x24be60986e50d56)) (q (w 0x2f4411984f90971 0x2a6e2bf82ab14c6 0x139424b846f07f5 0x330408d80a1013e) (w 0x4dc06580eb02c2 0x1fac0e9804f0966 0x2fc2bf81b51536 0x1de42a2810102c2))) (q (q (w 0x5844308b0d082e 0x2fe22180b91a1e 0x7f4589824d1999 0x1b9433f86ab0bfe) (w 0x1bb2080cabd1826 0x77a54dc7150862 0x18025a9c0b90b6a 0xfea660c60f0862)) (q (w 0x13ec62388b99172 0xec418382ff0a32 0x2d4c24984e5071e 0x2e40d18abd0202) (w 0x105c3bc8545082e 0xab40e181b30392 0x110c2bf82c9055e 0x29a2080c16d017e)))) (q (q (q (w 0x1bb431f8b5380ee 0xf8448b4ccd934a 0x32de2bf8cb699fb 0x2b4c688ca690c65) (w 0x232268bc6ad1a2b 0x2e44978ccd0432 0x58420b85450a1e 0x32dc0b08861161a)) (q (w 0x2fe22180bf0202 0xec2080cd0f0171 0x340c4c384e506ce 0xabc0e181c7029e) (w 0x21842bf8101196e 0x48465941018592 0x15fc080842b02b6 0x110c05c8abd0592))) (q (q (w 0x4060b680bf020e 0x1b9435587f10c6d 0x18fc1618714925f 0x346602381369a1f) (w 0x1dc0ad4d1b8156 0x1bb268fc1211a3b 0x14a690c63f024a 0xbdc066800f0366)) (q (w 0xd1418583fb005a 0x26c04c837906f6 0x2cc42728193071e 0x56a04dccb70432) (w 0x1dc4d2809b1a42 0x2e44978d1f196a 0x4440808161161a 0x2fc13381130206))))) (q (q (q (q (w 0xc841fd409b8886 0x19fc68386aa817f 0xb042de8a328203 0x17b416a88210806) (w 0x180c306860104da 0xe4c1c885fb0be2 0x14843f945f1872e 0x333c2f8844a8bf7)) (q (w 0x1a3c656860e8be3 0x1fca2f8c5f10e36 0x180e35d86ad0f5e 0x10c43788cad0d01) (w 0x2084657871a9043 0x180c2f88cc103fa 0x1fc2080c8610202 0x1b8c31b85f184da))) (q (q (w 0x180e372867f0d56 0x17c637885f10c71 0x17ec03b8a690c85 0xb0c64b45f18be2) (w 0x1a34497c5511043 0x17c62f886810c5e 0x17c43798a690c89 0x1ebc46545f180ee)) (q (w 0x17c4656c6bb0d5a 0x5844308b0d0c06 0x2e4221809b0202 0x40620f857c8137) (w 0x107e3218a690de1 0x275c06a8ca70329 0x9fc0788263082e 0x105c0b6854517e6)))) (q (q (q (w 0x17c604d827f1772 0x180e23983c507f5 0x46c018819513ae 0x8ac2a2826319fa) (w 0x2ee420b80f10ef2 0x9fc3f285f102c2 0x115c57145f18136 0xb624ebc57f0456)) (q (w 0x33c42be8ca78a66 0x304c37281fd0aa2 0x2422657c6e30bfe 0x1c6c30686f1072e) (w 0x335c299857c999f 0x99c5dc822b0892 0x68c5564d0785b2 0x182a690cbe310aa))) (q (q (w 0x325c15a8d2110da 0x7f4300860f0aa2 0x2e455e80f11a0e 0x2ee4675857c9a0f) (w 0x113416c82670a66 0x341c660839703fa 0x2e46578ccf0172 0x333e099800e995f)) (q (w 0xc941ad842d0b4d 0xdec1bc844b089a 0x1bec30686f1072e 0x3c469043258d9e) (w 0x1ef4657809a86b7 0x1ab2657c4430be2 0x256c35b4ceb9212 0xe5c67586ba9a0f)))))) (q (q (q (q (q (w 0x110c65786ab0bf2 0x1b92657c5f10f7a 0x1b8c6098637125e 0xad44c4492f961a) (w 0x33ae115835b1772 0x208631c88210de5 0xb0c320851d0fe5 0x256c38c4d21992e)) (q (w 0x33ac66b88211a42 0x2c343de8077083e 0x110c410c7bd125e 0x58404d85f10172) (w 0x32bc0b08d17195e 0x56a04dc4430172 0x1d6437745f18246 0x87c3a8888e995f))) (q (q (w 0x18e437987519906 0x34863e482d699d7 0x348e36d8c7f0dc1 0x15f2692c5530de5) (w 0xa3c0ad4d278f86 0x4144ea8548851f 0x9fc12f825d1226 0x34ae21886a69a53)) (q (w 0x2422696ca6f04c5 0x17dc1cb86a70b2a 0x34be22186970d32 0x110c55e87591825) (w 0x7f449886f29a63 0x32743004d33993a 0x2e46988d331a6b 0xb5c14681de9a67)))) (q (q (q (w 0x34d40fe859502b6 0x110c55e8d2f1a62 0x18c2146c09b0172 0x34be34b869916a6) (w 0xb5c0edc1db0531 0x18dc2af82b91a63 0x110c03b8c13158a 0x190a15ccc170b2a)) (q (w 0x2ee2562c62f0a42 0x34ba69ac267043e 0x110c04d80b90572 0x1ab2146c28d02c2) (w 0x1a4415ccad30eb2 0x2e4221828d1a6f 0x1a0c3ce409b8136 0x1e762a8868e851b))) (q (q (w 0xb5a69cccd70af9 0xbcc23b4d3b8b2a 0x29d42a44d3d85f2 0x1116200844514eb) (w 0x1c6a69fc59505b1 0x15543774d418aa2 0x10f267fccff0dd6 0x3c06a82ff85fe)) (q (w 0x2f7c0a681470366 0x350e2bf82c900be 0x12ca5e0c0031781 0x35162bf8cb7036a) (w 0x17c6a3c1c3014d 0x6cc5ef4d4997be 0x2e5c6a44d4b8afe 0x51a6a4c57f0062))))) (q (q (q (q (w 0x15fc16482af038e 0xb442b485349a9b 0x263c3af42d18b2a 0x3a2b4c57f055a) (w 0x1f943688d491a96 0x261c53b84e49a93 0xc002813c9a9f 0x354e49887149aa3)) (q (w 0x233a6aac1310ced 0x1d3a6abc37114be 0x323c36f474f8192 0x30f60fe8c3c9ab3) (w 0x5626adc55f1a49 0x7846aec073145e 0x9a4120824302f2 0x304c36c864d0d7a))) (q (q (w 0x297416c84430cfe 0x165405c86e50582 0x357e2ca82d70886 0x348a6b0c5510dc9) (w 0x297435f85270a4a 0x7fc0fe86df0bfe 0x2e433f8d5f03ee 0x348e2218c131ac2)) (q (w 0x1f4c6afc1351a95 0x151400e8cfd1ac7 0x97c08e81190fca 0x348c078827f04c6) (w 0x348e20b84430136 0xb64120c2411891 0x66c6244d658b2a 0x3e416082d9051a)))) (q (q (q (w 0x29746b286470b2a 0xc9a0cdc59505ae 0x177437481770306 0x1bb462c86630bb2) (w 0x15ac16c88dd04d2 0x15342bd80b90b2a 0x1bac32786e71946 0x1a0416b85510a9e)) (q (w 0x2e42ca819b0aa2 0x66e6b2868e82ef 0x16541ca81011349 0x9343db410180ee) (w 0x99c3bc81010d1e 0x1bcc03b859505b2 0x2e420b81770336 0x162c17c8c7e8203))) (q (q (w 0x149437486ef02ef 0x180452e819b8a4e 0x9a620b86810dda 0x5740ad812f143d) (w 0x2014157428d945a 0x5740ad82490242 0xad403b8a5d0afe 0xabc00a8804864f)) (q (w 0x5740ad8121145e 0x191c33d85dd9466 0xad416083270d06 0x572193c0770afe) (w 0x201603b859518fa 0x36c17b82f307f5 0x145c0ae8b3b143f 0x99c29185450d16)))))))) (q (q (q (q (q (q (q (w 0x17d44a582d50d0a 0x297419388050d12 0x1dc20b85950862 0xc9e0fe81ff03ee) (w 0x68c05c824903c5 0x484347857f055e 0x2e403b815d02b6 0x1a3c29387b6900b)) (q (w 0x201415a89890ef2 0x1654134832714ba 0x4040fe81ff03ee 0x264a134c0b91a46) (w 0xc19043278afe 0xd7c281835307f6 0x2b244c384e5196a 0x15fc65b81c50fd6))) (q (q (w 0x36c09083270886 0x1bac331815d02b6 0x1dc20b854f1946 0x7fc376826903ee) (w 0x1bcc05c8d230202 0x175c2ed8c3e864f 0x5740ad80e5145e 0x1c3c33187070306)) (q (w 0x1a3c32c86d319ae 0x2e40fc81ff082e 0x155c2ad85510af6 0x9a419385510e2a) (w 0x348c03b810103fe 0x180c0ca41018172 0x46400e822b07c2 0x1f943bc8545023a)))) (q (q (q (w 0x9a613f826304be 0x26c20b810101e2 0xc9e6b28a5c8203 0x1bec36782c10519) (w 0xa3637180770cae 0xb5452e824302b9 0x1b8c03b8595051a 0x1b8c37883270e36)) (q (w 0x40434680b90886 0xa3608086f11a82 0x48416c82671a91 0x1dc534864302b6) (w 0x165437884430dc6 0x441148d42864f 0x56c0908a2f055a 0x15fc16088211466))) (q (q (w 0x1bc432b86fb0d9e 0x110c3718077064a 0x1c6c15a80f90b2a 0x1b8c03b8325064e) (w 0xa3407c85950886 0xc9608080b90136 0x17840d98cb11041 0x15fc13387e501da)) (q (w 0x148c38282d50886 0x1b8c03b835b0e2e 0xb2420f43278886 0x1dc1928a5d064e) (w 0xa342ca84430dc6 0x1bc46a081010172 0x148452e41018202 0xc961368d3e851b))))) (q (q (q (q (w 0x24ba193cd610519 0x1474370441f8592 0x110c6b08c128baf 0x1f4c099892e8c07) (w 0x110c2bf82ad0f4e 0x8ac42a818f083e 0x147c28e86db0dc2 0x297407884430a56)) (q (w 0x304c193867f0c06 0x112a193c4430b2a 0x101c20185bd0722 0xb042b682d11466) (w 0x1b0432786e70b2a 0x297437983250a42 0x2e419386810a42 0x16543408c9f0202))) (q (q (w 0x14cc50842d18202 0x165416c826d14ba 0x165416c826d0f3a 0x56c0908992864b) (w 0xad403b857f0e1e 0xb44146855b0aa2 0x100e08080b9064e 0x1dc2bf82c10bb9)) (q (w 0xbcc5454407856a 0x1a3a20fc2f9000e 0x19ec3238683080e 0xc9c16883250806) (w 0x327a192c0b90202 0x10c464b44038b2a 0x9cc2ee45338b2a 0x1a3a2b6c0770afe)))) (q (q (q (w 0xb4419284030a66 0xc94201879d0202 0x2972168c10105a2 0xc96377851d19ae) (w 0x1f940768d4b0b85 0x99c38186410242 0x256c28f8a6902b6 0x17762ca8a5d05b2)) (q (w 0x147436586f9080d 0xd6c19285dd14ba 0xc9605c8077056a 0xc9452e851d0e31) (w 0x2e403b82b506b6 0x101e28e8a5c864b 0xad41ad83250caa 0xd6c66b80b900ee))) (q (q (w 0xc9605c8077056a 0x101e1ad84070ddd 0x101c331c2c91041 0xb4403b852b0886) (w 0x101e08080b9064e 0x2e4367c35b19ad 0x198e22186628f3b 0x1dc29584070f3a)) (q (w 0x2e4080832705a2 0x1be42b682d4880f 0x297428e86550d96 0x165403b835b0bba) (w 0x14ac33183250172 0x40405c832705a2 0x198c3674325880e 0xc9c03b82d1064a)))))) (q (q (q (q (q (w 0x40605c81010a56 0x7dc0ff819b0dd9 0x2e46998a5d1aca 0x349420b8c130d32) (w 0xfea0cdc6990d02 0x4745a6801d151e 0x1de45dc854504c6 0x66c07882d184fe)) (q (w 0x1b920cdc6f1082e 0x165469843258576 0xc943ac81310abe 0xc9e22180b90d2e) (w 0x1a821adcd330bed 0x327434e86a302ee 0x7dc0ff81fd06b6 0x2e46b285270a4a))) (q (q (w 0x327433b4177882e 0x66c1938a5d02ee 0x5de05c809b0202 0xc9c0bb8c9d0d49) (w 0x2e404d81010336 0xc9e2af877c82ef 0xb46078841705a1 0x1a941adcc9d0dc5)) (q (w 0x66c193817705a2 0x40422180b90136 0x66e146868082ef 0x101e22183250d2d) (w 0x15b664e828d0ced 0x19fa203c19b080e 0x101c2b68595193e 0xa3a0cdc4430336)))) (q (q (q (w 0x1a0464f8c1300ee 0x2e40cd85950d32 0x66e05c819b064e 0xdea147c2bb0de5) (w 0x325c62d83931936 0x167c37980770b2a 0x34ec0fc8273145a 0xa3c373864f0d82)) (q (w 0x1a6414782d51826 0x99c69642738b2a 0x165416c80f1051f 0xc9e221869700ee) (w 0x540f18aed0355 0x16bc517812f002e 0x28b4519815b02ba 0xc9c35380770582))) (q (q (w 0x1924349869b0d2e 0x2e40cd82730886 0xaec22186e4802f 0x5dc1398017193a) (w 0x1a9a00bc0b90202 0x6ae05c82730a66 0x165416a8d35052d 0x9cc00b81ab0262)) (q (w 0x4040bb819b0172 0x5de6ad877e802f 0x3a00bc101002e 0x1cea080c7a71226) (w 0x13240eb419b8b12 0x15120d5c05f036a 0x744ea427397e6 0x101e2bf8a56864f))))) (q (q (q (q (w 0x9a2299c57f13a1 0x2402134c0f1082e 0x10c4383456d898e 0x1c542a787088b5f) (w 0x1bcc2ad870e8bbb 0x342e046639942 0x154437646938016 0x12f436f46cf8e2a)) (q (w 0x9b4371477d8dba 0x10cc4d2477f8cfe 0x193c360878a8f3b 0x2cbc594478b8dce) (w 0x1f960e984e28f6f 0x201638784310dd5 0x20862bf81c50965 0x24062828c930a0d))) (q (q (w 0xbd44d149138afe 0x154435d492f85f2 0x19e44ee86b09327 0x284466d86ba9423) (w 0x8642fc4a11802e 0x28b61c7839709ca 0x1ad2508c8611421 0x246c35a4a5790ee)) (q (w 0x105c4f3858b08fe 0x2a3e00b8a110d56 0x2a3c576c7af0af9 0x15ca547c54f002e) (w 0x1a4428784f917de 0x1ad40d181a511ea 0x15fc20b849f094a 0x10c41a3844f0a9e)))) (q (q (q (w 0x1ab42a786ab15da 0x284435d8a8f08ba 0x110c00b865f0d66 0x12ec634852c894b) (w 0x149435b86bb159e 0x1aac1ca86790afa 0x162c23f86b51326 0x1294508841713ce)) (q (w 0x1ab400b865f15a6 0x254c35b49e7802e 0x129450889e708ae 0x1ab2547c0170cf2) (w 0x115c35b8a8f0aae 0x5c2528a1113ce 0x235e46b8ab8894b 0x110c00b84a51959))) (q (q (w 0x162e20b858a894b 0xb42252c8610949 0x26e252809b04d2 0x1ab44c9889d0d61) (w 0x9a600b809b0d72 0x9a2168c1a511f9 0x87c168426990c2 0x10cc44048fd8d22)) (q (w 0x279e68386b89327 0x15fc5de88fd15c5 0xaaa47ec6bb0a9e 0x7840d181f70fca) (w 0x11c452b857f03c6 0x1a44115885502f6 0x10c44f388fd10fe 0x3c456986ad068e))))))) (q (q (q (q (q (q (w 0x26c3de8269094a 0x1acc35d86ab0cbe 0x255a47ec443002e 0x26c3d686b70f7a) (w 0x8b40074957802e 0x28461a2889693cf 0x68c14d4a5788da 0x1a4410f813114ae)) (q (w 0x1aec4eb8ae30aa2 0x15fc4ab84570d5a 0x23f404d8269094a 0x148c3424017802e) (w 0x30a4345409b8a4a 0x12962be82698136 0x309c351855d0e15 0x23f64fe89cc8d0b))) (q (q (w 0x255e2a685550e1d 0x2536385894d0e31 0x9a44a689570949 0x11445c688fc894b) (w 0x1c1c38c870f0306 0xa0413485870d1e 0x2e400b84a51682 0x1296342857c88a3)) (q (w 0x1de423f891b19c9 0x14943e548fd8502 0x14ca4a6c6870e1e 0x25324ebc2e70386) (w 0x58c4eb49fd92be 0x23f434749d7858e 0x1474292868d0cfe 0x11444a6846713fa)))) (q (q (q (w 0x200417148fd802e 0x1dc0988299056a 0x148438b86ef0502 0x1a1435181a5094a) (w 0x1b8434580b9002e 0x1bba252c8fd0e16 0x12944eb86411326 0x5c47e86e10e16)) (q (w 0x2d042c58714894b 0x114422e85870b22 0x30ec2ff4451894a 0x18f403b85f0894b) (w 0x305a2c5c69f0dba 0x1d6c2be463d80ee 0x1a6431e86d69003 0x23f61e183fa8c7b))) (q (q (w 0x253637885210d01 0x15f44c9cac514d2 0x1bc24fecabd13af 0xb9a52bc70d0ab6) (w 0x85c4e24a8f82ce 0xfc41f1811895db 0x2e363c480169677 0x13945dec38f19a5)) (q (w 0xb9c1658bef83a6 0xb8a613c017042e 0x58c140821717de 0x18f25f7c017184e) (w 0x1f0c4fe4c2994d2 0x309c0b1816717de 0x22325f7c0b9002e 0x59c322860f0246))))) (q (q (q (q (w 0x1a9c3728aed02c6 0x5c5f785871682 0x27de4fb801695db 0x2fbe2c885870e29) (w 0x309e35081a50e11 0x1b7c3848aeb0dd9 0x53409084d70e2a 0x126c1818305087a)) (q (w 0x30fe5788bef08fe 0x45c28480d30461 0xfbc1f4831f006e 0xd0c2bf831507ea) (w 0x3546ab851b0612 0x10ac0a8814d0216 0x30fc226844b0802 0x2bc41d9857d0eb6))) (q (q (w 0xb6c10a81cd039e 0x2fbc49f81f716be 0xb6e3e1857f189a 0x74405680671851) (w 0x2b14225838f05ce 0x349c2258af1042a 0x5c4fb82db161a 0x2bb45f784510172)) (q (w 0x27de3ac86a685b7 0x59c5788bef19a5 0x2bb416d8b5f82c6 0x25a400b42db802e) (w 0x31a6140894495db 0x1c6a63fc6630af9 0x275a649c68f0a42 0x58c6348b410cc6)))) (q (q (q (w 0x2bb40b38abd042e 0x275e16d80b9002e 0x15f2576c28117b5 0x10041fd4c6997de) (w 0x11dc22385031937 0x253418f8c3f0862 0x3bc634875b1926 0x2fbc09a86630ebe)) (q (w 0x30fe578857f189a 0x30fc331899318d1 0x73455e82af0556 0x2bb416282150386) (w 0x5c2bf896703ee 0x275c16d84510172 0xb6e00b89d716be 0x114607888c11771))) (q (q (w 0x2682460c0f11a59 0xc9c08d499382ce 0x245c078841704c6 0x138c4c383b1060e) (w 0xb8c69481d309ca 0x9ec4c982e902c6 0x1142193c01705b6 0xdc22683070802)) (q (w 0x261c076838f0762 0xc9c0e987df09ca 0x264c17482e302c6 0x3b600b82db04f6) (w 0x1a9c69481a51569 0x15dc2c38b410e1e 0xba417182b501da 0x5c16d827b0172)))))) (q (q (q (q (q (w 0x2e455e88c081db 0x264c07681f7064f 0x3b600b82db04f6 0x1a5a4ebc39516e9) (w 0x59c3c44ab580ee 0x2bb600b82db04f6 0x1a8261fc1630f11 0x98c0bd88071532)) (q (w 0x34b254ccabd1332 0x162c55e8a991332 0x5c16d827b16c2 0x3b605c80ed15da) (w 0x85c2c5c27b1289 0x9ec0b38bda9533 0x2d8629186fe95db 0x2af42c581f71181))) (q (q (w 0x9ec05c80ed15da 0x1a9a076c01705b6 0xb6e2fb863115f6 0x18c42c5ca690d31) (w 0x13246a787ea9183 0xb6c34b4aed8afe 0x2bee60b88c085b7 0x59c05c8bdb957a)) (q (w 0x2e3600b8b8d02c6 0x30a660b8c290c61 0x19fc56387f50dc1 0x2b1e03b83788feb) (w 0x115c56387f50d2d 0x2b243ef838f068a 0x13244f281c50fd6 0xad4140857f127e)))) (q (q (q (w 0x1fd60b3821b05ce 0x24fe2ac85530e31 0x24fc353854d0d45 0x328657682e6993f) (w 0x1a94651c5211859 0x2af460b8cad8cee 0xa043fa8ca102c6 0x5c0768b8d0172)) (q (w 0x14b449f82da99b7 0x13944c387df14ee 0x32840b18cdb0992 0x2e341408b410fea) (w 0x85c00b80ed0172 0xd41d7452d802e 0xd605680a706be 0x23c00c8b8b0161))) (q (q (w 0x7443f580350096 0x3b42bf816705ce 0x1b8a01ac0170a5a 0x1fd6563867f1946) (w 0x1b9438a89430c1d 0x2bc43fa82db0aa6 0xb2c3f583450fc6 0x15f216dc0b90afe)) (q (w 0x5dc4fe47f5929a 0xb6c17381630fc6 0x14b405c80ed006a 0xd600b8b8d0502) (w 0xb6e33b85210d49 0x2534218893f90fe 0x148439d49fd9926 0x5dc4fe857c94ef))))) (q (q (q (q (w 0xa042e883450fc6 0xd400b8b8d0a5a 0xb9a01ac0ed0afe 0x1f7a296c2c702c6) (w 0x13242998bd108da 0xa042bf82c5036a 0x3b410b852d128a 0x17424fec035002e)) (q (w 0xb1417181b517a2 0x5c076857f114a 0xddc6854ac7806a 0x42c016830b15e2) (w 0x64c1b080ef02a2 0xd1417a8353001e 0x4cc29987b30116 0x7340e782150ba2))) (q (q (w 0x263c2968995036a 0x2b1c162857f02c6 0x5c076803513fa 0xb9c0b38d0286ef) (w 0x1f8c5e88b0d0ba2 0xddc2bf81b50502 0x5c0768ac7058a 0x2bb201ac9fd006a)) (q (w 0xd413d89930396 0xba2076c01701da 0x9ec07681cb16be 0x782076c017006a) (w 0x59c1934377957a 0x3b417181f705ca 0x5e00b803504f6 0x5a01ac2c518a1)))) (q (q (q (w 0x1d4435040178886 0x1a62076c7150c7e 0x1484389432799d6 0x157c33b452d8d12) (w 0x8540b4498f8d02 0xb8c563c2e513fb 0x187420586e295db 0x2e3603b8c2896bf)) (q (w 0x3142213c55b084d 0x4c43524c2982ca 0x102c3524c518de2 0x183420585ee9943) (w 0x11242258b5f072e 0xe5c6148cc09947 0x129266dc44d0892 0x110c34b44a58886))) (q (q (w 0x336c61484a519d7 0x18ac205871a894b 0x10c46148ca29a0f 0x5c25284431a0e) (w 0x2bda252c27d03b2 0x328430b485f90be 0xe3c4d5872c9943 0x328c22589a50976)) (q (w 0x32842218b5f10be 0x5c68381d9002e 0x2c342248b0d03b2 0x129613e84a510bf) (w 0x22bc4d5cc290c01 0x1c52457c4a51826 0x2c3a685c70f13ca 0x5c2528af9115e)))))))))) (q (q (q (q (q (w 0x2e12252c27d03b2 0x113422484310886 0x110c2188ca2915f 0x76400b88af1a0e) (w 0x11242188b84915f 0x111438a4d23889a 0x85c578844b0862 0x110c692c1f71a46)) (q (w 0x33e460948af915e 0x1134172816519f3 0x34a60ec801715f2 0x112c22282170dd9) (w 0x11160fb8cf9089a 0xb940b288af1a52 0xb8c4fe84a505c6 0x76400b84a505ca))) (q (q (w 0x33043ee8a9a894b 0x111457c48af8892 0x76400b8217115e 0x27f60b28aec888b) (w 0xb940ec8017088a 0x10c4683444585c6 0x348c6928a9b9946 0x11144fe81d9002e)) (q (w 0xb8c17281d9002e 0x33e422644458886 0x26ae04889aa93fb 0x2c32576cbcf0e35) (w 0x2be422489fd1356 0x111413e81d9002e 0x27f654d8d229357 0x2bcc2188cdb0dc9)))) (q (q (q (w 0x2eb468d4a9b8892 0x7240ea8bc114c6 0xe3c26084e5196e 0x2694225872d042a) (w 0x2a6c6148b5f15e6 0x5c2bf89ab13fa 0x111413e84a503b2 0x75405544458886)) (q (w 0x11141658326894b 0x1cc05a8000864f 0x320c44785c500de 0x1a5c31b84050eb2) (w 0x1b6430e864d0d7a 0x3b44d2839b0dca 0x112c1c7832909ca 0x2bcc0ec80170892))) (q (q (w 0xb2c0e581d3064e 0x2be458740ed888a 0xb2c42f81d9002e 0xca65d884e4864f) (w 0x3b235ec2cb161d 0x3b622282c50886 0x3b413e82c5064d 0x2af44cc40ed888a)) (q (w 0x11164d286ec864f 0x217e5af8b5315ed 0x112c5af83950e59 0x1df437249ab8892) (w 0x1b943be85749537 0x1a4422182b895e7 0x336435d42b981da 0x2ec64d98cb696a7))))) (q (q (q (w 0x112c4d286b5145a 0x2d4c22186ab15a6 0x35a076c2b901da 0xae60a3814d07be) (w 0x28b610a821715e1 0x1b5a4d0c1651341 0x2d4e34b8ad38e52 0x16024c1c1651305)) (q (w 0x2d4a66cc2cf01da 0x3b42534cdb9582 0x8442a4cf9859e 0x348e09081589a37) (w 0x2a02692c3d907f1 0x34a613183ff0056 0x2dd2696c42b1355 0x8045ba4d31873e))) (q (q (w 0x104c24b4201873e 0x34ce13e89150a86 0x53a69ac4311349 0x350e16582e3039a) (w 0x2c344d54d4982d2 0x4840b28d0c9a97 0x352a6a7c14f02a2 0x355e10a80ab00be)) (q (w 0x33043798af919e1 0x53a678cca313fa 0x5946784d5b887a 0x18f26b0c2cb05ce) (w 0x5dc5868d2f11c2 0xc7b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(11,14966702233),(20,122060287918215),(26,106115422748817),(30,16616688715105562351234600718490025990),(54,355820107844632593),(69,113261375783055),(70,9224435015574619799756),(75,114908562792582),(77,126456051982451),(92,1425454),(95,69521204567150204940370054),(118,1004403330808021039),(128,552179897360348958132444479634),(156,12483526811),(157,75566829420063624148779067),(171,25840268263441),(184,255045873673483133110011969546),(185,2170465435547780508135207559380998),(186,34458075451054643992657938),(187,1523835),(188,1819509228529057826),(191,8120893520),(194,702631914976534584),(195,10847144912192706764806),(205,563014830714789947),(206,13282196230454150496295),(213,72846451448275597360603281),(237,36874451373274354178801679),(244,100067437764751),(246,851277098341679246),(256,563012083009314833),(273,517946396499173414),(275,11289920813158069854226),(284,36272091640008663909163026),(288,4390680905253208326191),(290,309520977762821076142776508458),(294,463901001410535438),(308,133056343490679),(311,1116998270905163831),(313,75263602219316446341030067),(326,67078329999415),(327,6752183902261104467982),(348,56825417187140972361957516),(360,4501487489176998133807),(361,4464648029931456340016),(365,1116994974384054330),(373,1468229558448218118),(376,194621209362531),(381,14794739153262386675778),(383,14832795843),(391,13282196222757367775272),(393,1040450824827379878),(400,1035941177416278150),(402,927784408554381371),(403,113259832279087),(404,72846488427326089379152024),(408,1094503917571219657),(410,549710666226122040264730263696),(424,128656686547147),(425,113263389532298),(426,128656552321162),(427,128656686538890),(429,9150512868059980980271),(430,307042076882518961542083969090),(443,927820691297132582),(466,1130537113307701449),(473,131955422773392),(474,959381633421082768),(477,1522279351851835410),(482,133055135768722),(498,119311173279886),(513,66524816048183),(515,8670987650768647307402),(525,1121515617918664857),(527,127006680727726),(531,481935743771074586),(543,1810588),(544,70377133727847),(546,131947570085967),(552,65289816507440175504367752),(553,15705358563),(554,122060086124691),(556,121510196502728),(557,16242229475),(558,16242262243),(565,8892326058356624605360),(566,1094503917571096746),(577,62129655570505),(579,544997684566941737),(580,1085495067438227601),(581,136901546647641),(583,1085494517279621265),(591,563012083009732682),(593,36876222476891957244682267),(594,8744693536427575722120),(595,16309379294),(599,9261323982526869790862),(608,1085495067505336465),(610,1058442681200525451),(613,1126029113217859771),(622,9187564043226112524439),(624,72846340916443688849703106),(631,36876591452328371157786674),(649,563016481123033141),(650,115462613680263),(660,14352107386729908715574),(662,1117024661198004336),(663,38690238458687543006732348),(665,8929228537758970462378),(667,72542633271594239006277657),(692,4929207432910592668744105266987142),(694,1085496716571312273),(696,9039481125597648617532),(709,102258473934862),(715,14351864145614343323654),(716,563012083009683516),(717,14942159955973048975366),(718,1747451634491129890),(719,1842027226665910306),(720,3318025),(721,3186967),(722,1769969632627982370),(723,297135835857880420980431011864),(724,3187015),(725,8228094636420488282251),(726,3350823),(727,126450683060315),(728,4612167936026263920666),(730,8855301942176215605295),(732,124804368777350),(733,34458075586179676921987090),(734,14942313105852063088706),(735,1058448728514674830),(736,1035908187906162790),(737,1089951383434608754),(738,15052993570294320398402),(739,1080944184179867760),(740,4685726898013906062843038862606392),(741,1040453573807628423),(744,137454725710001),(746,702641815480746012),(747,1089984367642468430),(750,131957099815024),(751,463901001410535466),(752,1116972981198831736),(753,297140974714950986839901093940),(754,4612194984015730008111),(755,1053922586415644778),(756,828762948495417479),(757,657604719695413264),(758,8389353560),(760,3959660558),(761,8670969627573977489550),(765,68727597654071),(769,14966284366),(777,1121528813870244045),(781,684627416971264024),(790,8855486620552499159242),(794,1094477525197996179),(798,927843788289359919),(813,1053969320358043852),(814,8966203103345542553794),(816,297137347494842340577020018722),(817,1917051),(818,1121528813870399695),(820,1818747),(821,1040455772629557383),(822,1044962121035997319),(823,8670969628123867496587),(825,128656753631382),(834,133056611958907),(841,126456924520550),(862,106115556704344),(871,16107135088),(910,102266796662923),(911,109408990912586),(912,121510599205058),(913,999912930287362190),(914,576496490189807633),(915,1117019161626460249),(916,6107389974),(917,136351925075990),(918,1117024659184681049),(919,16845373558),(920,1117012018828288152),(921,133606435250378),(922,119310703411353),(923,508963937799643153),(924,126456320278555),(925,70376663769147),(926,1080990364070625361),(927,100615380738099),(928,118761216139399),(929,119311240405195),(930,67103389830416842886758542),(931,954878033860771985),(932,584374197285134641396436189324),(933,14026801240),(934,62126769504303),(935,828762947153240211),(936,828762945139204125),(937,70376328200209),(938,999911280751091847),(939,12483256427),(940,6107389966),(941,136354878374007),(942,481917598943272974),(943,8965991420966902775942),(944,136355079839911),(945,508942495175229478),(946,132506722082992),(947,109962371203209),(948,122059818082454),(949,8892366588004559020166),(950,9224435015571264102539),(951,3691192334),(952,576529476142719032),(953,68723839295544),(954,1044962122311065775),(955,9187564043226314105007),(956,136904768422041),(957,873801142584434822),(958,8855491110951476633678),(959,9150512902143969075257),(960,80273610948698),(961,80273610948732),(962,864771402066083904),(963,837749804301860922),(964,12953518240),(965,3320792277422692532264),(966,127007553347786),(967,1040432131049119914),(968,1117005969500332110),(969,819735405792378934),(970,96768768458891),(971,106115489980576),(972,1040432131183337622),(973,136905573728409),(974,62128514523165),(975,563016481593065532),(976,14315123807345938333762),(977,619028659481759493526752977030),(978,1126006022265569458),(979,1004406083547447435),(980,14899765398),(981,1062978718233223343),(982,1117025761380720704),(983,1116998272918937664),(984,1085473625686343855),(985,1094504467595583658),(986,1040432131049119886),(987,9187559539076998037683),(988,1040453573673607310),(989,999913480378720398),(990,16644571265),(991,132504104698016),(992,67103057766500568564629638),(993,15704998011),(994,1044962120432017583),(995,1040432130981970062),(996,85766269542459),(997,70377133752435),(998,15503745190),(999,783706608773414958),(1000,999881590447358086),(1001,927821796849270862),(1002,842269899086741643),(1003,932347939015483531),(1004,132506722082991),(1005,999917878827466899),(1006,7584022545),(1007,1117025214578606256),(1008,1130538209128112274),(1009,16644964481),(1010,132506721951920),(1011,14351864159359312551942),(1012,72543740508641409404895374),(1013,137454725710013),(1014,131955691233424),(1015,8523395675534191108231),(1016,68723839270941),(1017,8389574747),(1018,1116992771736944730),(1019,4612235519711515525162),(1020,563017029738184778),(1021,4722929496602458988573),(1022,1035927975893524519),(1023,38690238463189494776291420),(1024,1117019163639939194),(1025,38690238463185095320100893),(1026,15704342621),(1027,481917598876090382),(1028,4612194984015327404091),(1029,4612167954171159003215),(1030,38690238436167345779466269),(1031,8191291231259122057351),(1032,103912439291960),(1033,97315369525308),(1034,97315369525304),(1035,1121528813870317752),(1036,1085484072456282306),(1037,463901001343385614),(1038,1126029114626760843),(1039,1126029114626662539),(1040,1062978719844131005),(1041,4722875446807511818257),(1042,4722875449006535221295),(1043,531455546046693401),(1044,12685009038),(1045,1080959577744744497),(1046,869298093920878737),(1047,999917878425231510),(1048,4722929494952654798896),(1049,127007486197902),(1050,7084252354570109820987),(1051,122059884912775),(1052,121510599155912),(1053,132505044336841),(1054,138003206168711),(1055,9150670557827942711496),(1056,6174736449),(1057,1237018),(1058,7084387452663326171179),(1059,133055471313042),(1060,1121529363693240532),(1061,8191327261709301309643),(1062,9187577558973267247304),(1063,9224466514930870706330),(1064,8486326530506415587462),(1065,9150454358654328242328),(1066,1094477526070509718),(1067,9224466514380846350490),(1068,1126006022265454746),(1069,1121502422369566873),(1070,9039481125597648486460),(1071,74961001577310488028192815),(1072,1572993),(1073,1126033512673812693),(1074,131949650640955),(1075,106664910053514),(1076,1094498968359362743),(1077,562985691509047322),(1078,70376932450419),(1079,8389607542),(1080,127007620407462),(1081,70377133531224),(1082,66524816048153),(1083,62127709175822),(1084,13355909257),(1085,1121528813870252208),(1086,869298094524833945),(1087,50583642390587),(1088,481935743771074589),(1089,16175136976),(1090,4501487493027436552234),(1091,601696894284350887331099623488),(1092,8523269556600267137170),(1093,8892375597952794116272),(1094,5301813265),(1095,3959660566),(1096,16309272763),(1097,62871522110311706454532236),(1098,127007687565462),(1099,68725584248858),(1100,67103057766500568564818064),(1101,999913480378343563),(1102,70376932450407),(1103,127008090218643),(1104,9224471048769685119159),(1105,8670969628123868012742),(1106,869297544769020057),(1107,1171478),(1108,127007485812883),(1109,9224489063168194805970),(1110,14026801244),(1111,131951060058200),(1112,4722929499901061333083),(1113,6107144214),(1114,5302206481),(1115,5301780497),(1116,7969939278233015541774),(1117,70377133752379),(1118,8966176068551893532811),(1119,9187577545775973195927),(1120,102265050841102),(1121,9187577559523492823249),(1122,819746951604134034),(1123,15772401851),(1124,1085497264380575836),(1125,70377133752411),(1126,70376864997449),(1127,111612913737874),(1128,837753101695549498),(1129,576529477887787088),(1130,9187559539076259971256),(1131,5071204110804741054825783316865158),(1132,999913480378728583),(1133,69521425955102886645530818),(1134,4722875449006468112431),(1135,1035929081647349934),(1136,549489738181656635),(1137,128100688822351),(1138,9150666051479267909830),(1139,74961592125354319019557047),(1140,1117025214175772872),(1141,698125018626482258),(1142,563012083009781840),(1143,950360688727310483),(1144,1121523315976560841),(1145,9150666051479267770566),(1146,1121530463808970968),(1147,1121502422369616022),(1148,14563672156),(1149,1094493470600011923),(1150,1094493469995614355),(1151,414381198463688733),(1152,9224471048769685110966),(1153,9224489063167255265458),(1154,132506990543019),(1155,9224457534123116462282),(1156,70377133531216),(1157,43985767317521),(1158,73450951463264434129584322),(1159,127008090243279),(1160,576496490122706969),(1161,9003105606939492958390),(1162,1121530462130938039),(1163,116560246309013),(1164,5906235457),(1165,563012083009781839),(1166,68727396524097),(1167,837771247530205330),(1168,999917878626377875),(1169,70376663900251),(1170,4501487489728901693519),(1171,1085489020191482032),(1172,72845935029523422786298017),(1173,1035943925054292115),(1174,137451504287898),(1175,16779141315),(1176,68723839295536),(1177,4501487489178541875226),(1178,1126033512673747122),(1179,4612194984015730270287),(1180,619043469044415206315850285190),(1181,8634076139976448901318),(1182,9187573055923462799573),(1183,74960263824622988083028042),(1184,563008783400951837),(1185,62127709175825),(1186,106115422945456),(1187,9187564032779745771696),(1188,136905372786896),(1189,9187564043217320550460),(1190,136351656632410),(1191,50033080901649),(1192,1117024664487215270),(1193,70376932401207),(1194,596749969572003696644192960572),(1195,15704481907),(1196,7158129430352400441490),(1197,70376865292379),(1198,1121528813870399686),(1199,70376663965803),(1200,101713416036400),(1201,481935193277063238),(1202,136905439699145),(1203,106115422879904),(1204,132504104689824),(1205,70376932401255),(1206,67103352657658782212120602),(1207,132506923630768),(1208,616559428347356915480281186364),(1209,66498742345056558871937164),(1210,122059884716167),(1211,950326597759230026),(1212,8966153550553824026798),(1213,70376328200271),(1214,67103352531541499904081991),(1215,1089993170111594694),(1216,132506655146185),(1217,1085473625686122641),(1218,136904701657289),(1219,132506990485680),(1220,101713416036412),(1221,1040453574210011271),(1222,9224218816400803995787),(1223,102266796204086),(1224,15772180667),(1225,1085473625417654417),(1226,129205569806490),(1227,1089998118316605641),(1228,1237006),(1229,1094477526137757862),(1230,8389263389),(1231,1121529363693240521),(1232,1085473625417687185),(1233,137454725906634),(1234,7584055375),(1235,977397129965658290),(1236,1121502422705299632),(1237,9150666037730405777500),(1238,1044962122311057582),(1239,8929061901822569136274),(1240,619026846056127575136335683754),(1241,1269774),(1242,127007485771918),(1243,102816619479187),(1244,9224457533572756660429),(1245,1085484072456175761),(1246,136903761952962),(1247,14563278913),(1248,106115490054193),(1249,1040453574210281607),(1250,1121502421899804825),(1251,1121529363693281496),(1252,9187568552323835470040),(1253,1121529364297220297),(1254,1121523865061171353),(1255,75264155666690596819886233),(1256,9224462011331243327658),(1257,1121529362619441353),(1258,9187564044322335940742),(1259,563012083009577008),(1260,50033081147409),(1261,75264524642054433703206971),(1262,70376932302903),(1263,127558852821199),(1264,8191286724913869758603),(1265,1103497920874348738),(1266,132506923434129),(1267,8965991418767879520390),(1268,1121531013631901880),(1269,9224218816399394660499),(1270,8191291231262544846987),(1271,1040446976536535187),(1272,123616834470152191827386402),(1273,869298094524833937),(1274,1121502422705299616),(1275,102262903627790),(1276,1094496769738727571),(1277,1126036812349587669),(1278,9150512885655724359771),(1279,1022381993579307046),(1280,9187564032779678744770),(1281,9597313083),(1282,136355549880537),(1283,74962367014719950362837190),(1284,116009685147786),(1285,999917878424813703),(1286,100061799997494),(1287,68725584363585),(1288,111608819572762),(1289,1117006520397512823),(1290,9224218816400803971211),(1291,94011465785358),(1292,1116992773347090489),(1293,8191327228715294384142),(1294,68727597654041),(1295,14497112087),(1296,579423041480217957366827696266),(1297,113809520967815),(1298,12214575158),(1299,43433930907690),(1300,576522879072960559),(1301,68727597441077),(1302,113262651121745),(1303,14942272563556993163270),(1304,576496490391183385),(1305,122105197422654854925770786),(1306,549489187821428762),(1307,1126033512673779925),(1308,792729752825897095),(1309,1085463728873414798),(1310,9224430486133851676826),(1311,562985691509022737),(1312,1094503917571219669),(1313,837769592356388886),(1314,72846377854976078946623630),(1315,132502896590990),(1316,8191286724913870004363),(1317,8486322025257252274310),(1318,2048207),(1319,896312544523829383),(1320,11745411214),(1321,1085463728604979342),(1322,70730351734181270345859210),(1323,136355146326136),(1324,106113610784913),(1325,1094478076094660755),(1326,8188248129),(1327,8117414157133615882380),(1328,70427603630808318149271692),(1329,1126003273486385299),(1330,74962293182699961126068424),(1331,990879889489084564),(1332,6107144206),(1333,486447590205251631),(1334,114363102011527),(1335,91812442529806),(1336,8191327255111224582282),(1337,1117025214578606255),(1338,75263602093183216416063536),(1339,576527278864293943),(1340,8929224046804464746642),(1341,873796744135131270),(1342,75566829861463123251609746),(1343,8486502188486216564879),(1344,8486502188486216564870),(1345,1121530461325639864),(1346,563012080190840849),(1347,1040432681274695830),(1348,132506721845419),(1349,8523413684433464967302),(1350,117111881121927),(1351,869298093987930257),(1352,127008761307302),(1353,8523413689381267292294),(1354,599232499111764944048062873734),(1355,1130512370671730834),(1356,1085473625619226777),(1357,1080992567254687822),(1358,72543740526655808182812814),(1359,132504104689848),(1360,4353949574183454040102),(1361,1117020816129376406),(1362,4501487472134567903279),(1363,1067464172697141387),(1364,599232499111764944048062873743),(1365,127008760782983),(1366,91812375379982),(1367,999917876545765523),(1368,1062978719843958827),(1369,1121528813870399654),(1370,927843781712404495),(1371,1130528314731618442),(1372,1126029114627170474),(1373,68727396507707),(1374,113259361722383),(1375,4722875446807444717585),(1376,5301985302),(1377,7584022607),(1378,1116992773615968284),(1379,7121289990348781879448),(1380,1126032413766205610),(1381,131950053392449),(1382,1099011915513610422),(1383,563012083076890704),(1384,9224430507024572563610),(1385,113254932635670),(1386,8929021365024385925136),(1387,103915661418662),(1388,6936818044912077586578),(1389,75565021909394468820607146),(1390,9224245838549129494703),(1391,1126003273486426266),(1392,8892204438074390962322),(1393,1126036262593773746),(1394,864749957629435968),(1395,1116998273120755879),(1396,70374918840337),(1397,563008783400951834),(1398,136349911810141),(1399,1126002722925133966),(1400,131955220938833),(1401,594281948618065073955322576956),(1402,1117025214511497392),(1403,1116978479696125980),(1404,136349643128921),(1405,12483526670),(1406,39881627066971635936309555118835105932),(1407,66528036986897),(1408,34458149445222360280268834),(1409,73450730043775005798588550),(1410,1053939631328673808),(1411,100617260753031),(1412,8670987641421523443850),(1413,563017029738184730),(1414,1278045),(1415,10470031448),(1416,6936818044912077586583),(1417,68727060783121),(1418,9224430507025579335855),(1419,1022384192871030826),(1420,8191327261707488919698),(1421,1040455770549117063),(1422,130307765969102),(1423,96768768532615),(1424,8523269561548874842287),(1425,7158165463547868733606),(1426,1062978720112394410),(1427,1126032413766205615),(1428,1121530463741853880),(1429,1121529364230226104),(1430,15906234534),(1431,134705611301043),(1432,1121528814205984944),(1433,8597223194668955984042),(1434,4362567736),(1435,35737819283481),(1436,927820691297132586),(1437,8228198217561643622548),(1438,131957033476281),(1439,1121502422638190768),(1440,2031745),(1441,1121502422369714342),(1442,136355549880529),(1443,1117025214175617200),(1444,1121523865061171383),(1445,133055068455091),(1446,134704335896755),(1447,1053910488633172043),(1448,9039854957905986379926),(1449,113262180548630),(1450,70428415494743934446977218),(1451,96768768655499),(1452,133053390676119),(1453,1089973376754573478),(1454,101167352037529),(1455,1117005967486820430),(1456,1053968764628787306),(1457,9261355500028216926374),(1458,8634076139426289926282),(1459,563012083009462289),(1460,1080977172481056822),(1461,62129386946608),(1462,563008781253206045),(1463,563017027590438941),(1464,927841582420713487),(1465,35738087718941),(1466,563012083009585200),(1467,132506923163790),(1468,8389599347),(1469,4612235521359776063548),(1470,70376462573671),(1471,4612235521359776063517),(1472,101713214709789),(1473,128106460790951),(1474,113259362353233),(1475,130303940485286),(1476,75264635363083714307678358),(1477,114912791191690),(1478,927843788289335343),(1479,8486502186283435081811),(1480,8929260061856313491623),(1481,5091484043015791735335549048086702),(1482,69521425955100687219212422),(1483,101167351849095),(1484,75264635363083714307678375),(1485,9224466535820987424915),(1486,7158129430351393734795),(1487,138004951490731),(1488,106114684551309),(1489,1121530463808970936),(1490,1126003273486426259),(1491,85772310077578),(1492,129204428857510),(1493,1085473625619234991),(1494,128103306305670),(1495,1121530461929611447),(1496,130307094700046),(1497,56826413423919739052351627),(1498,1121528811319943351),(1499,16778993815),(1500,101167352135833),(1501,1094478076094857386),(1502,14027030656),(1503,4722929494952654995504),(1504,10470252679),(1505,9150666051479267631279),(1506,106115422945455),(1507,16443654355),(1508,8929151952371149840465),(1509,1090003059340124272),(1510,1080992567255072880),(1511,1116978477884440669),(1512,9224286370945775779996),(1513,75565021931913017451471018),(1514,4612194984015260246045),(1515,563012083009675324),(1516,123615100178949695544115210),(1517,927843788289867823),(1518,15772278971),(1519,1126002722589614234),(1520,8670811983992216232071),(1521,1094478076094898346),(1522,6936818042713054355603),(1523,101167352135827),(1524,106115489947808),(1525,1040455773300506775),(1526,1062978719843836074),(1527,1966209),(1528,792729753094332555),(1529,1103498469489172659),(1530,1126002723126632587),(1531,824254950485901447),(1532,132502896591014),(1533,103915594236043),(1534,102816686727315),(1535,6936818046012461760659),(1536,75564763636960839488323731),(1537,1126029114626941098),(1538,1085494516071653546),(1539,1040432681274720431),(1540,114363102478478),(1541,9187568547373482705079),(1542,136905439903928),(1543,9187577545776577298584),(1544,1099011912291991699),(1545,14966014030),(1546,10469466139),(1547,10469466126),(1548,9187564043226314096814),(1549,481918149437243418),(1550,481935743771074619),(1551,4243215040154167599151),(1552,69520392784293677801554054),(1553,56221544654215406439940154),(1554,8929151935873978343439),(1555,8855491099955487432747),(1556,106115489833105),(1557,8633913996085943459883),(1558,8188272758),(1559,837755298705260571),(1560,657601420891480078),(1561,69520097465186833368743983),(1562,50030933418001),(1563,26391433527313),(1564,3154329617),(1565,50031738871825),(1566,481920898216353809),(1567,106115221397657),(1568,94011465785382),(1569,16645005529),(1570,576496490458308633),(1571,106662896787594),(1572,43433930907686),(1573,3154296849),(1574,137455598461123),(1575,9224471048768611377335),(1576,136351925075995),(1577,130307631538351),(1578,1067467471634702478),(1579,6936696433977169379421),(1580,123617277192009961460531234),(1581,15053106169082238533698),(1582,837770698042949747),(1583,70376328364105),(1584,111606604980283),(1585,101712409403439),(1586,842269899086766219),(1587,932341891634380939),(1588,16107126902),(1589,113811198886023),(1590,43433863757862),(1591,97315168198715),(1592,1085497264380575832),(1593,1121528813869990059),(1594,549489186345279538),(1595,563016478237351991),(1596,96768768655375),(1597,14942159963120948363279),(1598,4722902446963457187863),(1599,15704522870),(1600,35738154885145),(1601,68723436568605),(1602,43434400489489),(1603,6936772996820303560852),(1604,126456052375695),(1605,62126769504304),(1606,70376663900219),(1607,563012080190840879),(1608,101713214709819),(1609,136351656673399),(1610,69822218379274472909185083),(1611,38690238463192242145730620),(1612,10134183995),(1613,115462009700441),(1614,50033081147439),(1615,16241868923),(1616,1116994972370542650),(1617,9150512885655724359772),(1618,16643981405),(1619,4722911483851472117808),(1620,16643981400),(1621,100063947456566),(1622,1116994974384078906),(1623,133048557854734),(1624,1126002722589614219),(1625,75565981140086300442050708),(1626,122608097312922),(1627,130307094700186),(1628,9150638973249540481127),(1629,932341891634348167),(1630,576496490458243089),(1631,576529479565533244),(1632,9664438288),(1633,9224466540772346929322),(1634,7600761188634916823101),(1635,1080992560543662159),(1636,9039467613147485446204),(1637,116561655906381),(1638,1080949678650548271),(1639,7158178960051690094726),(1640,136905372786877),(1641,10470031440),(1642,1121528812595069073),(1643,1982587),(1644,1126006021996675119),(1645,113262180294678),(1646,927847088032055318),(1647,932341341542989959),(1648,8892271992068801568913),(1649,4722929494952654536721),(1650,9187527987483609186358),(1651,128102769434758),(1652,1004408832326566042),(1653,122608029384762),(1654,8228243255208392794269),(1655,1103503417291497651),(1656,1117005967487271040),(1657,96218677125262),(1658,102816082436238),(1659,75264524642088524738650291),(1660,8966176071850428203055),(1661,122105197422657603906060313),(1662,134702188167317),(1663,16242262139),(1664,1080977169931305048),(1665,1080977169931305052),(1666,14832836736),(1667,136349643407449),(1668,1035941176207433806),(1669,936828445408493674),(1670,113259361722394),(1671,1080949679992610877),(1672,864776896469532686),(1673,481935193209880623),(1674,7600923335264804798511),(1675,927847086824095791),(1676,85772310036623),(1677,8965959893569615552647),(1678,5301985306),(1679,10402521135),(1680,702631914976534576),(1681,1269782),(1682,1103503968792363158),(1683,128655343747190),(1684,69521425928079088381517974),(1685,102260823253050),(1686,9150666045980367061120),(1688,563012083009323025),(1689,9187577558973267058871),(1690,68727060783183),(1691,927847088837361711),(1692,16241393782),(1693,4362567728),(1694,15571148995),(1695,4362534960),(1696,136347697217627),(1697,8117436688325892325524),(1698,1058470172212813978),(1699,6309507128873169551496),(1700,544751954745490710151012974736),(1701,9150666037730674409600),(1702,8228090117976245878932),(1703,544755884086567449861540642863),(1704,12483518599),(1705,1080925487582634032),(1706,837769592356388891),(1707,41210936162682591604475953288903196800),(1708,72543149798428957554991151),(1709,64080595557920471700897932),(1710,122407096840666035288981519),(1711,122608097140875),(1712,74961001743956872810135680),(1713,67405215344333396605190222),(1714,4390680909651254837295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577775,get4 s2577775 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577775 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x321a4fbc9f70de5 0xb82643c2cb05be 0x31240fb82e18596 0x5ec678816516a6) (w 0x34be12f825d01b6 0x33c24f9c2cb13e5 0x269c48a4d6781f2 0x142a6b4c4f30a02)) (q (w 0x27026b5c54308e2 0x2af40b481e10596 0x14e423b49c18f12 0x11cc5a44d6d87ee) (w 0x35ac2788d6d07da 0x35ae6b4825f1686 0xffa5f5c25b17d5 0x150c5f5826308e6))) (q (q (w 0x35ac27f84f5122a 0x2e345a94beb9ad2 0x97c69780db16a7 0x36c66d4b8d81f2) (w 0x85c3f282e29a5f 0xb2c02d8d4e9ad3 0xf5c6b48d4b1a9f 0xc54239841d07b6)) (q (w 0x98c1ff83f90fa2 0x8b428085cb1a5e 0x3b407c8beb171a 0x11f22e5ccd9059e) (w 0x1d925c6c25907e6 0x107418483fd08e6 0x353a3b2c981042e 0x63c00787651a5a)))) (q (q (q (w 0x18f406b8b8d04ca 0xee41e183bd09fa 0xb3c07680f905ee 0x1d962e5827d19b2) (w 0x11d420e83d90a15 0x9941ff83f9062a 0xb3c07680f90eca 0x172c13e8cdb01b6)) (q (w 0x85c6b08b0e8ecb 0x9544a883f90802 0x36c3b284ff0a02 0x3e42e5827d19b6) (w 0x172e66c82cf01da 0x85c20086bd05c5 0x237c27a89151a66 0x172c66c81d904fa))) (q (q (w 0x336c06d8d288ecb 0x3b40ec88df0a02 0x2e362e58cd9059e 0x321c17381651acd) (w 0xef431e80d70596 0x146a888370772 0x3e40ec826510a2 0x36c2e582cf01da)) (q (w 0x18f63b28b8d19b6 0x355a5c6c74b11d1 0xc1c5c68d67075e 0x21e418b8401083a) (w 0xffc1fc8a8114fe 0x336c06d863d0a02 0x3e466c85cb0eca 0x150a18bc2cf01da))))) (q (q (q (q (w 0x4c437945cb969a 0x74c194463d8d4e 0x26a417487658596 0x237c27a8d33042e) (w 0x3b40ec8cd917d6 0x8043064a7f859e 0x341c205872d0e1a 0x2bda396c0f9115e)) (q (w 0x2c342248ca1111e 0xb8a5c6c9f3115f 0x17da643c2170596 0x1a41c6860118c2) (w 0x34b6586815d00ce 0x277c39884fd121d 0x34b46438b450fda 0x237c12e83191132))) (q (q (w 0xb3c07680f903b2 0x35a2643ccd9062e 0x2a4439683a50932 0x129c643825b09fe) (w 0x29fc66c82cf01da 0x321e06d80f9062e 0x1e341b1c36309c9 0x196e1d4821b0cb6)) (q (w 0x321c06d80f91719 0x29fe18b80f914fe 0x22525c6c0691981 0x1602643c5810a02) (w 0x321c0ca85150a02 0xff2697c25f04c6 0x29fc6974d3391ca 0xc5c16780ed03b2)))) (q (q (q (w 0x34be090814e94ff 0xf5c165805b02b2 0x196c20e8d2d07b6 0x16e44878b3d0626) (w 0xc64548847b09fa 0x96413e80f90b02 0x36c07980f514fe 0xc5c16780ed094e)) (q (w 0x197617b865c8627 0x142c1fb83d911cd 0x2a9a6a7c7c10cba 0x3c10b87df1a46) (w 0xbcc441838306fe 0xe9424c84891a9e 0x2b8c07980f501b6 0x9f412b84a708a6))) (q (q (w 0x233c1af8d5a86ff 0x2a9e1b3843c874b 0xe941c68047029e 0x142c17b800f00b6) (w 0x1fb428d80d70596 0x3e40ec87c11a5a 0x22be07c88ae874b 0x226c165805b029d)) (q (w 0xf841ee87ed001e 0xbcc1f9850b0a36 0x29621d2c0db074a 0x22bc1d28a5982ca) (w 0x3cc189845306fe 0x76406d825701ea 0x3b42538a7f04fa 0x992189c317059e)))))) (q (q (q (q (q (w 0xc6432d865d1132 0xdfe2538895190e 0x145418d865d1131 0x220a1d2c26510a2) (w 0x14041fc84010e96 0xdfc5518489074a 0xb3c07681d90b02 0x29fc13e8313062e)) (q (w 0x19cc27e88f286ff 0x129c2c088950632 0x1a7428f86a4874b 0x20f45b2841c8913) (w 0x2b8c0018a8d00fe 0x13f6229826510a2 0x100432eca59161d 0x19ce2c0850107f2))) (q (q (w 0xe443c833f07f9 0x22be02b80aa867f 0xe94396867309f9 0x764253831306fe) (w 0xc5c07c82cf01da 0x17da189ca7f04fa 0x56403486010262 0x3d42dc431782ba)) (q (w 0x2244189437f81e6 0x302a189c2cf01da 0x13f613e83a5891a 0x1e043e98d350b8d) (w 0x27cc4e046738f06 0x5ec13e80f916a6 0x2d2417c89bc8e5b 0x199624686650c26)))) (q (q (q (w 0x27063c387290f01 0x5a406b83671a85 0x11c3c483b70fda 0xd3c3c6883300f6) (w 0x1cb44b286651382 0x2d0c18980f917ce 0x199613e81d911be 0x12344ae83ed1691)) (q (w 0x29fe2d886368e5b 0x19945a9c56719b1 0x36c1898b43004e 0x20ca332c31316b2) (w 0x27041a78b65914e 0x3cc0ec88df19b6 0x2d924e0c0db01ea 0x352a5b2ca910956))) (q (q (w 0x147c3814c8794b2 0x25ac38b47038a3a 0xc5c32e840b0e4e 0x16042a58cdb16ca) (w 0xb3c07689c104b2 0x199406d831301f2 0xba416583288ccb 0x1f0426f84d905c6)) (q (w 0x3b40ec831913be 0xc4c22e80f9059e 0x159c2c044d9804e 0xc4c3328b528e4f) (w 0x270622e8a908ccb 0x2d625a9c5230e2d 0x1832332c6650626 0xe945c94b598a3a))))) (q (q (q (q (w 0x85c4d443a584fa 0x97c0ec8581074a 0x3341ff43a584fa 0x2cac605823508e6) (w 0x9f4131825f16cb 0x98c1d28b649727 0x302a1d2c27d04be 0x3b41d24b6584fa)) (q (w 0x1d841ff43a5859e 0x3b411a8d69019a 0x98c18983a5059e 0x31c2605c66504be) (w 0xfe420082170992 0x3b44d78265019a 0x31c61898665059e 0x22641fe83cf1031))) (q (q (w 0x33663d488950632 0x1441b8a8d0789 0x7646788cd9032a 0x29c02584b49a5b) (w 0x75c27182dd08e2 0x86c02b81b70992 0xc241df83fe9a97 0x139427183ab0ec2)) (q (w 0xcfc6a5800f0992 0x86c3d4818f091e 0x31c4696821b15ea 0x19941d282cf01da) (w 0xcfe60580f90626 0x1c9a1dfca79106d 0xc4c16780ed067e 0x123e6438cf0867f)))) (q (q (q (w 0x1a9438d8c830c85 0x1a843ac86ec8e4f 0x33041cf8069106f 0x2c3c52c8449089a) (w 0x99406683f90802 0x199416780ed135e 0x123a605c33f0626 0xc4c33283a5067e)) (q (w 0x1cc43c6448f81f2 0xff447283cf0956 0x160424788950632 0x19941d282cf01da) (w 0x12ae19f80f90626 0x1cc638a8b790e21 0x2de63708b790dc9 0x654002802b077d))) (q (q (w 0x3b40ec8c0b0956 0xefe1898665059e 0x123c255c3191a65 0xefc22e82cf01da) (w 0xc4c33283a5067e 0x1c341008712891f 0x15f2605c71b0c1a 0xe946058c718e06)) (q (w 0xefc18986850cca 0x1c3a19fc48f067e 0x2bb2605c6a7034a 0x1c32576c44918e2) (w 0x102c57b81230b62 0x29645768ca11a0e 0xefc342848f067e 0xc4c07c8665074a))))))) (q (q (q (q (q (q (w 0xe961a789e0867f 0xc64472899711e5 0x26bc0158a94877f 0x1cb412f448f9256) (w 0x33c2332c27d19ee 0x231c22e86650cba 0xcfc16780ed0626 0x96426c468581f2)) (q (w 0x3b418988c71382 0x2a4226cc33f059e 0x1a1432d84d919b2 0xc4c463845d03b2) (w 0x1a1619f82cf01da 0x19742248b8d02b9 0x2d4c382465d81b6 0x85c273472d8e06))) (q (q (w 0x11341c7865d1546 0xb3c0768685176a 0x85459f465d867e 0x265e4f98b0e8d0b) (w 0x16024e0c27d1a02 0x98c2398229152e 0x278613e8b6504be 0x35c1b3836b1a5d)) (q (w 0x1fb41db82c702b2 0x265c3c4889902d2 0x23c418c8a9101e6 0x11744f080db1382) (w 0x3b40ec827d118e 0x26943884997859e 0x27865bc86e29383 0x27844bd87310e25)))) (q (q (q (w 0xc4c19f865d132e 0x11741df473181f2 0x265c39889e1918e 0xc4c07c82cf01da) (w 0x2caa398c65d067e 0x1cb42be499784fa 0x231c67f8997152f 0x197439882cf01da)) (q (w 0x1b8a32ec33f0626 0x148c38045d78bae 0x1b82576c7110e63 0x33c25a9c6db0a46) (w 0x1dc5348af714b2 0x2d9607c8af916be 0xc6432d84d907f9 0x231c22e866516ca))) (q (q (w 0xc4c32e8401067e 0x2a5a26cc2cf01da 0x3b433484d9176a 0x136619f8313059e) (w 0xf840b48135029d 0x27d410a81cd07ba 0x19cc1628b3f0a32 0xb3c07689c301e6)) (q (w 0x199613e84010a8a 0x2fcc3c483e11a91 0x160434282a719de 0x9f42a2866504be) (w 0x199620082cf01da 0x2b04339c0db1435 0x1c4c5af8077072a 0x3e416780ed0cca))))) (q (q (q (q (w 0x102c200833f0626 0x22c2332c4d90cba 0xf4c4bf4685897a 0x1514458c319121e) (w 0x27d616780ed04fa 0x278250dc31907f9 0xb3c076866513ea 0x1974200833f0626)) (q (w 0x1cb43e5433f89b2 0x265c68386658e2e 0xc4c07c84d9067e 0x1c2a189c65d0816) (w 0x2194350433f96c2 0x197617a874489b3 0x16023a2c3191066 0x30ec30f47cb97d6))) (q (q (w 0x18ac439861e90cb 0x21f458749e18626 0x320a35ec9e10d7a 0x58c170487d843e) (w 0x17bc432861685c3 0x197632e838c93c3 0x19024fac86d0c51 0x14745dc86a310fa)) (q (w 0x2c3e4f9861090fb 0x188c1008b6d0bde 0x2cfe30b862b0c4a 0x21f628e887d0e31) (w 0x21f45dc821f0e4d 0x12ac62485d690fb 0x147455d44ab81e2 0x2db62468b4896cb)))) (q (q (q (w 0x17bc4d0865b10bd 0x196e30b861f1876 0x3c45dc850107f1 0xc4c253865b10bf) (w 0x2db416780ed0b02 0x2bda32dc6bd0802 0x30ec2f789a1101a 0x189c314861f0a22)) (q (w 0xcd2288c6170c56 0x58c5ad833581e2 0x1cbc2c0480d8802 0x2bde16780ed1343) (w 0x14444c9880d10fa 0x2db416780ed0626 0x144632d86bd0802 0x2e4c2f780db02ad))) (q (q (w 0x185c30f813113e6 0x3b467c862713ea 0x185c3158553059e 0x18420abc3130a22) (w 0x185c31581570ea2 0x59c42d41578626 0x2ee45a583f88cb7 0xb3c076875181e2)) (q (w 0x33e435e81570802 0x4641ea891682af 0x20360788bb907f2 0x1f2e16780ed0f95) (w 0xdc44c83270235 0x63c23983e10fda 0xb3c0768b5b0a32 0x2d24248854503b2)))))) (q (q (q (q (q (w 0x144435e8401167e 0x196c3e5831302ae 0x55c2888313167e 0x188c10085ee864f) (w 0x114232dc62b0c4a 0xcd418a8163006e 0xfe413183fd077a 0x100432d80f11386)) (q (w 0x14440ab8b3e866b 0x27cc40647cb8626 0xcd43e5880d82ce 0x100418982cf01da) (w 0xcd60ab85110d7a 0x196e20087510cb5 0x18943148b650c4d 0x196c40686170c56))) (q (q (w 0x14440ab8327066a 0xb3c07686bd0802 0xc4c4f041578626 0x87c6418b0e864f) (w 0xcd630b862b11be 0xffc131831b0329 0x652288c0f11a52 0xff4131865b8056)) (q (w 0x1d4664f8a968d7b 0x1f2e46f8b9116b5 0x20360ab81d919f2 0xc4c0ec8335064d) (w 0x1204476432782ae 0x216e61f8326866b 0x1a743838c830c75 0x14445a6854490fb)))) (q (q (q (w 0xb3c07688df082e 0xc9e0ab81d9064e 0x1f0c193889d0e4d 0x237c10f887d101a) (w 0x55e0ab885b03b2 0x1c443848bcb09dd 0x13be20b89ce864f 0x185c52c88650bdd)) (q (w 0x1446189815704f6 0x188c253879f0c4d 0x10ec15f81230b62 0x18ac31485110c22) (w 0x55c13d827d0c2e 0x55e18982cf01da 0x18e2219c4330ddd 0x1e92288c88f0e52))) (q (q (w 0x18e613e85630456 0x5940fb8ce30bdd 0x9f416382e505c6 0x188c31c84fd0c4a) (w 0xb3c0768157118e 0x15ba172c3130c56 0x184421d84490916 0x13f431284bd05ca)) (q (w 0x231c311854f0c72 0x18ac0ab82cf01da 0x189a172c27d0626 0xb9431088910882) (w 0xb3c076862b0c52 0x13ba172c1570626 0x10ee16780ed04f6 0x25140bd81f70955))))) (q (q (q (q (w 0x9ec07882630883 0x3b40ab88c708ba 0x2a6421d857d059e 0xb9444888c719fe) (w 0x10ee16780ed02ae 0x9ec21d81d912f1 0x265a172c15705ca 0x1c6a245c157176a)) (q (w 0xb9424584ab8cca 0x21b431342e58876 0x231c311854f1122 0x55c16780ed0c56) (w 0x1102189c31305ca 0x11740788263153e 0x14ac189827b1122 0x3b40ab88c705ca))) (q (q (w 0x1af2172caf7059e 0x2c34224840101e2 0x229416780ed03b2 0xb940ab831304f6) (w 0xb962cc86ec82af 0xc4e2c084ff1555 0x10ee374851f0de1 0x1c32220c8d10d49)) (q (w 0x1f94173448b8a3e 0xcec01c44ef842e 0x1efa053c0a7015a 0x3094305433b8596) (w 0x25e00c809689fb 0x16d22f7c563189d 0x158c45045b583b2 0x132e2b284ca8c73)))) (q (q (q (w 0x6aa332c55b1109 0x157455241ab8432 0x1d1622187448f3f 0x19823dfc5531005) (w 0x164462f446188c2 0x1f961178c108cc3 0xb421aec46306b9 0x110c45842d18ab6)) (q (w 0x20362b28ad09007 0x14ba29ac58d0a69 0x147c193452f8af2 0xefe22183be864f) (w 0x216e22b85610a09 0x32fa2c6c58d1199 0xb240d548658b0e 0xcde19b89d28357))) (q (q (w 0xc9a43ec59311b9 0x161c09d43278bba 0xed618283b48277 0xc9e38983270e01) (w 0x17764ba802514f1 0x1802442c1271469 0x1412447c5f70abe 0x117c580489985ee)) (q (w 0x12f42f284870a26 0x1a9c2cc869e88bf 0x144e114800e890f 0x15940dd899115b5) (w 0x62c3e68b208bcb 0x1e5e16587969143 0x8240c58ad705cd 0x8445a387b0914b)))))))) (q (q (q (q (q (q (q (w 0x2c7c18982649163 0xc4e108818b03e6 0x2a5a458c8b10171 0x153438a48cd99fe) (w 0x231c46648d18e22 0x23762298ae2919b 0x239a466c8911199 0x25624c8c2f30602)) (q (w 0x1cb469340cb8196 0x23346934993919a 0x274e1cf8cc0939f 0x27863df84350dd1) (w 0x5943108aff0c09 0x227438049f582c6 0x1944275845e946b 0x1bfc10480b90a3e))) (q (q (w 0x273c28f87070d3a 0x18ea22fc993119a 0x264e28f89e113ea 0x1a724f0c9e10c75) (w 0x264e25e851f1326 0x264c17382cb13c1 0x1c1c34e86ff097a 0x233422f89cf0a3e)) (q (w 0x117e46687c3146a 0x1efe3218bcf0f7d 0x183438d8b130de1 0x1efc352499394b2) (w 0x1c6c389870d097a 0x1efc4c987128f7f 0x17da22fc8cd08be 0x79c1c447bf9626)))) (q (q (q (w 0x23343a841e7964a 0x23360d881f08ea3 0x117e22f84a70ea1 0xb2c4c9c20905c5) (w 0x27860ab80b8939f 0x18c42fb8c350d31 0x97427f895093eb 0x8240f74a358316)) (q (w 0x2f0c2c0845d095a 0x12b64f0845f0316 0x229416f8b5706fd 0x12b427f8a3504ca) (w 0x27840c585811786 0x36c560445f88be 0x28d643188aa895b 0xc241de8d250a15))) (q (q (w 0x1ea455184e70ed2 0x13345c3825904aa 0x129c458845314e6 0x278410881d90ea2) (w 0x2aac044475188be 0x1da62c08b9f1522 0x3c04483c313dd 0xb9c04c87690626)) (q (w 0x2d5c0e481c509ca 0x62c0f787cd03e6 0x117c4f082110ea2 0xbd4043838c8627) (w 0x117e00382f30016 0x1ba23a8c05d06e1 0x18123b4c69d0abe 0x96461148b1911a))))) (q (q (q (q (w 0x109a4f7c0f501e6 0xbdc4c84127824e 0x824590499185fa 0x1db63b6869e94f3) (w 0x131254cc22d17cd 0x71c05344c580f2 0x1540b54aa383e2 0x2aa552c0af0156)) (q (w 0x23720a0c0af0282 0x2b461158563117a 0x214256bc2770ee5 0x2bfe1148af781e6) (w 0x1422580c7f315f1 0x31340074b0f87ba 0x3344d74b3f8ac6 0x285c1594b4784ca))) (q (q (w 0x2d2e28982ac9693 0x2d9634b873b0dad 0x135a337c07b0cdd 0x2de60ff857d0a62) (w 0xfe25c6c55f0d59 0xef42844b918802 0x6ec11482b29727 0x26464c8800e973f)) (q (w 0x215a5c6cb8d0d21 0x2f2e39688578ac6 0x1124200884312d9 0x25b637886a50262) (w 0x25b64b684310e35 0x27e4067810f0511 0x3cc11683c31532 0x2f3e6a086f0819f)))) (q (q (q (w 0x155c35288bd0e2d 0x22f63788a570abe 0x142a5f5c8910e59 0xf840a74c119886) (w 0xc141e78b949847 0x5b408b4b95878a 0x27b602889ec984b 0x2a5a61ac0791475)) (q (w 0x22743744c3f9122 0x12e417a800e989f 0x2e7e2b28b9f0376 0x14ba5cacb951501) (w 0x321e2188c5f8576 0x122428f86b10e0e 0x30fe61f83130afa 0x1c6257bc22d15ed))) (q (q (w 0x33c4c84cbf8ee2 0x26462648a72819f 0x29ce3348c3f189d 0x23ba50aca151695) (w 0x24ac54a48ef819a 0x2a565688b3e9257 0x147c3588c5f0e0d 0x20641c34ad18912)) (q (w 0x2b442d786e8967f 0x3245cd45af8a3e 0x2d2e1c0835295a3 0x2a5a5cdc8630879) (w 0x2a5e53985e1117a 0x1bc261fc1770af9 0xaec09d496d92da 0x22f454a896c99b3)))))) (q (q (q (q (q (w 0x22f654b8a730bc2 0x22f457b8a730955 0x245cf8cb88957 0xb5439f829692db) (w 0x4c438d82bb0e7f 0x1c14079896d0d4a 0x12ac45e83130d72 0x1bc438b855708b6)) (q (w 0x2418980cf14e6 0x62463540cf917a 0x22f60d681f48957 0x25b615d82c30c61) (w 0x1454683c50a29 0x177600285dc94e7 0x98254ac7250c01 0x2a44281847b167a))) (q (q (w 0x2a5e025838a84c3 0x14323cac2090f29 0x2e7e1168af78786 0x31ae17982f5070d) (w 0x32e617b82f307ed 0x22ba671c9310d2d 0x9fc22848af8432 0x33de199832088a3)) (q (w 0x227c53885b91521 0x2a1434c489f8632 0x349608180f699f3 0x1502696ca1905b1) (w 0x8c42854cc99992 0x34ce28b83bd1a5f 0x12346a0c2830a91 0xf441ee850a9a93)))) (q (q (q (w 0xd561aa838c9a97 0xbe417b800d14f9 0x355e29086869a9f 0x18ba137c26f0cf1) (w 0x16c634786870b62 0x1c3c37284270de5 0xd461b083509ab7 0x18cc35981270d55)) (q (w 0x1baa093c6910d5a 0x2e1c27242e585ca 0x9401083fc9ac3 0x33262a58cc89acf) (w 0x1ab43598bd50d75 0x18c2319c6b50c66 0x1a6434b869f1102 0xff469285449103))) (q (q (w 0x252446d832109e6 0x30743794bd58afe 0x992692c70f0dca 0xfe41fe85010ec2) (w 0x30743c047618afe 0x35ae07a85e70fa6 0x1f44280883d04c9 0x27e42b08d6b07f2)) (q (w 0x16143894d6b8afe 0x3146a54d6d8b06 0x158c2a0846f1a66 0x15fc1e883f907ee) (w 0x352e446860e9a67 0x1cec0ae806b0c01 0x1b8c28f86da9adf 0x35ce28f86e89ae3))))) (q (q (q (q (w 0x13926bac3b911c1 0x10f41b3836d18de 0x33244ed8b5507a2 0x187415d88750dc6) (w 0x31be2bf842b0d56 0x287635c8a1d0c31 0x1acc3868ad70c45 0x249449886b29993)) (q (w 0x35de1da8aa6924b 0x152c2bf897d12c5 0x1dfc59a497d868e 0x277436d477f8576) (w 0x152c33f877f1292 0x217c13f87608eff 0x1aaa42fc57f01e2 0x181a3bfc8610efe))) (q (q (w 0x152c3fa8c1d13b2 0x1a0412686e89af3 0x2e40fb8abd124a 0x359c1b68a5109ca) (w 0xf445ea843d107a 0x124c5aa83b90786 0x217c3bf8d791292 0x152c2bf842b1106)) (q (w 0x9360b788610ac2 0x151241ec3b50879 0xf44279843d1252 0x220c2bf894916aa) (w 0x24a45a08ca29253 0x10fc215824d02c6 0x24c4356424d9aee 0xdb427281f7124a)))) (q (q (q (w 0x2d541dc83d1087a 0x10ac3bf8d791292 0x35dc441854b0afe 0x317c356492590c2) (w 0x36c6b78c1d0de2 0x21842b08cc90ec2 0x2af40ae476190be 0x251c10680db0172)) (q (w 0x2d5419083d107fa 0x31bc3b089490926 0x24946b5885f0006 0x35dc441857f0856) (w 0x10fc126833b0ac2 0x1d861a388b4849b 0x1c3c37286f30c1e 0x3352126c561049a))) (q (q (w 0x24964a48b5507a2 0x30743438a770e19 0x31dc356492990c2 0x158449486810de2) (w 0x10ac441877f124a 0x1fd23bfc24d0afe 0x236c06d8d330e52 0x10f41e883dd07f2)) (q (w 0x15fc3bf8367075a 0x1dfe430824d0a96 0x1bc43568ad70c3d 0x15846648c1d1253) (w 0x10ac637892510be 0x1dfc441885f0afe 0x30746374925849a 0x3c447a8cc91252))))))) (q (q (q (q (q (q (w 0xf441ee83f911b6 0x24941b383ad087a 0x15842bf842b0efe 0x93452c8d25049a) (w 0x93621f85610856 0x218435582bb15e5 0x1dfe1ca897c875b 0x24966638c1d0889)) (q (w 0x10ac2b0854b075a 0x1dfc38a4929849a 0x2f5638786e50de6 0x9342b0842b1252) (w 0x317e2c3844a9253 0x10ac62f8a5915e1 0x9344948bd5087e 0x1122126c5610856))) (q (q (w 0x108c09585bb080a 0x1a6c2a584eb084e 0x25f41c98391068e 0x161c34c86970d3e) (w 0x185c2b0842b0d4e 0x1a922ddc563049a 0x149c290869d1292 0x19dc42f85ba9253)) (q (w 0xe3c44189231252 0x1a5c34c842b12fa 0x1a9c2c385610d3e 0x1a822ddc563049a) (w 0x1a5c34f85bb0efe 0x1584215824d0d32 0xaec172424d8ac6 0x218422445bb8d5a)))) (q (q (q (w 0x217e215877f8802 0xeb43724929849a 0x25f65f78448875b 0x11aa5eacd570e19) (w 0xf5c21e8367042e 0x25f2235c929049a 0x1bb2494c4010856 0x128c213497d983a)) (q (w 0x11ac49444a3868e 0x22d42fb424d849a 0xbfe18082fe88d7 0x694036424d849a) (w 0x181a036c6ad0c02 0x9342c04929911a 0xc0c182843c98bf 0x3326649892298df))) (q (q (w 0x30b2699c42b1ae9 0x25526abc6b90f5e 0x5dc215893103ee 0x255615d88610516) (w 0xf74284821f18e9 0x25541b3843d07a2 0x255615d828b02ee 0x255263ac025001d)) (q (w 0x8f43b94955849a 0x15cc1c983cd0bc6 0xd6415d844b0892 0x276c2298863087a) (w 0x1b0436b8c970de2 0x13ac21582bb12aa 0x21841458177049a 0xf3660e86b2847b))))) (q (q (q (q (w 0x10ac11e86ad0d56 0x99403e89e6847b 0x35ae00b85808bc7 0x243422b836d1735) (w 0x3c03e8b76921b 0xf441ee8509045a 0x84c2b684c5087a 0x15b626484e4898b)) (q (w 0x13145cdcc9d0171 0x15f42938679098b 0xa2c0bb888d0bf2 0x243435886ab10c2) (w 0x2554098824d047a 0xa2c0bb889c847b 0x35be1458c3e92ab 0x25c659a826712e1))) (q (q (w 0x1bc2493c367124d 0x1ab415d8c9712e2 0xa2c0bb842b047a 0x25dc1fc423d90c2) (w 0x35840b2883c92e3 0x20f60c582e7124e 0x113c51a49778596 0x252449e8aa6946b)) (q (w 0x10f410b8926954f 0x2a9c6bcc45310c6 0x2e410889769af7 0x29dc33f897782ae) (w 0x17d253bc43f0dc6 0x18324c1c2cb1306 0x25dc4c14d7d94b2 0x22342be8d7d0a42)))) (q (q (q (w 0x10fc145817714ee 0x35d445549778262 0x10ac4bb845310c6 0x35ec1458177049a) (w 0x25de2c3823d049a 0xed24c1c36714c9 0x249c21e856d14b2 0x25dc11e843f042e)) (q (w 0xd842e889268adb 0x29964e780b892ef 0x2fa53bc15704fa 0x20f26bac005018a) (w 0x10fc0ab80b90422 0x20f44a68d6e907b 0x10f241ec43f0596 0x114c4318d7b9306))) (q (q (w 0x20f6637824d107a 0x59427489c514c1 0xdbc1b683670436 0x35fe29386809afb) (w 0x1ba453b8d818afa 0xa2c0bb883d154e 0x2274378483d887e 0x20f448686e902ee)) (q (w 0x8f42b6824d0b0e 0x149c4374d838516 0x360c53b868110df 0x161c41e890d0dd2) (w 0x5dc126823d0ada 0x349211ec43f0516 0x1314347456d8856 0x24343838d6f0a4e)))))) (q (q (q (q (q (w 0x2184446860f0ada 0x1bcc09886e5049a 0x10ac6ad44c5847a 0x29de6ba8230907b) (w 0x20f448689550e0d 0x4c41268b410e36 0x1b924aac23d0de6 0x29da692c1311a96)) (q (w 0xf441ee8509122a 0x34966be8d2494ef 0x20f44868a77087a 0x1bcc09884c512aa) (w 0x93421f8c6f047a 0x147c358423d8516 0x35b46b744c58d72 0x255660e8bd4907b))) (q (q (w 0x336253bc531159d 0x29dc2244d5b849a 0x1ae43598395097a 0x20f46ad86ab0d6a) (w 0x10ac2dd8d6d0856 0x58c6784a77847a 0x55c05c88a502ca 0x356e6b68d710f22)) (q (w 0x356a251c4bd0945 0x5944944d7d983a 0x4c405c86ff114a 0x35f438681570a3e) (w 0x10fc41e8d5b12aa 0x29dc11e8d6d0856 0x24a622286d6914b 0x229611e842b114a)))) (q (q (q (w 0xa2c0bb85af0af9 0x336435c45af9ada 0x8f4126890d0b5e 0x8f441e45af914a) (w 0x1e5c0b288b0907b 0x1832458c1570172 0x2e43cb8165111a 0x4c4458851f02ae)) (q (w 0x243441e875b1ae2 0x35b412685af087e 0x24322d7c8a5047a 0x147c41e48b1849a) (w 0x16bc37888b10dd2 0x128c35945af914a 0x128e15d86ab0d6a 0xeb4663859912f9))) (q (q (w 0x934215890d0946 0xeb611e828b02ee 0x128e36d85270cfd 0x20f637f85270d0d) (w 0x1aaa452c0c5123d 0x9fc5dc48b199b2 0xa2c0bb885c923f 0xeb42d7884d0856)) (q (w 0xf3242ec23d18de 0xdfc1fd43cd8856 0x13e458381bd0642 0x3b425b84b10172) (w 0xdb41b08d3311b6 0x5dc12683dd087a 0xf344268c6f0516 0xaec35885270cf2))))) (q (q (q (q (w 0xeb463788b110ba 0x16bc11e824d1ade 0x16142c486b4875b 0xeb611e83ad079b) (w 0x11be2a0846f0a09 0x340a2d7ca591a05 0x16bc21f485d82ca 0xeb61d6823d0856)) (q (w 0x16be36f8b130bfd 0x255638085270d11 0xeb24bec5270be9 0x10ac4d243ad8b0e) (w 0xeb437686d714ef 0x277434743ad847a 0x8f453b87149773 0x352a11ec3ad0dca))) (q (q (w 0x1e442be43ad82ca 0x34ce2c38d0499b3 0x352e36b83950dd9 0x34126adc4a30af9) (w 0x1e5a682c23d1682 0x30743844d6d82c6 0x34ce699823c9afb 0x97a6c1c85f0479)) (q (w 0x1ba23dbc27d0f6e 0x149c3474d7f9afe 0xcec3db868e9b0b 0x1c1c6b783ad0a4e) (w 0x2fba1d6c6f30262 0xfac25883ad1a4a 0x34142b6890d0b02 0x10f441c836d1b06)))) (q (q (q (w 0x1b94379843f18de 0x93411e83d71a66 0xeb60d28c1a847b 0x1122245c48b0dfd) (w 0x1e74562456d95f2 0x262454347b78a5a 0x23862af88e09313 0x1cea237c46f07f5)) (q (w 0x5944164d0592aa 0x34ce42086aa9a4b 0x18e211ec2ff0479 0x33143724d6f8a36) (w 0x1a9c49b86a0998b 0x20026c1c6970d3e 0x16d40ef4d878f7a 0x16243564d89957a))) (q (q (w 0x16142b74d8b8de6 0x206a6c6c77d0dbe 0x2ba42fb481b80ee 0x252420e4d8f8d2e) (w 0x19da20ecc6f07ae 0x51456f45fb8bf6 0x1d842fb4d91827e 0x364e6c886970d3e)) (q (w 0x1102490c9211631 0x10ac6c981611b22 0x24e64c689388883 0x10fc11e824d0881) (w 0x110456f86988883 0x4fc0a2823d049a 0x1392220c43f154e 0x262a58cc1c30392))))))))) (q (q (q (q (q (q (q (q (w 0xac4029875f01de 0x22c6c780171632 0x9342158d7702de 0x4fc0a28351047a) (w 0x50e21f88610286 0x34b2158cca10891 0xf44587435183ee 0xd461a889270612)) (q (w 0x36c5608b5f1a65 0x28404c8471005a 0x1d7c27284e3063e 0x218c4908d5f196e) (w 0x864493830907a2 0x4fc2158a1d06a2 0x213c0b080b910c2 0x10ac0a181610562))) (q (q (w 0x4fc0a2823d049a 0x10fc553886118de 0x58454a40a18882 0x213c340856d04da) (w 0x28434c86ad0de2 0x10ac55384410172 0x4fc0a2823d049a 0x28642f843f10c2)) (q (w 0x18aa0a1c4010bd9 0x183c0b083518ede 0x2b7c33a807715d2 0x1b94353884f0d1e) (w 0x51409f88610142 0x10fc11e824d0856 0x2d5c4f785e28143 0x84c0c58b2103e6)))) (q (q (q (w 0x2a9c49389bc828b 0x51433b828d0d4a 0x198c45a85f70426 0x1a5c34f83470d22) (w 0xd1c5ea4145847a 0x17d2220c8b50fe6 0x3364220860d051a 0xa3643086631aae)) (q (w 0x9944cd80f10511 0x30b2220c22b0316 0xa36146871b1926 0x25240a286630882) (w 0x63451c45e39aee 0x1dec16489388ceb 0x266e10986751243 0x93421f81450bc6))) (q (q (w 0x252422087f4828b 0x1a6443086631aee 0x51434c899b047a 0x51621f823d049a) (w 0x1a9c34885891b1d 0x14bc30644418856 0x213c5a482b503fa 0x8ac55e815b0242)) (q (w 0x1aac57485f88bc7 0x1b94574860e9337 0xa342be899b0bc6 0x35dc4a488610172) (w 0x8f4126842b0882 0xac2146c1450cc6 0x514126842b1ad6 0x8f434886a70b12))))) (q (q (q (q (w 0x25243908aa68563 0x24b2158c2b10883 0x35ac15c45e38ebe 0x325c15a8a5b00be) (w 0x1dc331815b0242 0x25c24cdc42b0172 0x36c314801711f2 0x266c3468ac10ede)) (q (w 0x1dc2be8bd5068e 0x28414680b919b2 0x5141588861049a 0x2862158663087e) (w 0x112406d840112e1 0x1acc66e8017068e 0x10ac05086ab143a 0x2860a288610cc6))) (q (q (w 0x21840508cc90e1d 0x63c07a88548143 0x213c0268cce828b 0x514164828d97c6) (w 0x10fc12680a11337 0xd9c20e40a18562 0x2a9c1eb8417087a 0x325a050c0a10563)) (q (w 0x1fd40a2828d056a 0x362c22086990de2 0x10ac05086f30d5a 0x198c21f823d049a) (w 0x218c6378d7a8143 0x10760508453049a 0x249a220c7bd19b1 0x218c21e89ef841a)))) (q (q (q (w 0x287612680a108a6 0x10f46c78219124d 0x10ac35386910b12 0x2842298863047a) (w 0x21846ad4a39849a 0xee447c88da952b 0x31fc41e83470846 0x2a9e4308663152a)) (q (w 0x1aac33f8b370c39 0x2c3e0b782b895d3 0x86406b816f1a99 0x56c0908b49045e) (w 0x13940fb8ae900ee 0x31bc2158aa7002e 0x28e421e836d06ce 0x2842298863087e))) (q (q (w 0x2a9e50e80b9049a 0x18e44bc853b1105 0x28e421e8367154e 0x114c431841d143a) (w 0x15f220ec24d0142 0x1ba4378851f1b16 0xaac0e184e8943b 0x18e44bc82c90a76)) (q (w 0x27bc4ee86810456 0x287421e836706da 0x107434c86e91b16 0x934050845310c6) (w 0x286331843f047a 0x93452c8d930f2d 0x55c2fd441d847a 0x10fc050841d0172)))))) (q (q (q (q (q (w 0x1a9411e86a70b06 0x213c14344e9847a 0x85c19d8945027e 0x17ee1638581002e) (w 0x28420e824d09d2 0x1dbc30e441d887e 0x161c37244e98cfe 0x10741588d788c73)) (q (w 0xb9a20ec0a1049a 0xb1c2fd82111b22 0x844493843c8bf7 0x1a6412685fa93df) (w 0x10fc050823d083a 0x161c0ab8d808bf7 0x1ba443189ef0cce 0x1bcc2fd82b108a6))) (q (q (w 0x198c12680a1083a 0xee451a89368143 0x1a7c35386a11016 0x285a158c42b0d2e) (w 0x16e220ec5b5157a 0x263449c85fb8266 0x2694296857c93df 0x11063de86630882)) (q (w 0x11023dec3f110a9 0x284158842b1336 0xac6126823d087e 0x2dd2220c3950e11) (w 0x127c17885d913e2 0xd1c2cc83950582 0x1a6c35386910d42 0x119c32486970d3e)))) (q (q (q (w 0x1b743be84a085e3 0x19c0ad449f8dca 0x6b409081f50943 0xb244f7818d15be) (w 0x176621584eb05e2 0x266e18f818d08f9 0x24e64c68ccf1271 0xbc42ec899b1241)) (q (w 0x28411e84eb0856 0x17ea178c24d087e 0xd1c22045d9826a 0x23aa220c37d06f6) (w 0x1dfc23745fb8856 0xab407b850309f2 0x1dfe14685d914b6 0xd9c1b780a90839))) (q (q (w 0x13e421e8ced0556 0x84141854507ba 0xc7c12683fb0036 0x8f42278d83028a) (w 0x303a00dc0170172 0x51400b801b09ee 0x6e11e844f1b06 0x6a1b3c427198d)) (q (w 0x317c00b877f11f2 0xbc42278d8310c2 0x284126843f0562 0x360c164842b047a) (w 0x10fc050823d089e 0x2e40ff89d68037 0x1a7c35386910d42 0x4cc3e9436f8d2e))))) (q (q (q (q (w 0x514146441d826a 0x109e27d8c0e851b 0xab415781b30ebd 0xab23bfc36f0ef6) (w 0xee407785fb084e 0xdbc3bf80291316 0xdbc164836f051a 0xa363bd85e28053)) (q (w 0x13ec213c5fb1259 0x303c01383fb0772 0xdbc18f814508fa 0xa400b8d5f051a) (w 0xbc400d885f06de 0x10fc11e824d0562 0x11ea00dc0a10cc6 0x24e418f818d11c6))) (q (q (w 0xa415a82e48053 0xa637686eb097a 0x12f4014887d0ccd 0x1a6435686eb0dda) (w 0x10ac00d86d70de6 0x28421f823d049a 0xad4692846a8037 0x21da014c3470b32)) (q (w 0xa405c8697156a 0x1a7c35386a1068e 0x16bc37240298d2e 0xa340b28034851b) (w 0xa36215885c806b 0xd9c09081c3055d 0xd45f7828d05ce 0xa401ac2c70856)))) (q (q (q (w 0x10ac00d89290856 0x28421f823d049a 0x1a7c40586a68037 0xa3621586970053) (w 0x8f41468d6f1001 0xee405087e30cc6 0x114c12688631156 0x120448d428d8036)) (q (w 0x1bac37686f10dd2 0x28414686d70de6 0x29dc34b428d8036 0x55c53242b18d42) (w 0xf3456586ba85cb 0xd9e0dc800e85e3 0x25521b7c83d0fe5 0xdbe1b789230ffe))) (q (q (w 0xbc41e6cbb90e0d 0x2134287836e88d7 0xbc4637846b11f2 0x198c050801b051a) (w 0xee4213428d8856 0xac4146822b10d2 0x114c11e86630142 0xac401a824d0036)) (q (w 0x934050843f047a 0x6e21580a11252 0x93448684890af9 0x1a942c181770036) (w 0x2b6a01ac23d0d4e 0x28616a81f7056a 0xa361b683610f55 0xac630189a50d9d))))))) (q (q (q (q (q (q (w 0xb1c56d42f19b0e 0x236c4c882f10412 0xf441ee83d70bde 0x31bc486828d087a) (w 0x10fc126842b0376 0x236a178c0350036 0x20021b7c3d107ae 0x31b437244279682)) (q (w 0x1544383868f0306 0xd8425b81a3084e 0x31bc1b7843d06da 0x6c48682f10172) (w 0x2864413446b849a 0x154435d868f0c56 0xf74284821f1002 0x5c4c1843d07a2))) (q (q (w 0x2d0463782f108d6 0x93400d890d0eb6 0x35dc254883e88d7 0x214c09f8165055e) (w 0x260c00b843d10c6 0x10fc23582c7094e 0x243463782f1006a 0x1b92178c24d0036)) (q (w 0x109c2a886cf134a 0x93400d890d0856 0xd8426542f185e2 0xdbc240c43d08d7) (w 0x93400d890d18de 0xf441ee85ee8953 0x160e00d84818902 0x310201ac03505e2)))) (q (q (q (w 0xdb449384b703ee 0x206c34442f186c2 0x29722d7c9a50e02 0x1a7433b86910a4e) (w 0x2b846a645e382ee 0xf74284822f1b22 0xa3421e83d107be 0xf7460743df8376)) (q (w 0x7dc0d18a268bdf 0xdb41b08927096e 0x17ee54a85ef087a 0x132e41c84cb1379) (w 0x1a3c31581f71221 0x10f42a889270d76 0x2e426585ef0bf6 0x31bc21f83df002e))) (q (q (w 0x243462f85e310c2 0x8f400d8035049a 0x26f41ee884c8997 0x2a522fdcc6f087a) (w 0x2e40d182b10b5e 0xdb41b0828d164a 0x10ac2f184cb0bf6 0x6c4868035047a)) (q (w 0x19da158cc5f049a 0x1a9c0bb869d10de 0x6c486823d06c3 0x4fc19d436d849a) (w 0x11ac2fd413f932a 0x10fc158836d027e 0x93400d890d006a 0xd4c2e888c88563))))) (q (q (q (q (w 0x95c1fd83210006 0xf441ee85450a12 0x10ac2648977087a 0x26f219dcc6f049a) (w 0x243401a833b12ee 0xcee158824d0036 0x1a5c19d89a50d41 0x1204430823d0856)) (q (w 0xb9219dc2b10036 0xb9613e86a70b0e 0x8ac16381010951 0xcec13e8a9905ca) (w 0x10fc11e80350562 0x10f44c18444806b 0x31bc36b842b06de 0xd4126801b121a))) (q (q (w 0x5c413861e8203 0xf74284821f1322 0x1a044c1843d07a2 0x11144868c6f129a) (w 0x10ac356826d0202 0x1a0436b801b049a 0x1112080c0350de2 0x10ac080813f827e)) (q (w 0x1a6436b801b087e 0xb5a080c035047a 0x1ab40ff887d0ad6 0x9b417886ec84db) (w 0xa34333818313ba 0xf7c00b426d8d32 0x26f41b785fb0bde 0x2434374826d087a)))) (q (q (q (w 0x10fc1268d8b18de 0x1a6437986d70036 0x40401a8681047a 0x6c21f842b027e) (w 0x8f401a86990dae 0xd411e86990b06 0xd652b857c8037 0xb62080c0e11581)) (q (w 0x40430f40a18142 0xd1c4b8413f8d02 0x51e09a8146847b 0x1c5a00dc2ff0035) (w 0x1a32126c5210a4a 0x9b6126868b0a3a 0x2c1c146c0f3001d 0x12344f442b184ca))) (q (q (w 0x845fb42e59746 0xbfe5fd85aa85e3 0x198c167886112d5 0x29a4374433b893a) (w 0xaca1b6c0670c76 0x15fc11588690196 0x1bbc53486408197 0x7c4033836d0676)) (q (w 0x7bc0c584530196 0x15fc56d82c9093a 0xcee2c387188197 0x2e21b6c8bd0171) (w 0xbe444c436f83e2 0xf7e4d3850a87bb 0x23fa21ecc330ced 0x60c1294435886a)))))) (q (q (q (q (q (w 0x11ae03389f6888b 0x251a21ac3470869 0x13244834481842e 0x9400c83428953) (w 0x15ae5da87ca8997 0x160e13e8b6d0f95 0x16be0f78c8903e1 0x178e0ac8729185d)) (q (w 0x3840ac81250ddd 0x5940b386410c4e 0x1ec4de889e8bdf 0x20cc3c684430746) (w 0x123441187108bf7 0x19c40c8847b08fe 0x1e341c783190af2 0x8fc13485fb0c16))) (q (q (w 0x1c42301c6cd049a 0x227c20788191626 0x17ec30586031492 0x93438c86ef0d9a) (w 0x9a43c683190886 0x842ee4603847e 0x8fc13488330c06 0x2adc2c045dd8886)) (q (w 0x9c1c5847d06be 0xc642218a730042 0x180e001823f04d2 0x189c333c0670edd) (w 0x93420784170e8a 0x7c23a2c23f04d2 0x1442bc84d703ee 0x277c23f8a8b0096)))) (q (q (q (w 0x200c47a871108ba 0xd3c49d838f049a 0xc1c30186cd113e 0xc64221874512fe) (w 0x17762ee823f04d2 0x7dc0ff89c50d6d 0x7fc120874c8c07 0x182c5e488228483)) (q (w 0x135a3a2c5dd0af2 0x59c1ca86030af2 0x11fc2ee86e10e8a 0xa0440b8711139a) (w 0x93411f8269082e 0x93410489c48c07 0x1ac53486ee8e8b 0x59c0b1860b0c82))) (q (q (w 0x1b8430180b90e8a 0x1cdc30546038bba 0x180c35b85dd0dc2 0x9a420b88170e22) (w 0x269239bc24d047e 0x1cdc0b086410866 0x205c38885dd0dc2 0x93420b854908fe)) (q (w 0x2b6239bc23f04d2 0x6b41548533155e 0x48465786a30592 0x93420b823f111a) (w 0x182c2ee86e100d6 0x1fc438c453382c2 0x1d1632086030d6e 0x1cdc13381030a66))))) (q (q (q (q (w 0x132440a8b308a67 0x205c60c826708ba 0x14cc33882410e22 0x1b8411f82690af2) (w 0x1adc12684170bba 0x2f1c47a42418c06 0x1e6c1f085188a67 0xda39bc4170232)) (q (w 0xc7c08b815100be 0xfec18283e1056a 0x2f1c28c8b7b138e 0x9a42bd850f0a76) (w 0x45e1268417047e 0x1d1408b88f51381 0x1bbc218873704ce 0x105c2ee86e104d2))) (q (q (w 0x90430186b7049a 0x15e416a4117847e 0x1a8c02d81468e6f 0xad416182bb0c82) (w 0x1adc13380ff0e6e 0x3ac2e182410c06 0x52208bc11701de 0x205c4e0405580aa)) (q (w 0x45c2ee86e104d2 0x45e11f824d082e 0x45c0a3c4310ddd 0x9061858962822f) (w 0x182a08bc1170e31 0x2b043704603916e 0x45c31380e10bba 0xda44de8d488e6f)))) (q (q (q (w 0x12341098b3109ce 0x45c167824d0d9a 0x8fc13487370172 0x101420485c48e6f) (w 0x1dfe2bc844c8e8b 0xb623d5cc590e31 0x1dc435147ff8af2 0x316462d844a9003)) (q (w 0x15e462287190af2 0x1ffc32a8205072a 0x45c313826b0e22 0x1be436585dd0dc2) (w 0x113408b86270812 0x15e439b8711072a 0x1b8430185dd0dc2 0x45c31380e10bba))) (q (q (w 0x177445b86e0840b 0x9ae08b862701c2 0x117460c8ce11059 0x2cc40e48cd10992) (w 0x9ac305821b0982 0x8fc134824d091a 0x9ac2ee83ae84d7 0x29a260c2050d6e)) (q (w 0x1dc05c8ad50cea 0x5742f7860b00ce 0x1b8419b84c106d6 0x45c31380e10bba) (w 0x8fc134824d0c16 0x267a260c2050d6e 0x45c5d0889314c2 0x1adc3058215049a)))))))) (q (q (q (q (q (q (w 0x81435b84c10bde 0x10044bd424d8c16 0x17743708579049a 0x81435b826b0e22) (w 0x3842ee86e1116e 0x112a08bc1170c4e 0x2ed42c14205828e 0x7dc59080b8849b)) (q (w 0xb5c51482d504ce 0xf161e983c484d7 0x1306103857912c1 0x5ec33884fd03c1) (w 0x81c2608263150e 0x81e30581170d16 0x2a1a260c45d08f9 0x1ec1c544fd8512))) (q (q (w 0x1776339815c8b07 0x19c03b87b90dc1 0x9fc43c84a48bdf 0xfe41fe83d30a8a) (w 0x932252c1170d16 0x2eb42e18aa50f2a 0x129407880f501e6 0x1a2c36689bd0612)) (q (w 0x139c24984e5022e 0x1f6a252c4e5099a 0x7fc35b460381e6 0x45c345857902ae) (w 0x2ac02f816a8e6f 0x5405980e68f73 0x39e0ae81e102b6 0xc241e984970a8d)))) (q (q (q (w 0x39c03b86e10622 0x14a417d846706b2 0xff42e785d30b46 0x3c400b840d07f2) (w 0x1be436680f904fe 0x1a2c0ec84010d96 0x39e29584cf022e 0x14a622180f51415)) (q (w 0x19c4da8bc71099 0x110c1fe831107f2 0x1c622d1c0770dc2 0x15e41cd84d50986) (w 0x165c09586ee8987 0x36c0ac84c30f42 0x195436586f90b46 0x130e0378073099e))) (q (q (w 0x130c0ae80fb05b1 0x1adc20080e70c4e 0x45c345857902ae 0x3c400b8a1a81cf) (w 0x102c1ca86270dc2 0x39c396871716f2 0x1adc0ec84010af6 0x45c345857902ae)) (q (w 0x1adc653871681cf 0x45c345857902ae 0xf4c66582fa8987 0x15141fc84930ba6) (w 0x3c400b8779081a 0x14ac20080f904fe 0x151424989e285f7 0x1b341ac89610a92))))) (q (q (q (q (w 0x1a2c2bc81570d6e 0xdea206c3f9022e 0x13343a845a380ee 0xb5c13a87aa8b9f) (w 0x15e432a86f905b2 0x55c35b840d0b8a 0xbec31384010af2 0x76407387110986)) (q (w 0x1be436581170d16 0xea425242fb8d9a 0x19c03b82190dc2 0x36c625815d0c16) (w 0x1c4426182fb081b 0x68c5ef40e781ce 0x77c32086a30242 0xbee534875902b6))) (q (q (w 0x174e1c8842f0895 0x1b84377807705f5 0x39e073857f0886 0x29e408b89970d15) (w 0x15e40ab80b90d9a 0x133c08b868b04fa 0x8245d442fb8d6e 0x1cb40c5895108ba)) (q (w 0x55c05c84cf05f6 0x45c34585790d6e 0x6b43ac86a285f7 0x7bc0f986ef00ce) (w 0x1c44108872d0316 0x15e40ab80b905f6 0x133e35b81170d16 0x190427284331159)))) (q (q (q (w 0x9f44d489cf03a6 0xbec3888211099e 0x15e435b81570172 0x251a17dc1170d16) (w 0xfe41ff840f0706 0x103c6ba44339a52 0x110c0448cd5060a 0x97c00488ef0866)) (q (w 0x3514065870a8867 0xbec08b868b0d9a 0x256411a87d7172a 0x116c12f8433001e) (w 0x1a2c59081f10312 0x19c4cc86cd022e 0x110c1fc40cb83e2 0x320c38c44339aea))) (q (q (w 0x10cc390814f0c82 0x23bc06480c1043e 0x1a8c00780f317ce 0x7140d7898709ca) (w 0x32c0e481ad038e 0x45c3458b210312 0x3cc2e140cb8d9a 0x2d5c1318b97099f)) (q (w 0x45c34580cb03e6 0x1ade1ca89188197 0x2caa3a8c35f075d 0x1a2c3668b210196) (w 0x14441940cb822e 0x20c08b868b0f8e 0x7d40dc82348f57 0x1f5e041800904ba)))))) (q (q (q (q (q (w 0x23523edc1cd00a5 0x1f6c1a58965137a 0x32c0f280830d9a 0x200e10680ca8fb7) (w 0x1f5c4018d230fb5 0x36c08b868b0f56 0x133e07a84ce8f57 0x1eae08b868b0f56)) (q (w 0xe5435b840114e9 0xbec06581f70af2 0x266235bc7ab0dc2 0x1c44109860b00d6) (w 0x32c3d586e10d6e 0x2a1c4018b2a8197 0x32e08b868b0196 0x99c2bc881503e1))) (q (q (w 0x1c4235bc2fb0196 0x182a3d5c39f148e 0x1eae0d787ab19e6 0x1eac38c85790409) (w 0x190415a82b88f57 0xbec2bc87f105aa 0x1e4023804102de 0x99c16780090f56)) (q (w 0x45c34580cb04fe 0x23d5c71905f6 0x8a45f247d781ba 0x170c01181ee8fb7) (w 0x1a8c15a81ad0fb6 0x1dc416a81f70c82 0x99c2bc82d90fe2 0xbec08b868b0196)))) (q (q (q (w 0x190635b87ab0e32 0x1c6432081ad1001 0xbec06582670af2 0x19c4cc8a868197) (w 0x1a2c065872d0f8e 0x7bc0fb8961022e 0x1cb40c582fb0af2 0x190608b868b0196)) (q (w 0x15e40d68cbf0d45 0x98c133864105f6 0x1a2c065872d0316 0x84c30546b7822e) (w 0x5745e186e100d6 0x2d5c028845d1066 0x36c2678049037a 0x1cb40c586410d6e))) (q (q (w 0x12608b868b0196 0xf1c226840901cd 0xe8c38883090e6e 0x1b341c783a9074e) (w 0x1a2c07886270af2 0x19c403b86e1022e 0x101407340cb8092 0x39e02486710812)) (q (w 0x19543658a2f0ddd 0x1d341388cfa878f 0xbec32a86f9078e 0x189c024867100e6) (w 0x56408b868b01e2 0x103438843c781b6 0x1b84221872d078e 0x17bc024867100ee))))) (q (q (q (w 0x1dc37084430196 0x36c0ae80490ce2 0x32c625860a8197 0x32e024867101b6) (w 0x37413c89b50e05 0x16742d285970b6e 0x45c32a86cb0df2 0x1ec25243c78196)) (q (w 0x110c5368aff0b86 0x182c1d481f70e5a 0xbec024867103fa 0x2206c1170d16) (w 0x77c0598015007e 0x1dc560815b03c2 0x11240a38718802b 0x1034247403f8af2))) (q (q (w 0x98c13f862701ce 0xfe418c872d032a 0x1a2c221852907fa 0x10040658049022e) (w 0x1ee405740b3807e 0xc8424984e6828f 0x9fc43c81471ace 0xb3c1fe865b04c6)) (q (w 0x45c345872d0196 0x19c40fe860b03ee 0x32da206c2fb0092 0x24ac2e18147008e) (w 0x2eb442883fb019a 0xb3c08b868b0642 0x12400b80cb05f6 0x91f))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(10,15089792472952080818210),(11,14966702233),(13,16309264590),(20,70729023050632425674235962),(26,1117021359039250550),(30,16616688715105562351234600718490025990),(31,133048893849688),(36,133052651987058),(42,66496823744058005491163275),(54,58033752485730072190738479),(69,113261375783055),(70,9224435015574619799756),(75,14026924169),(77,126456051982451),(80,619028659444811953933776330808),(83,53198639705774138227523718),(89,1090003614867316850),(92,1425454),(95,69521204567150204940370054),(101,133051041374322),(103,74961887318280648151580800),(115,8928760122709215936537),(118,1004403330808021039),(128,43434400669721),(139,133048893849655),(147,70729761370807568561832000),(156,12483526811),(157,9224466480289810972731),(159,819738701105586223),(160,62871116281940435107168392),(161,14563647579),(162,1094501715594895495),(163,62871226962402128585408648),(171,106115154051119),(184,255045873673483133110011969546),(185,2170465435547780508135207559380998),(186,34458075451054643992657938),(187,1523835),(188,1819509228529057826),(191,8120893520),(194,702631914976534584),(195,10847144912192706764806),(205,563014830714789947),(206,13282196230454150496295),(213,1085496715363197073),(237,36874451373274354178801679),(243,4787230567801684267853193982386351),(244,100067437764751),(246,851277098341679246),(256,563012083009314833),(258,1089941486957379664),(259,4908915114647068470241528504000577),(273,517946396499173414),(275,11289920813158069854226),(284,36272091640008663909163026),(286,549710664971540752128096821327),(288,896275155826376783),(290,309520977762821076142776508458),(294,75264561580628611954041006),(304,40380168722265586201373020524677218454),(308,133056343490679),(309,69822624243674542282121276),(310,136355683680375),(311,9150449851754151936057),(313,75263602219316446341030067),(326,873798943158386822),(327,6752183902261104467982),(344,7158160957199395111050),(348,56825417187140972361957516),(360,481935191867539503),(361,4464648029931456340016),(365,1116994974384054330),(368,869295894964707481),(370,1121529364297343160),(373,1468229558448218118),(376,824254950485975175),(381,133048893849664),(383,1004405532986228875),(391,13282196222757367775272),(393,1117014766332076160),(395,102264245444630),(400,1035941177416278150),(402,927784408554381371),(403,74962330121231253120090162),(404,72846488427326089379152024),(408,1094503917571219657),(410,4612231016111888195664),(411,136905439715529),(413,16241401970),(415,1089999768120123498),(424,83571205660686),(425,113263389532298),(426,70730351734181820101673098),(427,128656686538890),(429,9150512868059980980271),(430,37480722275694266527842370),(432,126456320933946),(433,1085481873164558512),(435,7158178969948368552070),(438,102815478431790),(439,96768432914478),(443,927820691297132582),(447,124806851911818),(466,8670969627573507727499),(470,481918149437284378),(473,131955422773392),(474,117112015798416),(477,1522279351851835410),(479,9150675063626660593871),(482,134706416476306),(483,329427727834256195235134148758078824202246),(486,1035927978444292218),(494,137455330025667),(495,73753441132045027646038194),(498,119311173279886),(513,66524816048183),(515,8670987650768647307402),(518,40214035502727706632106175056537600049),(525,1121515617918664857),(526,7600900817820719300686),(527,127006680727726),(531,136354878374010),(537,69521204567146904996200595),(538,4612167953620597694493),(541,136354877857882),(542,69520097636370898410143791),(543,1810588),(544,8855491047726470709262),(546,4353895502396998934550),(552,75263602219314245438480520),(553,15705358563),(554,122060086124691),(556,121510196502728),(557,16242229475),(558,16242262243),(559,999912929817378960),(560,36271648864101102147403810),(565,12483420284),(566,1094503917571096746),(567,619045284278066757803490033814),(576,9187564032779745771713),(577,62129655570505),(579,8633913958155342544954),(580,1117019163908300858),(581,1117021365884346474),(583,181107549963201071639582014994002544535933575456809074),(591,72544183180912846577451050),(592,1171482),(593,1035941176207663182),(595,16309379294),(596,1126032413766058186),(597,113811735830663),(598,10134085679),(599,9261323982526869790862),(608,1089999768187879590),(609,74962329576229718047719471),(610,1117019164310954048),(613,8560262142083443318919),(620,131953878589552),(622,9187564043226112524439),(624,72846340916443688849703106),(628,927841588997636110),(631,132506721984672),(638,74961924076660808159002774),(648,10469466134),(649,7158178974346951868550),(650,115462613680263),(660,118761148833927),(662,1117024661198004336),(663,4612231019409416134716),(665,9187568552323835429075),(666,545000433883217976),(667,72542633271594239006277657),(692,4929207432910592668744105266987142),(693,616567288468572639522354290862),(694,1116976279062282330),(696,9039481125597648617532),(705,8191291231262276198539),(709,102258473934862),(710,8120819785),(715,14351864145614343323654),(716,563012083009683516),(717,14942159955973048975366),(719,1842027226665910306),(720,3318025),(721,43985767284783),(722,1769969632627982370),(723,297135835857880420980431011864),(724,3187015),(725,8228094636420488282251),(726,3350823),(727,1035927981665935530),(728,70728875764892618084179994),(730,1080969473349263407),(732,124804368777350),(733,72544183117864100659150907),(734,14942313105852063088706),(735,1058448728514674830),(736,1035908187906162790),(737,1089951383434608754),(738,15052993570294320398402),(739,1080944184179867760),(740,4685726898013906062843038862606392),(741,9187523499831867146419),(743,8892321549808993648779),(744,137454725710001),(745,70374851731533),(746,702641815480746012),(747,1117025762320244814),(748,1022419930287661190),(750,999917869901406222),(751,463901001410535466),(752,1116972981198831736),(753,102265051111446),(754,1058449279075877039),(755,1053922586415644778),(756,828762948495417479),(757,657604719695413264),(758,8389353560),(760,3959660558),(761,8670969627573977489550),(765,75264155599128906498711686),(769,999917878827737235),(777,1121528813870244045),(781,684627416971264024),(790,8855486620552499159242),(793,8855491103256975245371),(794,1094477525197996179),(796,13825482830),(798,12483264539),(813,126457193283751),(814,8191331766408306016398),(816,7584186441),(817,1917051),(818,481939042305957930),(819,9597018137),(820,1818747),(821,1040455772629557383),(822,1044962121035997319),(823,8670969628123867521163),(825,8191327190232319844366),(826,1040428282691068039),(834,38690238463189494776291419),(841,126456924520550),(862,69521425955088591450652822),(871,16107135088),(910,102266796662923),(911,109408990912586),(912,121510599205058),(913,999912930287362190),(914,576496490189807633),(915,1116994972639232050),(916,6107389974),(917,136351925075990),(918,136355684073591),(919,16845373558),(920,1080990362393010288),(921,133606435250378),(922,119310703411353),(923,8928760122710826557487),(924,126456320278555),(925,70376663769147),(926,1080990364070625361),(927,453131393819600686969470279706),(928,118761216139399),(929,119311240405195),(930,15052993573043099418649),(931,954878033860771985),(932,584374197285134641396436189324),(933,14026801240),(934,62126769504303),(935,828762947153240211),(936,1080978823360110792),(937,70376328200209),(938,999911280751091847),(939,12483256427),(940,6107389966),(941,136354878374007),(942,481917598943272974),(943,8965991420966902775942),(944,58829979639825),(945,508942495175229478),(946,72845418453126567274225816),(947,109962371203209),(948,126456320450662),(949,8892366588004559020166),(950,619041353129028925741836615738),(951,3691192334),(953,68723839295544),(954,1044962122311065775),(955,9187564043226314105007),(956,136904768422041),(957,873801142584434822),(958,8855491110951476633678),(959,7986675792),(960,80273610948698),(961,80273610948732),(962,864771402066083904),(963,837749804301860922),(964,12953518240),(965,3320792277422692532264),(966,127007553347786),(967,1040432131049119914),(968,1117005969500332110),(969,819735405792378934),(970,106114617294987),(971,106114617442461),(972,1040432131183337622),(973,136905573728409),(974,62128514523165),(975,481918149437308975),(976,14315123807345938333762),(977,619028659481759493526752977030),(978,1126006022265569458),(979,1004406083547447435),(980,14899765398),(982,1117025761380720704),(983,1116998272918937664),(984,1085473625686343855),(985,1094504467595583658),(986,1040432131049119886),(987,74962256073003291491655759),(989,999913480378720398),(990,8966122038550773293222),(991,6862837382493355335738),(992,67103057766500568564629638),(993,15704998011),(994,1044962120432017583),(995,1040432130981970062),(996,85766269542459),(997,8929260061856649109678),(998,15503745190),(999,783706608773414958),(1000,999881590447358086),(1001,927821796849270862),(1002,842269899086741643),(1003,123615100178949695544049670),(1004,132506722082991),(1006,7584022545),(1007,1117025214578606256),(1008,1130538209128112274),(1009,16644964481),(1010,134156727574675),(1011,14351864159359312551942),(1012,72543740508641409404895374),(1013,137454725710013),(1014,131955691233424),(1015,8523395675534191108231),(1017,8389574747),(1018,1116992771736944730),(1019,4612235519711515525162),(1020,563017029738184778),(1021,4722929496602458988573),(1022,1035927975893524519),(1023,65425304387632),(1026,15704342621),(1027,481917598876090382),(1028,4612194984015327404091),(1030,1058470169796755610),(1031,8191291231259122057351),(1032,103912439291960),(1033,97315369525308),(1035,1121528813870317752),(1036,1085484072456282306),(1038,1126029114626760843),(1039,1126029114626662539),(1040,1062978719844131005),(1042,4722875449006535221295),(1043,531455546046693401),(1044,12685009038),(1045,1080959577744744497),(1047,999917878425231510),(1048,4722929494952654798896),(1049,127007486197902),(1050,7084252354570109820987),(1051,131953878499342),(1053,132505044336841),(1054,1053968768856678506),(1055,9150670557827942711496),(1056,6174736449),(1057,1237018),(1058,7084387452663326171179),(1059,133055471313042),(1060,1121529363693240532),(1061,8191327261709301309643),(1062,9187577558973267247304),(1063,9224466514930870706330),(1064,8486326530506415587462),(1066,1094477526070509718),(1067,1094477526070542490),(1068,1126006022265454746),(1069,1099011915513651410),(1072,1572993),(1074,68727262109756),(1075,106664910053514),(1076,1094498968359362743),(1077,562985691509047322),(1078,70376932450419),(1080,127007620407462),(1081,70377133531224),(1082,66524816048153),(1083,62127709175822),(1084,13355909257),(1085,1121528813870252208),(1086,508966136822898735),(1087,50583642390587),(1088,8634004070284359598138),(1089,16175136976),(1090,549489187821674525),(1091,601696894284350887331099623488),(1092,8523269556600267137170),(1093,8892375597952794116272),(1094,5301813265),(1095,102264246067216),(1096,16309272763),(1097,62871522110311706454532236),(1098,127007687565462),(1099,68725584248858),(1101,999913480378343563),(1102,70376932450407),(1103,69823657410004893865951366),(1104,1040432681274704047),(1105,8670969628123868012742),(1106,102266997989527),(1107,1171478),(1108,127007485812883),(1109,9224489063168194805970),(1111,8892267471974620553352),(1112,619043469487155044394300194875),(1113,6107144214),(1114,5302206481),(1115,5301780497),(1116,7969939278233015541774),(1117,70377133752379),(1118,102816082608270),(1119,9187577545775973195927),(1120,102265050841102),(1121,9187577559523492823249),(1122,819746951604134034),(1123,15772401851),(1125,70377133752411),(1126,129204428857486),(1127,111612913737874),(1128,133057014095984),(1129,576529477887787088),(1130,9187559539076259971256),(1131,5071204110804741054825783316865158),(1132,999913480378728583),(1133,69521425955102886645530818),(1134,9224489063168731824306),(1135,1035929081647349934),(1136,50583642456123),(1138,9150666051479267909830),(1139,74961592125354319019557047),(1140,1117025214175772872),(1142,563012083009781840),(1143,116010826260627),(1144,1121523315976560841),(1145,9150666051479267770566),(1146,1121530463808970968),(1147,1121502422369616022),(1148,14563672156),(1149,1094493470600011923),(1150,1094493469995614355),(1152,9224471048769685110966),(1153,9224489063167255265458),(1154,132506990543019),(1156,70377133531216),(1157,43985767317521),(1159,127008090243279),(1161,9003105606939492958390),(1162,1121530462130938039),(1163,116560246309013),(1164,5906235457),(1165,563012083009781839),(1166,68727396524097),(1167,136901480038553),(1169,70376663900251),(1170,1080992559604031547),(1171,132505983885488),(1175,16779141315),(1176,68723839295536),(1177,4501487489178541875226),(1178,1126033512673747122),(1179,4612194984015730270287),(1180,619043469044415206317259726982),(1181,8634076139976448901318),(1182,9187573055923462799573),(1183,74960263824622988083028042),(1184,563008783400951837),(1185,62127709175825),(1186,106115422945456),(1187,9187564032779745771696),(1188,136905372786896),(1189,9187564043217320550460),(1190,136351656632410),(1191,50033080901649),(1192,1117024664487215270),(1193,70376932401207),(1194,1080990366620901488),(1195,15704481907),(1196,7158129430352400441490),(1197,70376865292379),(1198,1121528813870399686),(1199,70376663965803),(1200,101713416036400),(1201,481935193277063238),(1202,136905439699145),(1203,106115422879904),(1204,132504104689824),(1206,837755300987019325),(1207,132506923630768),(1208,67103352657658782212120650),(1209,66498742345056558871937164),(1210,122059884716167),(1212,8966153550553824026798),(1213,70376328200271),(1214,819734305005428752),(1215,1089993170111594694),(1216,132506655146185),(1218,136904701657289),(1219,132506990485680),(1220,69822218379288219287560252),(1221,1040453574210011271),(1223,102266796204086),(1225,106115490054319),(1226,129205569806490),(1227,9187568551774012317879),(1228,1237006),(1229,127008761045127),(1230,8389263389),(1232,14899216502),(1233,137454725906634),(1234,7584055375),(1236,1121502422705299632),(1237,9150666037730405777500),(1238,1044962122311057582),(1239,8929061901822569136274),(1240,619026846056127575136335683754),(1241,1269774),(1242,127007485771918),(1243,102816619479187),(1244,9224457533572756660429),(1245,1085484072456175761),(1246,136903761952962),(1247,14563278913),(1249,1040453574210281607),(1252,9187568552323835470040),(1253,1121529364297220297),(1254,1121523865061171353),(1255,106115221545117),(1256,9224462011331243327658),(1257,79172421263441),(1258,9187564044322335940742),(1260,50033081147409),(1261,75264524642054433703206971),(1263,127558852821199),(1264,106115154428032),(1266,132506923434129),(1267,8965991418767879520390),(1269,9224218816399394660499),(1270,999913480378474635),(1273,106115221397649),(1274,837755302262030383),(1275,12483264526),(1276,1094496769738727571),(1277,1126036812349587669),(1278,9150512885655724359771),(1279,1022381993579307046),(1280,9187564032779678744770),(1281,9597313083),(1282,136355549880537),(1283,74962367014719950362837190),(1284,116009685147786),(1286,100061799997494),(1287,68725584363585),(1288,111608819572762),(1289,1117006520397512823),(1290,619028659481759492426704306310),(1292,1116992773347090489),(1293,1040453574210478230),(1295,14497112087),(1296,579423041480217957366827696266),(1297,113809520967815),(1298,12214575158),(1300,576522879072960559),(1301,68727597441077),(1302,113262651121745),(1303,14942272563556993163270),(1304,576496490391183385),(1305,122105197422654854925770786),(1307,1126033512673779925),(1309,1085463728873414798),(1310,9224430486133851676826),(1311,562985691509022737),(1312,1094503917571219669),(1313,837769592356388886),(1314,72846377854976078946623630),(1315,132502896590990),(1316,8191286724913870004363),(1317,8486322025257252274310),(1318,2048207),(1319,896312544523829383),(1320,11745411214),(1321,1085463728604979342),(1322,70730351734181270345859210),(1323,136355146326136),(1324,12953297041),(1326,8188248129),(1327,8117414157133615882380),(1329,1126003273486385299),(1331,990879889489084564),(1332,6107144206),(1333,486447590205251631),(1334,114363102011527),(1335,91812442529806),(1336,8191327255111224582282),(1337,133054799724679),(1341,873796744135131270),(1342,75566829861463123251609746),(1343,510078448904709590268682559514),(1344,8486502188486216564870),(1345,1121530461325639864),(1346,563012080190840849),(1347,1040432681274695830),(1348,132506721845419),(1349,8523413684433464967302),(1350,117111881121927),(1351,869298093987930257),(1352,127008761307302),(1353,8523413689381267292294),(1355,8191291231262612177035),(1356,133603012305043),(1357,1080992567254687822),(1358,72543740526655808182812814),(1359,132504104689848),(1360,4353949574183454040102),(1361,53199193144128995025076358),(1362,515041091275998237371667669128),(1364,599232499111764944048062873743),(1365,127008760782983),(1366,91812375379982),(1368,1062978719843958827),(1369,1121528813870399654),(1370,927843781712404495),(1372,1126029114627170474),(1373,68727396507707),(1374,113259361722383),(1375,4722875446807444717585),(1376,5301985302),(1377,7584022607),(1378,1116992773615968284),(1379,7121289990348781879448),(1380,1126032413766205610),(1382,1099011915513610422),(1383,563012083076890704),(1384,1126033512673271955),(1385,113254932635670),(1387,563016478237351961),(1388,6936818044912077586578),(1389,75565021909394468820607146),(1390,9224245838549129494703),(1391,1126003273486426266),(1393,1126036262593773746),(1394,864749957629435968),(1395,1116998273120755879),(1397,563008783400951834),(1398,1090003066655006832),(1399,1126002722925133966),(1400,131955220938833),(1401,594281948618065073955322576956),(1402,1117025214511497392),(1403,1126033512673460371),(1404,136349643128921),(1405,12483526670),(1406,39881627066971635936309555118835105932),(1407,8486344547653704114310),(1408,1116976278861168729),(1409,73450730043775005798588550),(1410,1053939631328673808),(1411,100617260753031),(1412,8670987641421523443850),(1413,563017029738184730),(1414,1278045),(1415,475425800392079190192571941004),(1416,6936818044912077586583),(1417,68727060783121),(1418,9224430507025579335855),(1419,1022384192871030826),(1421,1040455770549117063),(1422,130307765969102),(1423,96768768532615),(1424,8523269561548874842287),(1425,7158165463547868733606),(1426,1062978720112394410),(1427,1126032413766205615),(1428,1121530463741853880),(1429,1121529364230226104),(1430,15906234534),(1431,134705611301043),(1432,1121528814205984944),(1433,8597223194668955984042),(1434,4362567736),(1436,927820691297132586),(1437,8228198217561643622548),(1438,131957033476281),(1439,72845971941027068830597314),(1440,2031745),(1441,1121502422369714342),(1442,136355549880529),(1443,8929174493463661822102),(1445,941364485930737802),(1446,134704335896755),(1447,1053910488633172043),(1448,9039854957905986379926),(1449,1089997567486255182),(1450,70428415494743934446977218),(1451,96768768655499),(1452,1116971880411979792),(1453,1089973376754573478),(1454,101167352037529),(1456,1053968764628787306),(1457,9261355500028216926374),(1458,927843786410606670),(1459,563012083009462289),(1460,1080977172481056822),(1461,62129386946608),(1463,563017027590438941),(1464,927841582420713487),(1465,35738087718941),(1466,563012083009585200),(1467,132506923163790),(1468,316949526759176618093245374511),(1469,4612235521359776063548),(1470,70376462573671),(1471,4612235521359776063517),(1472,101713214709789),(1473,128106460790951),(1474,113259362353233),(1475,130303940485286),(1476,75264635363083714307678358),(1477,114912791191690),(1478,105565599522880),(1479,8486502186283435081811),(1480,122059884773465),(1481,1126034063570411698),(1483,101167351849095),(1484,75264635363083714307678375),(1485,95663619170363),(1486,7158129430351393734795),(1487,1126033512673501331),(1489,1121530463808970936),(1490,1126003273486426259),(1491,85772310077578),(1492,129204428857510),(1493,1085473625619234991),(1494,128103306305670),(1495,1121530461929611447),(1496,130307094700046),(1497,56826413423919739052351627),(1498,1121528811319943351),(1499,16778993815),(1501,1094478076094857386),(1502,14027030656),(1503,4722929494952654995504),(1504,10470252679),(1505,9150666051479267631279),(1506,106115422945455),(1507,16443654355),(1509,74961887160654662267519095),(1510,1080992567255072880),(1511,16644006008),(1512,9224286370945775779996),(1513,75565021931913017451471018),(1514,1117021362663121002),(1515,563012083009675324),(1516,123615100178949695544115210),(1517,927843788289867823),(1518,15772278971),(1519,1126002722589614234),(1520,8670811983992216232071),(1521,1094478076094898346),(1524,106115489947808),(1525,1117019166324777079),(1526,1062978719843836074),(1527,1966209),(1528,792729753094332555),(1529,1103498469489172659),(1530,1126002723126632587),(1532,132502896591014),(1534,102816686727315),(1535,6936818046012461760659),(1536,75564763636960839488323731),(1537,1126029114626941098),(1538,1085494516071653546),(1539,1040432681274720431),(1540,114363102478478),(1541,1053944575707963435),(1542,136905439903928),(1544,9150679559528766914738),(1545,14966014030),(1546,10469466139),(1547,10469466126),(1548,9187564043226314096814),(1549,481918149437243418),(1550,481935743771074619),(1551,4243215040154167599151),(1552,69520392784293677801554054),(1553,74054823978158554413744268),(1554,534848131166699065170480726152),(1555,8855491099955487432747),(1556,106115489833105),(1557,8633913996085943459883),(1560,657601420891480078),(1562,1085463728873414795),(1563,26391433527313),(1564,3154329617),(1565,50031738871825),(1566,481920898216353809),(1567,12483297398),(1569,16645005529),(1570,576496490458308633),(1571,106662896787594),(1572,43433930907686),(1573,3154296849),(1574,137455598461123),(1575,1035898291227664474),(1576,136351925075995),(1577,130307631538351),(1578,1067467471634702478),(1579,6936696433977169379421),(1580,123617277192009961460531234),(1581,15053106169082238533698),(1582,837770698042949747),(1584,111606604980283),(1585,101712409403439),(1586,842269899086766219),(1587,932341891634380939),(1588,16107126902),(1589,122059751022787),(1590,43433863757862),(1592,1089997562251788409),(1593,1121528813869990059),(1594,896322988273688714),(1595,563016478237351991),(1596,96768768655375),(1597,14942159963120948363279),(1598,4722902446963457187863),(1599,15704522870),(1600,35738154885145),(1601,68723436568605),(1602,43434400489489),(1603,4612231019409349025851),(1605,62126769504304),(1606,70376663900219),(1607,563012080190840879),(1608,101713214709819),(1609,136351656673399),(1610,69822218379274472909185083),(1611,38690238463192242145730620),(1612,10134183995),(1613,115462009700441),(1614,50033081147439),(1615,16241868923),(1616,1116994972370542650),(1617,9150512885655724359772),(1618,16643981405),(1620,16643981400),(1621,100063947456566),(1622,1116994974384078906),(1624,1126002722589614219),(1625,75565981140086300442050708),(1626,122608097312922),(1627,130307094700186),(1628,14899937475),(1629,932341891634348167),(1630,576496490458243089),(1632,9664438288),(1633,9224466540772346929322),(1634,927827290380312637),(1638,1080949678650548271),(1640,136905372786877),(1641,10470031440),(1642,1121528812595069073),(1643,1982587),(1645,113262180294678),(1647,932341341542989959),(1649,7600896296623737937968),(1650,9187527987483609186358),(1651,128102769434758),(1652,1004408832326566042),(1653,122608029384762),(1655,1103503417291497651),(1656,1117005967487271040),(1658,102816082436238),(1659,1049465170840576134),(1660,6862751807501821812753),(1662,134702188167317),(1663,16242262139),(1664,1080977169931305048),(1665,1080977169931305052),(1666,72544035498877165318660155),(1667,136349643407449),(1668,1035941176207433806),(1669,936828445408493674),(1670,113259361722394),(1671,1080949679992610877),(1672,864776896469532686),(1673,481935193209880623),(1674,7600923335264804798511),(1675,927847086824095791),(1676,85772310036623),(1677,8965959893569615552647),(1678,5301985306),(1679,10402521135),(1680,702631914976534576),(1682,869298093920854161),(1683,128655343747190),(1685,102260823253050),(1687,73753441132041179489550482),(1688,563012083009323025),(1690,68727060783183),(1691,927847088837361711),(1692,16241393782),(1693,4362567728),(1694,15571148995),(1695,4362534960),(1696,9187523502581048852632),(1697,8117436688325892325524),(1698,1058470172212813978),(1699,6309507128873169551496),(1701,131955220496465),(1702,8228090117976245878932),(1703,1126033510593151158),(1704,12483518599),(1705,1080925487582634032),(1706,837769592356388891),(1707,1116998272918962240),(1708,72543149798428957554991151),(1710,122407096840666035288981519),(1711,122608097140875),(1712,1085481871218172070),(1713,67405215344333396605190222),(1714,4390680909651254837295),(1716,132506721984696),(1718,106114617417881),(1720,1117019165250478158),(1721,126451958341722),(1726,72544182757557988460453947),(1727,126456051982426),(1730,100063880601703),(1732,8855365002466603425834),(1734,594281948618051563158051192910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577775 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc0658bb11551 0x124c24780050dc2 0x182c20684e509ce 0xbec024867103fa) (w 0x1cb408b868b03ee 0x129601f84010166 0x56c4d7812117bd 0x51c62a876702d6)) (q (w 0xb3c08b868b0392 0x1b8403b80cb05f6 0x5c2bf86710166 0x123c00284a50092) (w 0x103427284e70926 0xbec0fb81fd0c16 0x1cb405980490ce2 0x1af2206c03f0802))) (q (q (w 0x39c313801704fe 0x45c345872d081a 0xfc20080cb0092 0xfe429984c2881b) (w 0x19c40738627002e 0x123e20080cb0092 0x1c2c37784310479 0x1394065857b0992)) (q (w 0x189c00b80b30dc2 0x7dc43d87170816 0x10342008049091e 0x177201fc719007e) (w 0x10040738627002e 0x2ce024867100ee 0xfc1c782050e31 0x1324598403f8af2)))) (q (q (q (w 0x8f62218a1a840b 0x1c4406587dd0802 0x1132206c03f0c16 0x15ec2bc848f96f2) (w 0x10340658206894b 0x81e17d803f0e22 0x167c2e2842d0891 0x1c2c25e8718881b)) (q (w 0x9d431380170cde 0x195436586f9081a 0xfc38882fb0af2 0x684230440d8092) (w 0x1bbc20684d308c3 0x97c0c782290b86 0x1954133823b04c6 0x19c439b80cb0af2))) (q (q (w 0xe741c782070092 0x1dfc1ca86e10736 0x1a2c01f871108ce 0x19c417d874d022e) (w 0x81e01f87110092 0x81c35182bb0e31 0xbec2bc8a2905f6 0x124338803f0e22)) (q (w 0x189c13b87fe840f 0x8f422e88a30e6a 0x1b841df84430632 0x14ac226838f072a) (w 0xbec2bc86cd040e 0xfc38887370196 0x2ca103c0490ce2 0xfc3888737072a))))) (q (q (q (q (w 0x2ce10380490ce2 0x1004059823d0dc1 0x189a059c0cb040e 0xc4446a827f01ce) (w 0x45c345840107fa 0xfc38887370196 0x110c39680490ce2 0x318c46a42078166)) (q (w 0x19c417d83fd0622 0xfc38880cb0092 0x9de05984430e5a 0x171401780d101f9) (w 0xf1c2d0877f073a 0x5ec01e859f02f2 0x99c138827504c6 0x195436586f905b2))) (q (q (w 0xbec08b868b0af2 0x1bc03983590196 0x1cdc10386270fba 0x124338803f0e22) (w 0x1cb43668277137a 0xb62017c0b300ce 0xfc3888737051e 0xbec02486710196)) (q (w 0xbc2bc81170d16 0xff418888d4805f 0x110c017841704fe 0xfc06581170d16) (w 0x125a017c0b30e5a 0x9fc1fe85490666 0x113201ec017082e 0x19c439b857901ce)))) (q (q (q (w 0x1c4401786e1072a 0x2cc396803d0c4e 0x1a2c02480cb007e 0x4c40af402f822e) (w 0xfe5a0857c807b 0x2e7204ec09d02a1 0x43405840b38012 0x1dc1be40cb8292)) (q (w 0x39e1618a2881a3 0x20a207ec35f1695 0x1e467a410d8112 0x337c041800e822f) (w 0x15fc1148c0082bf 0x9de52a838c840f 0xde2147c39906f5 0x20a415442fb95ca))) (q (q (w 0xd660e581ee8667 0x113c332439b8556 0xe661cc8378873b 0x9da1e3c18b08f9) (w 0xe3c0bf440d8056 0x133e3bd85688987 0x15a61068a89148d 0x2e22cec34b00a5)) (q (w 0x123469e45a183ea 0x9be50c826e8b8b 0x17aa1ccc3990bf1 0x15f22eec00b001a) (w 0x178c34c45ef90c2 0x218422545e38a22 0xac00183548c17 0xd7c046435593aa)))))) (q (q (q (q (q (w 0x15642be44b18962 0x19061068adc8c4f 0x1b92050c1bb0141 0x161437246559196) (w 0x8240f9466f8dbe 0x12ec3d9877c8ce3 0x1a8e2bf8cc28d17 0x2c22c2c5850af9)) (q (w 0xea427240338066 0x1af62b1884e8d6f 0x159439280a10171 0x2cca050c2cf10c2) (w 0xc405746cb89be 0x1e742ea403180fa 0x3436486bf0d86 0x1b863db894c815f))) (q (q (w 0x2f4a377c39f0895 0x190237cc1ad058a 0x153c2c2470399a2 0x74c0e785e48a9f) (w 0x8ce06682328b0b 0xe2a2f2c18d19bd 0x1e2443041e983d2 0x1c5e22b84068e17)) (q (w 0x1c2238cc0df02b9 0x2e0412f472596fa 0xb1435a8715053e 0x15f239bc2c90c7e) (w 0x215c468876795da 0xb140e288610e6e 0x2cac19347378316 0x6b4154821f04aa)))) (q (q (q (w 0x1b2450a86bd0aca 0xc9e39b818b0312 0x1dc6430827d0fc5 0x4ce09981350b8d) (w 0x2ffc2b287710e49 0x62c3888701174a 0x1c9639b81ad17c6 0x7c4104891d0d69)) (q (w 0x6b45f18aed0e22 0x1c942e380470316 0x62419387370e2a 0x1ad2392c263064f) (w 0x7bc0fb820905b2 0xc9c0dc872504ce 0x1be239bc7250ee2 0x1f8c18947718afe))) (q (q (w 0xc9c47b86c90ee2 0x1d9c55587c68ee3 0x1c44384845d0aaa 0x6b43b8886110aa) (w 0xc9c39b82290b8e 0x2f8405086088aab 0x1ad439282670aaa 0x1b2411485c70ee2)) (q (w 0xc9c1328737064e 0x4cc0238ba68143 0x22f41ac82f10552 0x6b4050825704b2) (w 0x3cc07a85c68267 0x229c0fa42f18142 0xbc405080db0372 0x1b7c45b8608864f))))) (q (q (q (q (w 0xbc406d808300f2 0x1f5417843598142 0x17ba1acc1cb06b2 0x2f8c1558aed0a96) (w 0x96c17881b906b2 0x2f14193818b0142 0x4c435040a18266 0x15ec3fb41338dda)) (q (w 0x6b416289b085e3 0xc9e2bf8bc50412 0x12e21acc523005d 0x27aa2aac34f037a) (w 0x32844bd46098186 0x1c960648d188e23 0x46239bc74d0dd9 0x3f204ac11b012a))) (q (q (w 0x206404540fd8096 0x29404e47679376 0x29600b83fc813b 0x22c5e3890f132d) (w 0x25145e28a9f042a 0x22e12b822b122a 0x26541f684c1132d 0x2a7c10a8087008e)) (q (w 0x96c1158945178a 0x22e04582570042 0x2662260c3590af9 0xcf4139477180ce) (w 0x8ac6068497060a 0x179c430895e84e7 0x110c56087d2867b 0x1dfe11480db0f9e)))) (q (q (q (w 0x1dfc58a86710679 0x15fc3e685c106b2 0x8ac2e185b904b6 0x1dc4114800f05ea) (w 0x170e2c386d4867b 0x1f3c2f7877f82ae 0x7d23cec229001e 0x96c3ce8581054a)) (q (w 0x1a4a152c33d0ee2 0x335c15283590f9a 0x8a4007822b04b6 0x6e45fc42a581ea) (w 0x1a4e2b28ac8867b 0x1ac438387fb0c75 0x21842f78359005e 0x116c3498cff176a))) (q (q (w 0x2edc65885450a1e 0x95c11582e50366 0xb0c65e479d854a 0x1ac4383863b0c0a) (w 0x86426087ab90c2 0xea405544c190c2 0x2d5402b803900f6 0x17bc1ac87ab01e2)) (q (w 0xc2a28bc70982 0x1a4c67f84930016 0x2e422d8c0d0366 0xcf411582e5176a) (w 0x15fc12d82a504ae 0xd2c55e42e58f3a 0x75c26f85cf02ba 0x174266843f19aa))))))) (q (q (q (q (q (q (w 0x36c17289bd060e 0x2e460681b30016 0x1e745b182a5067a 0xb9612d82570456) (w 0x574033859d1579 0x15144de830719aa 0x2fca260c00b01b6 0x13042ceccef1846)) (q (w 0xa9c5b182e500b6 0x8ac0d980b90f3a 0x96c1528257067a 0x6e412d81f4854f) (w 0x2e4172c771054a 0x1e7647c85448983 0x2fbc12b842b19de 0xf6c06b47b9854e))) (q (q (w 0x5342a2810907b7 0x1676114859d029e 0x1b923e7c3f508f9 0x143c5868ccd1b1a) (w 0x33fc23e83ed0a8a 0x16c2ce47d588ba 0x1ee413987d5026a 0xa9c152825b0456)) (q (w 0x5522cec4c104ae 0x2eb41718147157a 0x36c46380170ba2 0x12dc58e856503b2) (w 0xabc0908047009e 0x30342ce8565037e 0x95c15280030456 0x39c35541558982)))) (q (q (q (w 0x39e36f86370dca 0x167638a81ff0d75 0xf1642383c50a89 0x18fe31f88b30dd9) (w 0x36c31f8a291a2d 0x13040aa8bef056a 0x2f7c0aa82c5054e 0x55414e829f0542)) (q (w 0x1b7c51486aa82ab 0x18fe19c87508983 0x2a44419834f08b9 0xa9c11582730ea3) (w 0x96c152808b02aa 0x1cf4484408b84ae 0x21841ac87070dd2 0x96c03d857d1522))) (q (q (w 0x11740458861054a 0x554463822b19fe 0x7fc5df4273854e 0x2bb419f86b10e0e) (w 0x21842be886106b2 0x2e412b8c0d08fe 0x231c1158cff0116 0x9cc3a882a705ca)) (q (w 0x8ac0aa82a504b6 0x2032045c1550886 0x5562bf81bf103a 0x15e0018057014d) (w 0x2782139c86101d9 0xc9c54f82a597de 0x2d0419389e0854f 0x2fb2153c2a704fa))))) (q (q (q (q (w 0x2d040ab42e58376 0x15fc526801a864f 0x223422186e2867f 0x1e5c0b2860d0262) (w 0x1e5e15386a50de2 0x2ec1e484ed0471 0x10c42a988850ae6 0x190c11f8727057e)) (q (w 0x2d0438d86f10f2e 0x1db205dc2a70d4a 0x20a42fb80890ec2 0xba4171816703a6) (w 0x33ac13d85e90886 0xa9c104857f1942 0x9540d888dc8473 0x15fc33881f10316))) (q (q (w 0x8e422443c98412 0x2e45a086a70862 0xf246384239854e 0x20a433882e30316) (w 0xa9c0bb80bb1682 0x2e411c8a030412 0x2c8413d856c8473 0x14740248c4d1ae6)) (q (w 0x2ec61f82090afe 0x2bc21e4c2a71682 0x1722276c38f09ca 0x1f345918267004a) (w 0x296458645538316 0x8245ab85530112 0x1bb22a9c18b0ce2 0x1bcc34c84e51576)))) (q (q (q (w 0x19c46298553070a 0x824591827b15f2 0x53a2a9c18b0f9a 0x146a883fb07b6) (w 0x2aac01282650a06 0x29642218089163e 0x154c28e8049161a 0x2c8c0e281c704f6)) (q (w 0x1f343388b5703de 0x12621582090316 0xf240248d73187d 0xa9c05d82391682) (w 0xe5438a404983b2 0x19c2f840bb8dca 0x20a4033858b1052 0x8e460b86308473))) (q (q (w 0x26a44e7882900ce 0x12410482a704fa 0x1a9c3df86988093 0x87c5b742398d42) (w 0x335428b8bae84cb 0xb2c66881690f96 0x5c10b82e30daa 0x2e40ab870b0b0e)) (q (w 0x2fbc13e82a70092 0xc9c02480b902ae 0x1aca13dc0490172 0x13442ce81ff097a) (w 0x2e9a193c86109ae 0x2e21e4c79917ea 0x34d433f43db8416 0x2e8c20c828289a3)))))) (q (q (q (q (q (w 0x106666a8517127a 0x1ac05c8cf50be9 0x11822a9c06700ee 0x14e41ef432b8656) (w 0x11865ba86e487bf 0x2cac27a80490b01 0x9f412f8b89150e 0x15c45cc458b8626)) (q (w 0x129c3be82651686 0x2cac3728637056a 0x273c45082e30cd2 0x1a5c189827d0412) (w 0x144606d851084cb 0x20c28880f30f0d 0xb8c58f89cf1052 0x994104831304fa))) (q (q (w 0xbd41c642658b16 0xd7c1c5451185e6 0x1dfc53d4571871a 0x2fbc13289e08b17) (w 0xb8c082876484cb 0x1f8448a82170e16 0x9f45a18263018a 0x16765a082650b02)) (q (w 0x26a22e4c21705d1 0x245408282170eca 0xc4c2c080c50fc2 0x9f45a182630b92) (w 0x416132859d0626 0x2e5c25383a106a9 0x74c4ea856b09ca 0x9f44d48d6919a2)))) (q (q (q (w 0x2d041894355842e 0x99408283550b3b 0x41431c8156820b 0x19c53441058172) (w 0x273c41483558c6e 0xc4c13e89a90dae 0x99408282110c72 0x172613e859c8627)) (q (w 0x343c08a690ba9 0x326436145f18836 0x13d440c825f0d2a 0x17c448a85670a2e) (w 0xca41d08381164a 0x19c041808509ca 0x273c0e2882903a6 0x22843d8859d0b02))) (q (q (w 0xc4c10885c905d2 0x41613d8265020a 0x9f4132cbc50549 0xc4e08282a70b3a) (w 0x412194c08b04c5 0xa9c2ce8313176a 0x2a5c59f4105820a 0x3cc1ff42a79032)) (q (w 0x346a189c3190786 0x71442b43818046 0xca412e45c98d7a 0xca62c187c084bb) (w 0x21822c1c1ff184d 0x159451e45f184f6 0x1c2e2b28b148d7b 0x2bfa349c1b50d25))))) (q (q (q (q (w 0x2c0594765800a 0x16462c886ee8167 0x24e2377ccb914e1 0x158c56f476d8ac6) (w 0x16162c282e48efb 0x236a381c5c50e05 0x161c2b9477f9972 0x1e5e221889e8ae7)) (q (w 0x10ca228c41708a1 0x149c2224433819a 0x10662e28418888b 0x2bca194c0030651) (w 0x164c13547b98cde 0x39e33780e684d7 0xf7a130c2611129 0x165464b43df8a7e))) (q (q (w 0x130633784c08b27 0x12d22c7c58f0af9 0x12c59284e308e2 0x6c40f784c9148e) (w 0x3142194595841a 0x19be1058aa28867 0x15aa130c31904c1 0x1dc05c456b84fa)) (q (w 0x1b0c2ad86c68f7f 0x47e0b6811e8ab7 0x9da3e0c74714d9 0x5846a347d580ce) (w 0x1f8e27b83f68fb7 0x1bc22cec27b0b39 0x1c6c321870d1282 0x18344a786f08fe3)))) (q (q (q (w 0x233405c46438c86 0xb9a3fbc06700ee 0x315a3fdc2091052 0x108e21484230242) (w 0x29423ffc47f157d 0x2a1c3e68a7b172e 0x167413e818b180e 0xa941048b1e9003)) (q (w 0x200e2ce827d04c6 0x7b62ce81ed1351 0x267404481650ba9 0xe5410482e903da) (w 0x31440187830b8e 0x4141b98b4304c6 0x7b6152859d04fa 0x13d412f80af0519))) (q (q (w 0xdcc2c08b2b139e 0x7b45948189020a 0xa94024880104fa 0x2d345c440498b3a) (w 0x4141b9825f1502 0x124001859d04fa 0x55c05c8999015f 0x7b6082806b17de)) (q (w 0x180439480db015d 0x2fbc0ab80b903da 0x9f4132827b0472 0x1e43ca40af8b3a) (w 0x2fbc4f080af0092 0xa9410488a08093 0x126024859d04fa 0x1672057c1f71891)))))))) (q (q (q (q (q (q (q (w 0x15aa0f6c049176a 0x26a402484a719a2 0x201c38742658b3a 0x9ec353807704ca) (w 0xa3608281d903da 0x55a152c077100d 0x5ec14681578b0e 0x2be082817b015e)) (q (w 0x162c1a68ab1186d 0x116c26d80f5137a 0x86c5d185430c1e 0x9943f0824d03ee) (w 0x76413d8581094e 0x2d0c13e8263018a 0x7b40ab86d5015e 0x122126c59d0092))) (q (q (w 0xad43cf4265842e 0x93438782651352 0x87c0f681570d4e 0x2be2ce80af1686) (w 0x25c1da845102d1 0x20a40e984e50132 0x1ec40828373139e 0x2bc05c821105d2)) (q (w 0x126024859d04fa 0x1a5404bc79f0d8d 0x2be05c88df043e 0x48414b8cbd0bed) (w 0x87c430816f0292 0x124139801711be 0xc2449381058172 0x1f0c06b80af1376)))) (q (q (q (w 0x145c2c08ac9002e 0x71415a87e1165e 0x74c0e584e503a2 0x237c3e5822d059a) (w 0x1412057c04919a2 0x7b62bf815787c6 0x114c592840f0e85 0x11c02b41ed83da)) (q (w 0x1aec2f686ac849b 0x1c3c51f860684cb 0x283c34c427b8f3e 0x335213dc27b0d4e) (w 0x129c132827b081e 0x87c0e282b503da 0x2e40e981cb09ca 0x12466888df0f96))) (q (q (w 0x124c05785450802 0x1a5425a8096815f 0x2e405782f905ea 0x237c10f81c5056a) (w 0x111a04bc1d319a2 0x218458683c51936 0x25e402482290116 0x334412e865b0592)) (q (w 0x72c272838f012e 0x138c66888df03a6 0x55a045c1d30396 0x33443a18b2508a6) (w 0x16042718539038a 0x25e0e981cb09ca 0xed4284807913cd 0xf741c28097079e))))) (q (q (q (q (w 0x138c29c84e50b02 0x2a0204bc1d30396 0x7140f7818919a2 0x20c3e840af8396) (w 0x96c1168501015e 0x15fc2b0845307be 0x6242718cd1012e 0x22c0e28a4703de)) (q (w 0x206204bc1cb03a6 0x2be27283851972 0x55e00689bb0111 0x15fc0f6c25b0a19) (w 0xbdc2298cb907f6 0x55c00782f5164a 0x6242a285170ed6 0x7b60f683fa82af))) (q (q (w 0x15fc0f683f116a1 0x1604279877e83db 0x1654229854503da 0x145c3b580af02ae) (w 0x261c66880970a8a 0x71452381ef0312 0x72c0e9808b09ca 0x16e45048868812f)) (q (w 0x158c103825f17ea 0x62404b88910456 0x22c0e581c503de 0x25e0b78a668117) (w 0x1b5a057c0fd1649 0x1d64036c6eb00da 0x229428440fd957a 0x7b668886ac82af)))) (q (q (q (w 0x81e40f8c0303e1 0xf0c4cd800f037a 0x15fc1ee885b08ae 0x9ee2bf8b2684cb) (w 0x161438b871d15c5 0x9ec2bf8bc30362 0x2e2c25b427b88ae 0x6c42ca820d09ca)) (q (w 0xb241aa427d8992 0x1afc0d68add03e2 0x15fc13e428d841a 0x6c438b42978886) (w 0x131c258890485d3 0x132404643559572 0xc1c221857f079f 0x33143888d0e888f))) (q (q (w 0x16d455e82d7182e 0x1241398879028e 0x53c11880170172 0x207c40e815504f6) (w 0xd4c0e781d30012 0x23cc39983af03aa 0x24d4182833f088e 0x14141f089fb1682)) (q (w 0x110c2bf808d077a 0x147c3d5427b860e 0xe40a3857d0e4e 0x8c400b80b90092) (w 0x5540f8814f02ee 0x101c001881f103a 0x7540e781d30392 0x2d0410f833f075e)))))) (q (q (q (q (q (w 0xef428283e113f6 0x10cc1838443011a 0x28dc182893504f6 0x384340427b8afe) (w 0x132413d43af8c3e 0x15fc1838443011a 0x9401588bc84f7 0x16aa223c0ef07f6)) (q (w 0xe3c47444b5832e 0x109a26dc44b1356 0x15fc13d866313f6 0x15ae2188c1c89eb) (w 0x162e28f8d730e0e 0x1bc438d843109b5 0x35c424584890b16 0x198c5a0857d1682))) (q (q (w 0x940158a508917 0x5c07883fb0642 0x110c27a822b0916 0x24d44fd8a37060a) (w 0x122e13d857f077a 0x3c5ab820d12a1 0x27ec1808b9f0316 0x122c00b899b0afe)) (q (w 0x224142809489b7 0x324c2be409594a2 0xa144b68592850b 0x5845868727024e) (w 0x2b9c08d8119006e 0x29f400480c5012a 0x110c00b899b09b6 0x24d410f8a37060a)))) (q (q (q (w 0x14141f089fb1682 0x9ec331857f077a 0x10c464940958916 0x53a093c03f129a) (w 0xad456284db80be 0x1ebc6498b7b16fe 0x27f43318127007e 0x29f456881270ada)) (q (w 0x27ec5a0833f0886 0xef428283e10a1e 0x25413d86630afe 0x4e4021815089eb) (w 0x110c6784139827a 0x15fc04a89fb1682 0x2e403b8afa8b17 0x9cc5bf86368b2b))) (q (q (w 0x167622180b90b2a 0x13f60c587cf09f9 0x16762ca859d0dc9 0x1a9a2d5c6630886) (w 0x1b94363c6f3193a 0x2dec15a84da8e23 0x14bc1ad86f089b7 0x48426d435b8576)) (q (w 0x16ac1ad8ab502b6 0x1c441398663067e 0x13f42be84430172 0x143c4fd8b410b16) (w 0x198c1de850507c2 0x13d404a848b04f6 0x2b5c34c435b8afe 0x9cc38884310c3e))))) (q (q (q (q (w 0x136c27e80b889b7 0x25427a835b194a 0x122c2bf89fb0886 0x139c5c18670812b) (w 0x1241da80891356 0xa1c171435b8412 0x13d602481f1038a 0x13d40338a5915f5)) (q (w 0x2d04221820906b6 0xa1415a857286b7 0x6444a8821705c6 0x2d04093835b050e) (w 0x198c282850f13f6 0x24002848b04f6 0x12453e80c507f6 0x28dc1de8935012a))) (q (q (w 0x19c57d435b8afe 0x13f60b387fb09eb 0x15f44a687b70f21 0x7c423981c909c6) (w 0x2d0427e80890ce2 0x5c10480490cc6 0xfec1ad80171ada 0x29f40028009018a)) (q (w 0x28dc22180950092 0x15fc1de893513f6 0x1eba04ac48b04f6 0x1db41048ac50586) (w 0x324c43282b515b6 0x8ac331857f007e 0x266c3fa875f0372 0x143c4fd8b410602)))) (q (q (q (w 0x9ec33183bd0a0a 0x24d404a822b0916 0x164c30c403f8afe 0x14d21adc62b0c52) (w 0x102e43a840b0f5e 0x102c38d8b7b0d71 0x2164205c26f06b6 0x15fc15a829d053e)) (q (w 0xa7e1158663024e 0xa1c4d68a9f0935 0x347c662449b802e 0x357c0d98d15055e) (w 0x9c1fd44fd8afe 0x102a29ac31f08fa 0x49c2b6829f09fa 0x1d7c1158b410cc6))) (q (q (w 0x5c05c849b0a6a 0x122c04a822b007e 0x27ec282850f04f6 0xc041de8a37126a) (w 0xfe221857f060a 0x19c1ad88751a21 0x30d452382b50c86 0x1be43318641051a)) (q (w 0x357c586856d1356 0x11f4545888904ca 0x146c5a0875f07de 0x110c2bf8c4d1156) (w 0x256115822f007e 0xfea093c57f11ad 0x34f41ee82658a72 0x9ee2bf82f705e6))))))) (q (q (q (q (q (q (w 0x1512132c2650a09 0xa3613283e309f6 0x11dc54586f90506 0x8ac07b827b0afe) (w 0x934686429f845e 0xe3c230424d8242 0x87468e80a90dba 0x484392824d03ee)) (q (w 0x2e45e681b3055e 0x269426040a982d6 0x2f3458680a9056a 0x2b1c4a240a98172) (w 0x14ec17f80a9058a 0x2a62bf848d08e6 0x2a44d686f91a81 0xa7c1f483ef0a0a))) (q (q (w 0xc246af812700ba 0x261401c827b0ebe 0x110c2bf80f7012a 0x256117822b007e) (w 0x45c054c0371849 0x1d7c1fa8d5f19fa 0x5c69e8477139a 0x47a093c417130a)) (q (w 0x357c08b8cfd006e 0x171a01bc017178a 0x179c3e987831236 0x49c23f853b006e) (w 0x261411784430a0a 0x5c3818585082e 0x2a201bc57f012a 0x1be46af8117122e)))) (q (q (q (w 0xdc17b83f10ebe 0xfc2bf8985082e 0x22aa01bc095002e 0x245c0b68ae71676) (w 0x357c17f81170df2 0x5c01f857f0016 0x2a4626875e8153 0xde01b80950afe)) (q (w 0x92c3c882670519 0x87c221857f04a6 0x17c164814e812b 0x38408080948153) (w 0x11f40bd84770456 0x4841648cb2812b 0x154c534815b0c5e 0x15fc04a867f0d02))) (q (q (w 0x256115833f0886 0xb240e389b315b1 0x47c4d9814e823f 0x29a4308411f8592) (w 0x187c30e8077023e 0xfc06b833f012a 0xc7c23e8027045e 0xdc4cd80170172)) (q (w 0x24ca01bc4430456 0x2563318cb50242 0x254379891b0dd9 0x2014212409588fe) (w 0x32d409080950dd6 0x2c2c37240958cc6 0x123404a811f8dae 0xfbc23b8cb50242))))) (q (q (q (q (w 0x110c2bf850d0772 0x6d438b40958cc6 0x146c04a857f103a 0x15fc01b8507196a) (w 0xdc201bc03f0886 0x256410581cf0766 0x4f454581af0086 0x183a04acd51119e)) (q (w 0x49e2fb85f91262 0x1aaa10ec90b023d 0x22d4125c6971262 0x2bc4093821d0c7a) (w 0x1e540f881f70416 0x8760bb83450096 0x93636b81310d2d 0x2bc431e8acf0265))) (q (q (w 0xecc1b884bb02b6 0x874029806700f2 0x11fc001805d1516 0x347408f405d88ee) (w 0xebc0ae421d82ee 0x4c4218802884a7 0x87431e807704a6 0x222402e800e8053)) (q (w 0x97c04a83b91336 0xc241f885070a76 0x11dc246803f130a 0xbdc1e183ef08fa) (w 0xcfc01b857f0a1a 0xa4126405d8886 0x17400b80b9043a 0x141c29d825f0772)))) (q (q (q (w 0x14341f7847707e2 0xa622180370afe 0x34dc0a3882b1671 0x2e41718aab003a) (w 0x70c0e2800f002e 0xd7c1a681a30362 0x14ec01487330d46 0xfc4c283090a0e)) (q (w 0xfbc23e8477091a 0x15fc28682f70786 0x24ca014c443006e 0xa4571405d8262) (w 0x2ac5ed40298afe 0x74c0e78b1d029e 0x207c0db80450f66 0x5ba04ac733103a))) (q (q (w 0x53c0a880470156 0x33145868592843b 0x1c4410e85950e4e 0x110c0e781d5163a) (w 0x2e41398017067e 0x164a10ec7c30092 0x165439386e5198a 0x2e41398443161a)) (q (w 0x338a13dc7c30092 0x75c38881f71a3a 0x8740a78121009a 0x2e4139833f0886) (w 0x87613d805b0092 0xa363768c9d0d41 0x13944dd80fd0bed 0xb5c0ff81fd051a)))))) (q (q (q (q (q (w 0x1b8c43a861c81fb 0xad40e581d301fa 0xf8c2a285f1043a 0x35c5d6809504e6) (w 0x63c12a800f007e 0x5c5a680b905ee 0x8c4024847d0316 0x87c1f784770786)) (q (w 0x110c19f80370052 0xfd413140958afe 0x3f623c847d0a76 0x8761f484730a91) (w 0x874132c26508ed 0x141407e825b04aa 0xa401f851b0afe 0x3f62bf80950a0a))) (q (q (w 0x99214fcca11585 0xb2c27a42658afe 0x24c0eb434d9052 0x1a82049c08903d6) (w 0x1a64353869f17ae 0xa6a0ebc177052a 0x53c5868881182a 0x24c0f881a3038e)) (q (w 0x24e2218177067e 0x7540f8814f09e9 0xd3417380930392 0x64419f82830412) (w 0x22040c286328127 0x4320c2cbef161a 0x194533814f02c2 0x110c04989cd030a)))) (q (q (q (w 0x1f641338191067e 0x644239821d05d2 0x7b2049c3e90886 0x5240eb88c10f92) (w 0x2640d181c517d2 0x18c105837103de 0x2cb452880670112 0x4362218357067e)) (q (w 0x1dc36e8a7f0dc9 0x2c344408c1515f6 0x168c26041918886 0xad40e58141071e) (w 0x5246a1814f02de 0x23c01c819100ca 0x110c08680170172 0x51c6c4410d867e))) (q (q (w 0x2e404782e30072 0x68c0e181c5002e 0x1ccc38b82e90c7e 0x11e4246853b021a) (w 0xc24132830b0126 0x30406288ab130a 0x29f4002800915a2 0x25428280fd1a9e)) (q (w 0x15fc01b8029043e 0x13a2014c03f0886 0x341435040378886 0x149c39d40938dda) (w 0x3f60d885ae812b 0x4362bf81c31805 0x10c40a0c9d90d4d 0x64668486d6828f))))) (q (q (q (q (w 0x1812086c10d01f9 0x10cc28641d792fa 0xa408641ed8786 0x87643b8036821b) (w 0x87403b84a316c9 0xa4221821d8126 0xd1405c801717de 0x9962bf81b51346)) (q (w 0x12e40aa83450439 0x5c05c8265080e 0x15fc2218029021a 0x6d4203410d97de) (w 0x224c6c4415582aa 0x12c4046816b0606 0x71c0e4813d029e 0x68c0e181c5036e))) (q (q (w 0x35c02480b9067e 0x15fc5cf8155002e 0x236221803f021a 0x56c099887d0499) (w 0x53c0b580a7157a 0x207c02284bb03a6 0x12cc6018003103a 0x55404684070972)) (q (w 0x5c05c80d704e6 0x2e7c01f833f0886 0x23608680490afe 0x2340d88207080d) (w 0x186a046c4430afe 0x4363c987d30202 0x5561e1822f0a19 0xf3a0dbc379006d)))) (q (q (q (w 0x110c2bf808d06aa 0x2ad46ac86e4811b 0x1ef4434420780ee 0x81c3a68836843b) (w 0x124221826584e6 0x2d5c63a81f2852b 0xfec17982950172 0xfc28288ab0a7a)) (q (w 0x99c10e857f173e 0x25c57d429584c6 0x3c09e806700fa 0x12419f8b5703e6) (w 0x25c13280b8812f 0xfc221827f01ae 0x99c024857f173e 0x87414a82f704c6))) (q (q (w 0x9961a18748812f 0x71c00c829b8766 0x2e1c1ab800f00fa 0x5c5ab81f303de) (w 0xfbc04b8289092a 0x110c14a82f707c6 0x234014803f067e 0x98c2bf8b9f0092)) (q (w 0x1f7c5c38016812f 0x53c57d42958512 0x19c0e281c705d3 0x2d5c0f981ef027a) (w 0x2af45338afa86ab 0x12419f844302de 0xf7429e83fa86b7 0x4e21e7c2f705e6))))))))) (q (q (q (q (q (q (q (q (w 0x2af457d8a671022 0x9cc1e78cd502de 0x9fc06b83550172 0xcfc2218097052a) (w 0x2e7c2f88029007e 0x99c10e80490afe 0x54457d409784c6 0x2e416c8272852b)) (q (w 0xa521aac0490be2 0x7d4105806702de 0x12419f80d706aa 0x70c0e581cd03ee) (w 0xd56023813c852b 0x2bec0a68107029d 0x5c0fa806706aa 0x7340e581c3052a))) (q (q (w 0xcfc1318267012e 0x8742bf8b9f007e 0x7d466d80b8812f 0x53c09e804d06aa) (w 0x5bc09e8a66809b 0x2a9214ac05f00b6 0xce40828a7b114e 0x71424b81ef05fa)) (q (w 0x13415a808b0396 0xa419f8443052a 0x874024808d0cc6 0x2eb45cf80d701b6) (w 0xfac28682570a92 0x15fc01f83f11156 0x178c04b80f501e2 0x13610e809701b6)))) (q (q (q (w 0x15fc12d83f10a19 0x7dc16c86328117 0x6bc52381f11102 0x16740248189001e) (w 0x97c17b850f04ce 0x198c221850d0a0e 0x22c2bf8b9f0be2 0x19c0248b0d009a)) (q (w 0x328a04bc08d15f6 0x151413d81890cde 0x17c422183e3169a 0x19c024816b161a) (w 0x41612a821f15f6 0x22040fb8d210c65 0x1e1a10eca4703e2 0x1e043e985e7086a))) (q (q (w 0x8740d785d50f06 0x81a10ec0490312 0x9cc55e86bf19aa 0x22ac10e80b90b2a) (w 0x2bec0338097020a 0x17c4046803f0886 0x2c34026857f173e 0x13ec05f40978092)) (q (w 0x247c20b87790682 0x110c28d827f08a2 0x6240458029007e 0x2fc205fc04d002e) (w 0x46c0b6809f035e 0x3c12a83e30232 0x2fc1ee85070a0a 0x36404b80170312))))) (q (q (q (q (w 0x15fc5cf8049007e 0x340a04bc04d0116 0xcd4376409f8416 0x1bca05fc4310dd2) (w 0x201405f86e50282 0x2bc4093809f194a 0x7c40fb820b148e 0x248c3ac8488813f)) (q (w 0x2fc62786f0817f 0x1bac3ac869e817f 0x27c03380bf01b3 0x3c12a879b035e) (w 0xa422183dd0a0e 0x2e7c2f8808d0cc6 0x5c0c480490afe 0x33dc1fd409f809a))) (q (q (w 0x247c20b877909f6 0x62404f851b04fe 0xa401f8443002e 0x20a2045c04d0116) (w 0x27e0a88a6706aa 0x7c40a781af0279 0x1d643c340bf9052 0x19c03c81058f02)) (q (w 0xa5410580be8233 0x62404f816f0232 0x20da04fc049052a 0xad408dc2071452) (w 0x35441ad8cd5029e 0x2e40ca8273000e 0xcfc2218295013e 0x13402485f10052)))) (q (q (q (w 0xfc04580d7012e 0x46a0a0c57f173e 0xad40e581d30fbe 0x6541398d51029e) (w 0x17c414a809f0172 0x22c06b81410092 0xfc19f8443012e 0x1342bf8b9f0052)) (q (w 0x2e4636811e8117 0x3c5f181890346 0x5ec3318d5f0592 0x2f045fa8194812f) (w 0xee40908097026e 0x8ac43485c905ee 0x15fc5cf804d0116 0x13604680290886))) (q (q (w 0x22e2be8c8b12a9 0x1aec21889a50d55 0x22c04bc6b50d5a 0xfec27d854504ce) (w 0x22e2218861137a 0x22ac24a83e30685 0xecc1b883090116 0x7dc0e681cf0556)) (q (w 0x2b740d68cf50c82 0xcfc221857f0df2 0x82c14d409f9052 0x334a08dc1cd039e) (w 0x9941c783b30fb6 0x46c2d781c9038e 0x334a0a0cd4110c2 0xe3c1d9814114b2)))))) (q (q (q (q (q (w 0x16bc0e481c704ca 0x110c2b48bef0236 0x2bc46694141867e 0xcfc06b80bf02db) (w 0x16bc0e380ab17de 0xf8c0a084970672 0x146c002857f14fa 0x198c013809f1226)) (q (w 0xac221800306ae 0xfc0468193000e 0x1340cb801d0046 0x1b9c2d340bf8052) (w 0x27dc0a384390d82 0x47a0a3c3cb00d6 0x51e2268147049a 0x3e4578844b1982))) (q (q (w 0x16bc0e380ab017e 0xce41918bef0a56 0xee41f18141092e 0x146c002857f14fa) (w 0x198c013809f1226 0xac221800306ae 0x65c003801d0046 0xa4046804d0326)) (q (w 0x51c22540bf807e 0x110c07c8af1024e 0x29f41dc808d0cc6 0x146c29580050afe) (w 0x2fbc01f804d1226 0x53c0b641478646 0x734105814701ae 0x2fbc24b80bf03ee)))) (q (q (q (w 0x14ec4c98d51067e 0x15fc53e83e30282 0x27c489851b000a 0xac221800306ae) (w 0x198c0038027003a 0x8c414803f011a 0xa40268193032e 0x75c3b08d7e817f)) (q (w 0x51e2be84a3107a 0x21840b6ccd50cc6 0x50429d8993017e 0x244c53e851b07c6) (w 0xac1ab8829013e 0x1c013801d0046 0x64c0cb8003000a 0xa401f84430afe))) (q (q (w 0x76026808d0cc6 0x2af4015ca510171 0x254347409f80ce 0x23b438386f30d4e) (w 0x5b4049844b100a 0x353c04680290886 0x134489851b0afe 0x113204ac47f007e)) (q (w 0x2453e40bf8802 0xd0c26583ef0112 0x15fc08881610766 0x2b441aa41118886) (w 0x5b602583568283 0xdc41d9807d0231 0x15fc181806503da 0xeca0c9c33f0886))))) (q (q (q (q (w 0x46c1a18c2100fa 0x42c0698a7d07de 0x64c184811114ce 0x105c6a78029067e) (w 0x5b42bf8141165a 0x23400e801714a2 0x244c28d853b0886 0xa040c2803f009a)) (q (w 0x244c28d844304ce 0x34e046803f009a 0x2bec03382070055 0x42e58688810c66) (w 0x44666a809f15f5 0x7404684430216 0x244c28d857f1a9e 0xb8a085c03f009a))) (q (q (w 0xa0410481ef038a 0x128c39d411b802e 0x19c405c80770dae 0x2fbc57d888100ce) (w 0x110c586810b0222 0x353c00e808d0052 0x134489851b0afe 0x269401b410b807e)) (q (w 0x27da088cbef0126 0xe3c22581858b0e 0x353c01481110902 0x2964221809f0afe) (w 0x244c28d811b0216 0x44600e803f009a 0x18f40c9c0e102b1 0x27dc218825283db)))) (q (q (q (w 0x2964221809f0222 0x244c28d811b0216 0x27e00e803f009a 0x44600280090111) (w 0x8760b78a6701ae 0xf0c0a780c10a19 0x1f40f78119038a 0x50419f820b00be)) (q (w 0x2bc404a427b8afe 0x146c10680d30ef2 0x874430804d1226 0x29442bf814104f6) (w 0xfc085809f003a 0x2bc2069c443067e 0x1de404a838f1ac2 0x71c0a6814f020e))) (q (q (w 0x87406981ef038a 0x15fc528814104f6 0x146c00e833f0886 0x42c01f804d1226) (w 0x2bda069c09f10c2 0x2520a0c0d70182 0x72c0e98d4109da 0x2b4453e813907c6)) (q (w 0xcfc221816f14ce 0x42c02689130a36 0x5c0a0809f10c2 0x4e62bf803f01a6) (w 0x24c04a8395023d 0x29f41dc83e31a82 0xa4221812115a2 0x27c430808d0cc6))))))) (q (q (q (q (q (q (w 0x146c66a80d3002e 0x1346a7803f1226 0x350208fc1390afe 0x13041ca8095017e) (w 0x47c0a782b50126 0x50409c8cd500be 0x218406980170172 0x244c28d810b013e)) (q (w 0xcfc221857f1a9e 0x24e0268029007e 0x2560b780a902d5 0x128c36e854f0dc9) (w 0x2fbc5e6844b072a 0x2c340b4800719aa 0xa1c05c814f021a 0x33a40d681c70366))) (q (q (w 0x110c04a8859058a 0x1340468029067e 0xfc0a0809302aa 0xb145f440958afe) (w 0xc2204fc57f10b2 0x13941b88af10066 0xd5c2258007071e 0x70c0e381b3021a)) (q (w 0x2c343be8ad90172 0x2b403384e88067 0x13945e68af1072a 0x72c0e8860b071e) (w 0x2c3404f88610066 0x110c65b80951a9a 0x554026808d067e 0x15fc01f81410126)))) (q (q (q (w 0x19c55e836c8067 0x2e403b8190812b 0x56c033809519ea 0x7402680290886) (w 0xce01981210126 0x256430896917dd 0x251204fcb4f0de5 0x25542be40a9945a)) (q (w 0x9940458494817f 0xecc00383710e6a 0x8400c80250556 0x72c105820d0112) (w 0x7d40fb8209039a 0xbfc0d683570b5e 0x24c0198017165a 0xcfc221857f003a))) (q (q (w 0x2343318029007e 0x36143834019809a 0x1cfc098843a803b 0xebc0ac40258afa) (w 0x19e441386188053 0x186201fcb350067 0x13635886b90a6e 0x12d2045c32f0761)) (q (w 0x542046c1371782 0x3402049c0d702de 0x111a069cb410886 0xc1c04980d30802) (w 0x17446af84cf06a6 0x1be4046820b039a 0xbe4221827d15ba 0x15fc19f822f0a06))))) (q (q (q (q (w 0x34e115801908a6 0x2d0413782d90099 0x296455e81b6809b 0xc0c41f804d0152) (w 0x13c5c5835317a2 0x7dc0e785d1068a 0x2a62bf82af0886 0xcc0ff86cf017d)) (q (w 0x9bc3ad8b41009a 0xa1c054894515ea 0x114c06980170172 0xabc00c822b043e) (w 0x34743c840338afe 0x2a605c857d009b 0x15fc15781210456 0x2f5205fc6631682))) (q (q (w 0x25346498791126e 0x113c069c57d0a5a 0x190422b86631682 0x110c0198457017e) (w 0x15fc00c822b05f2 0x112c4858cc08067 0x2dd437640bf868e 0x42e43080bf0de6)) (q (w 0x7dc085888d1609 0x1a2c26a86de8217 0x114c578810b0dca 0x42e105886103ee) (w 0xc1c42684170125 0x23402783530606 0x73408584570ba2 0x2b7437c86410416)))) (q (q (q (w 0x8ac11782f90886 0x48419f801909f2 0xce019857f055e 0x10c592836506a5) (w 0x64c30e404383aa 0x3474049c67f011b 0xcc00b80b90886 0x15fc11582af0242)) (q (w 0x11343f98d068067 0x18aa014c04d0052 0x1363478c93104e 0x2f52085cb010899) (w 0x42c4a687910cca 0xe3c171826f009a 0x2cc42728b41050e 0x2fbc33180d2809b))) (q (q (w 0x2cf44cc846e8217 0x15fc1ca832719d2 0x1c22086c47f00ee 0x11ec08686ed0cca) (w 0x127c03b81e302f6 0x13408586630886 0x114c00b80b9063e 0xa8c0e181b3001e)) (q (w 0x68c0da81ad0392 0x113c17c84430066 0x8ac1178503043e 0x26aa019c01909f2) (w 0x218422182830f3a 0x2184069404d961a 0x1cd42a0866301a7 0x16e408b83b306e2)))))) (q (q (q (q (q (w 0x7bc0b6802308e2 0x110c02680171052 0x8ac117844f05f2 0x74c0e881cb053a) (w 0xb14164833f09f2 0x13600c84530066 0xfc01481251589 0x5c05c826f0ada)) (q (w 0x1394271838f0d96 0x110c229804d1662 0xa7415a822b043e 0x2c3443081d30396) (w 0x6401982c50592 0x21843ef89aa8053 0x1d0c2728496807f 0x15142a1840f0826))) (q (q (w 0x3f400b8283007e 0x2c3401484570fd6 0xb1416481cb03a6 0x15fc27c822b0066) (w 0x1302014c0190886 0x2e455e8af106f2 0x97c0b580fd1126 0x146c1fd853d082e)) (q (w 0xc0c18385090642 0xd4c5d383c309ca 0xd1402785b91716 0x72c0e987eb1782) (w 0x10c15a82c50592 0x15fc0da84570556 0x640148cb50886 0xfe68e84c08067)))) (q (q (q (w 0x71c0e180a71b11 0x1e9c155808f0346 0x2e40b5803f056a 0x484221857f002e) (w 0xfe0148cb51782 0x6b415584a11051 0x32d4090857f007e 0x222c6a0403f8052)) (q (w 0xaac1da80170386 0x12344a484190e06 0xfea021c57f19a2 0x1362a284f71086) (w 0x10044de874b06e1 0x71c00b8283009a 0xaac18f81ad0392 0x357c16485d906ae))) (q (q (w 0x15fc4308043007e 0x32d409082f90886 0xcc229833f0052 0xf8c284403f8032) (w 0x2bf2021c57f0a7a 0x4dc1de849114b2 0xcfc3f285090a82 0xd5c17c8453196a)) (q (w 0x71c0e484430f4e 0x1e9402182c50556 0x1824462404d8afe 0x29e2bf83fb08f6) (w 0xc242ec8bbd06e1 0x14ec0538315063e 0x10c02684f70a2e 0x71c0e18b3117de))))) (q (q (q (q (w 0x1e9c15583570392 0x1be43d282c5002e 0xbe4221857f007e 0x114c19f8029196a) (w 0xfea01fc0190066 0xf0c23a85091886 0x72c09b8ba703de 0x6b45fa82ab0592)) (q (w 0x2a465a80190afe 0x484221803f1682 0x114c0148663196a 0x1b7a01fc0190066) (w 0x21d42cc86e31296 0x1b74372861d198a 0x5c05c82731a3a 0x5142ec8b0d0792))) (q (q (w 0x110c2bf803f0092 0x114c0148cb50242 0x178a014c0190066 0x3c1e183fb01b6) (w 0x19c43ca867508ea 0x19c143804302d2 0xd3457d899305ce 0x824014804905f2)) (q (w 0x1522019c01908a6 0x105c08d828108e2 0x138c370857c807f 0x5dc024899303a6) (w 0x23f2021cb410412 0x1fec3ca800f0206 0x10c27a801905f2 0xa42388475031a)))) (q (q (q (w 0x10e00c8453007e 0x240a026c4f503e5 0x29e2bf83e30822 0x10c36b87911195) (w 0x1242218285009a 0x2d04104802902ee 0x29c00c8453007e 0x642298033007e)) (q (w 0x181c60e85f68067 0x1d84098869e807f 0x242a01fc03f111a 0x10c46608347170a) (w 0x232021c03f100a 0x10c026c67f049a 0x1804642861e811b 0x35b404686d70d02))) (q (q (w 0x110c01982cb1a4a 0x3f2019c0490052 0x824019808d88ae 0x1e42019c0490032) (w 0x127c39d82171662 0x29ac33284bb0c72 0x29e0bb81a50092 0x2ad44608a590085)) (q (w 0x296460b40a98d2e 0x1b744028077007e 0x1b5a01fc0a9014e 0x113c229803f027e) (w 0x149c34e403f8092 0x15f43ac80a78cee 0x4fc0c281770092 0x1952054c04900ee)))))))) (q (q (q (q (q (w 0x2a40c8410b8c72 0x5c05c803f08ae 0xa400c84430066 0x2fbc47c40338092) (w 0x11c423a856907f6 0x23422984f50ce2 0x31400c85030412 0xcc02480290462)) (q (w 0x18e439d40a9961a 0x2bec03b86d70946 0x29c41340c58886 0x31606286770c2e) (w 0xd4c05583030071 0xb8c0e887eb1716 0x5a410a8009000a 0x115c06282670f12))) (q (q (w 0x5c05c808f007e 0x64221857f0152 0x8c40048005043e 0x23e02480290066) (w 0xd4c05c84b7007d 0x71c0ea806503e2 0x350c088816305be 0xb2c52c814b029e)) (q (w 0x2406480c1011e 0x110c2bf80330462 0x1240148019067e 0xfe12586e48067) (w 0x1ac41b883101b1 0xfc4308af1024e 0x1bcc05f870e811f 0x2184578808f0153)))) (q (q (q (w 0x7dc106820b007e 0x2cc420186f0811f 0x180454282bb0dda 0x2ae34086990d5a) (w 0x2aa05fc8b10d2d 0x1b92055c8611212 0x13b443080ab0152 0x53405985b88153)) (q (w 0x2ae0b0805f14be 0x2fc1ca8d7d0d41 0xe3c2728d4b0176 0x2ac586808f0c16) (w 0x23c22980a90cea 0x2fe05f86e48177 0x2cb40c680ab15f5 0x110c19f808f0176))) (q (q (w 0x19c00b84530afe 0x3163e185ee8157 0x2f543b087590bed 0x1524062894d0f22) (w 0x53c0a681070212 0x2ac088895915f6 0x2cb40f8847100ce 0xcfc05d81c903aa)) (q (w 0x5c047845305f2 0x110c00c80290066 0x1f0c06940ab8afe 0x3fc4ac8a668177) (w 0x13dc1fd80eb0206 0xcfc20b87790a82 0x2ec00b801905f2 0x7bc238847509c6))))) (q (q (w 0x2ac0e281d3059a 0x113c2218453011e 0x5c01980290032 0x2ee43b88368157) (w 0xfc05d806b024d 0x7dc10585d1068a 0x5c055808d04fa 0xa400c84430afe)) (w 0x1ac05d40ab8066 0x23c09384b7068a 0xfc10681c3039e 0x177)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(10,15089792472952080818210),(11,14966702233),(12,16309305567),(13,16309264590),(14,126456052023415),(18,5030607089437576387184596399652923),(20,16309280955),(21,11141234734),(23,16241320050),(24,62870636662092568835793031),(25,16309280961),(26,1117021359039250550),(27,1004402782662934542),(30,50031738667022),(31,927847088837476400),(33,8634004070283554283599),(36,1581239),(38,927843790034763854),(42,66496823744058005491163275),(43,6493974573458757107851),(46,4501487489178541875259),(54,70729761370784474388193327),(69,941365585509933200),(70,8966176090542059159727),(71,8634004073584908443823),(73,927841588997636122),(74,12550668417),(75,131955221332032),(77,126456051982451),(78,66498631664601462463430801),(79,128651182596171),(80,1080966727188471920),(82,972886382841372822),(83,1035930181091385402),(84,4787228092223246784116802519957648),(85,133605629542553),(87,8707921675161204768911),(89,96768768565387),(92,1425454),(93,619032286406787782005742501936),(95,75566829771381235098804302),(101,36558171682005433899783182154179158156),(103,74961887318280648151580800),(104,43435675926575),(108,128655343566862),(115,8855365002467408986159),(118,1004403330808021039),(126,1058472368484516015),(128,43434400669721),(130,837749804301860878),(133,113257617252430),(136,113259563843727),(139,102816082436235),(140,6862977005628823822470),(147,864793392700588048),(153,131953878499355),(157,9224466480289810972731),(159,819738701105586223),(161,14563647579),(163,70730646877571301575229562),(170,1126033512673534099),(171,75566866831512464336035991),(175,62569069289981063516536975),(184,255045873673483133110011969546),(185,2170465435547780508135207559380998),(186,34458075451054643992657938),(187,1523835),(188,1819509228529057826),(191,8120893520),(195,10847144912192706764806),(201,3691200537),(205,563014830714789947),(206,13282196230454150496295),(213,1085496715363197073),(235,1035927979517992976),(237,36874451373274354178801679),(243,4787230567801684267853193982386351),(244,67103057766500569101770919),(246,102262903332889),(256,563012083009314833),(258,1121528814138876080),(259,8855364999162766942223),(273,517946396499173414),(275,11289920813158069854226),(281,133055068422323),(284,131953878761530),(286,127008090218646),(288,896275155826376783),(290,309520977762821076142776508458),(294,113262180548635),(297,100065759412238),(302,1121499123901980838),(304,601711403165244848336144744598),(308,133056343490679),(309,8523269560994420498492),(310,136355683680375),(313,1004408282301333551),(315,8634076139426088599690),(318,1126032413766041775),(326,1080966172667142191),(327,508950193299922958),(331,132506923557039),(335,9150422813661096173626),(338,481928594797748262),(339,72845971941027068562129035),(344,7158160957199395111050),(348,56825417187140972361957516),(360,481935191867539503),(361,4464648029931456340016),(365,1116994974384054330),(368,869295894964707481),(370,1062978719843836079),(372,66497856892330522419757070),(373,1468229558448218118),(376,4612222008912633413674),(381,7084031653450363699214),(383,1004405532986228875),(391,13282196222757367775272),(393,8966158073396448387219),(395,102264245444630),(402,927784408554381371),(404,8191291231262276436107),(405,36271648864106050285371426),(408,1094503917571219657),(409,6899884020519721451662),(411,136905439715529),(413,16241401970),(414,1085470326278897803),(415,16309280989),(424,83571205660686),(426,102264984453263),(427,128656686538890),(428,16241320039),(430,37480722275694266527842370),(432,126456320933946),(433,1085481873164558512),(435,7158178969948368552070),(439,96768432914478),(443,927820691297132582),(447,124806851911818),(448,1094477526070321287),(460,58033752512745622305505294),(461,9224214307853374406822),(462,1022375945392742442),(466,8670969627573507727499),(470,481918149437284378),(471,100065759412247),(474,117112015798416),(477,1522279351851835410),(479,9150675063626660593871),(482,1121529362283692178),(483,1040455772025577647),(486,1035927978444292218),(493,11879456814),(495,75264598438093461522931890),(498,119311173279886),(518,70730351734161475378430087),(524,75264598474125005643235473),(525,1121515617918664857),(526,7600900817820719300686),(527,127006680727726),(529,465513817596995778698006904906),(531,136354878374010),(542,69520097636370898410143791),(543,1810588),(544,8855491047726470709262),(546,463901001544753174),(553,15705358563),(554,122060086124691),(556,121510196502728),(557,16242229475),(558,16242262243),(559,999912929817378960),(565,12483420284),(566,1094503917571096746),(576,9187564032779745771713),(577,62129655570505),(579,8633913958155342544954),(580,1117019163908300858),(583,38690127778219801409232943),(592,1171482),(593,1035941176207663182),(594,4464648056321144791087),(595,16309379294),(596,1126032413766058186),(597,113811735830663),(598,10134085679),(599,9261323982526869790862),(609,14026743896),(610,1117019164310954048),(616,7600878282227577479222),(620,131953878589552),(621,4523487430945810435753418628505647),(622,9187564043226112524439),(624,72846340916443688849703106),(631,132506721984672),(648,122059683815566),(649,7158178974346951868550),(650,115462613680263),(660,118761148833927),(662,1117024661198004336),(663,4612231019409416134716),(665,9187568552323835429075),(666,1040455773233758343),(682,9224430507025914781835),(685,15705071739),(692,132506721837198),(693,563008783400951867),(696,999912930488664206),(705,72544183090809514660061227),(710,8120819785),(711,67078330433601),(712,7584055313),(713,4612235524108555132988),(714,102266259603535),(715,14351864145614343323654),(716,563012083009683516),(717,14942159955973048975366),(719,1842027226665910306),(720,93469629595694),(721,43985767284783),(722,1769969632627982370),(723,297135835857880420980431011864),(724,3187015),(726,3350823),(727,1035927981665935530),(728,70728875764892618084179994),(730,1080969473349263407),(732,124804368777350),(733,72544183117864100659150907),(734,14942313105852063088706),(735,1058448728514674830),(736,1035908187906162790),(737,1597569),(738,136905372786883),(739,1080944184179867760),(741,9187523499831867146419),(743,8892321549808993648779),(744,137454725710001),(745,70374851731533),(747,1117025762320244814),(750,107212048482320),(751,463901001410535466),(752,1116972981198831736),(753,12483526678),(754,1040445325121503367),(756,828762948495417479),(757,657604719695413264),(758,8389353560),(759,12885901430),(761,8670969627573977489550),(765,75264155599128906498711686),(769,999917878827737235),(777,1121528813870244045),(787,70376663965755),(790,8855486620552499159242),(794,1094477525197996179),(796,13825482830),(798,12483264539),(801,1116978479159509071),(813,126457193283751),(814,8191331766408306016398),(816,7584186441),(817,1917051),(818,481939042305957930),(819,9597018137),(820,1818747),(821,1040455772629557383),(822,1044962121035997319),(825,8191327190232319844366),(826,1040428282691068039),(834,38690238463189494776291419),(841,132506923581627),(859,1085497266461343889),(862,1058449279075868826),(867,102262903529519),(869,72846377854976078946623658),(887,999917877820973194),(897,9224493565668645888175),(901,1058470170803527855),(904,113262180925487),(908,1677836295),(911,109408990912586),(912,121510599205058),(913,999912930287362190),(914,98416760938639),(916,6107389974),(917,136351925075990),(918,136355684073591),(919,16845373558),(920,1080990362393010288),(921,133606435250378),(922,119310703411353),(923,1080913392954703919),(924,126456320278555),(925,70376663769147),(926,1080990364070625361),(927,453131393819600686969470279706),(928,118761216139399),(929,119311240405195),(930,15052993573043099418649),(931,954878033860771985),(934,62126769504303),(935,828762947153240211),(936,8929264576999940276363),(937,70376328200209),(938,999911280751091847),(939,12483256427),(940,6107389966),(941,136354878374007),(942,481917598943272974),(944,58829979639825),(945,508942495175229478),(946,1035930730914758803),(947,8892285521560992071823),(948,126456320450662),(949,8892366588004559020166),(951,3691192334),(952,1237135),(953,68723839295544),(954,1044962122311065775),(955,9187564043226314105007),(956,136904768422041),(957,873801142584434822),(959,8486502191785020342472),(960,80273610948698),(961,80273610948732),(962,864771402066083904),(963,837749804301860922),(964,12953518240),(965,3320792277422692532264),(966,127007553347786),(967,1040432131049119914),(968,1117005969500332110),(971,8523368653385798598790),(972,1040432131183337622),(973,136905573728409),(976,14315123807345938333762),(977,619028659481759493526752977030),(980,14899765398),(982,1117025761380720704),(983,1116998272918937664),(984,1085473625686343855),(985,1094504467595583658),(986,1040432131049119886),(988,72544183180912846174797884),(989,999913480378720398),(991,11677589519),(992,954876933476327559),(993,15704998011),(994,1044962120432017583),(995,1040432130981970062),(996,85766269542459),(998,15503745190),(999,1040455773703159959),(1000,999881590447358086),(1001,927821796849270862),(1002,8634076139426088566799),(1003,123615100178949695544049670),(1006,7584022545),(1009,9039999095636601012422),(1011,14351864159359312551942),(1012,72543740508641409404895374),(1013,137454725710013),(1014,131955691233424),(1015,8523395675534191108231),(1016,1117021360918298703),(1017,8389574747),(1019,129204428070927),(1020,563017029738184778),(1022,1035927975893524519),(1023,8596759261228663439377),(1027,481917598876090382),(1028,4612194984015327404091),(1031,8191291231259122057351),(1033,97315369525308),(1035,1121528813870317752),(1036,1085484072456282306),(1038,1126029114626760843),(1039,1126029114626662539),(1040,1062978719844131005),(1042,4722875449006535221295),(1043,531455546046693401),(1044,12685009038),(1045,1080959577744744497),(1047,999917878425231510),(1049,127007486197902),(1050,7084252354570109820987),(1051,131953878499342),(1053,132505044336841),(1054,1053968768856678506),(1056,6174736449),(1057,1237018),(1058,7084387452663326171179),(1059,133055471313042),(1060,1121529363693240532),(1061,8191327261709301309643),(1062,9187577558973267247304),(1064,8486326530506415587462),(1067,1094477526070542490),(1072,1572993),(1075,106664910053514),(1076,1094498968359362743),(1077,562985691509047322),(1078,70376932450419),(1080,127007620407462),(1081,70377133531224),(1082,66524816048153),(1083,62127709175822),(1085,1121528813870252208),(1086,508966136822898735),(1087,50583642390587),(1089,16175136976),(1091,601696894284350887331099623488),(1093,8892375597952794116272),(1094,5301813265),(1095,102264246067216),(1096,16309272763),(1098,127007687565462),(1099,68725584248858),(1101,999913480378343563),(1102,70376932450407),(1104,1040432681274704047),(1105,8670969628123868012742),(1106,102266997989527),(1107,1171478),(1108,127007485812883),(1111,8892267471974620553352),(1114,5302206481),(1115,5301780497),(1116,7969939278233015541774),(1117,70377133752379),(1118,102816082608270),(1119,9187577545775973195927),(1120,102265050841102),(1121,9187577559523492823249),(1123,15772401851),(1127,111612913737874),(1129,576529477887787088),(1132,999913480378728583),(1136,50583642456123),(1138,9150666051479267909830),(1139,74961592125354319019557047),(1143,116010826260627),(1144,1121523315976560841),(1145,9150666051479267770566),(1146,1121530463808970968),(1148,14563672156),(1149,1094493470600011923),(1152,9224471048769685110966),(1156,70377133531216),(1159,127008090243279),(1164,5906235457),(1167,136901480038553),(1170,1080992559604031547),(1171,132505983885488),(1175,16779141315),(1176,68723839295536),(1181,8634076139976448901318),(1182,9187573055923462799573),(1183,74960263824622988083028042),(1184,563008783400951837),(1185,62127709175825),(1187,9187564032779745771696),(1188,136905372786896),(1190,136351656632410),(1192,1117024664487215270),(1193,70376932401207),(1194,1080990366620901488),(1195,15704481907),(1196,7158129430352400441490),(1197,70376865292379),(1198,1121528813870399686),(1200,101713416036400),(1201,481935193277063238),(1202,136905439699145),(1203,106115422879904),(1204,132504104689824),(1207,132506923630768),(1208,67103352657658782212120650),(1209,66498742345056558871937164),(1210,122059884716167),(1215,1089993170111594694),(1216,132506655146185),(1219,132506990485680),(1220,69822218379288219287560252),(1221,1040453574210011271),(1223,102266796204086),(1228,1237006),(1229,127008761045127),(1232,14899216502),(1233,137454725906634),(1234,7584055375),(1238,1044962122311057582),(1242,127007485771918),(1243,102816619479187),(1244,9224457533572756660429),(1245,1085484072456175761),(1246,136903761952962),(1247,14563278913),(1249,1040453574210281607),(1252,9187568552323835470040),(1253,1121529364297220297),(1254,1121523865061171353),(1255,106115221545117),(1256,9224462011331243327658),(1257,79172421263441),(1261,75264524642054433703206971),(1263,127558852821199),(1266,132506923434129),(1270,999913480378474635),(1273,106115221397649),(1274,837755302262030383),(1276,1094496769738727571),(1279,1022381993579307046),(1280,9187564032779678744770),(1281,9597313083),(1282,136355549880537),(1283,74962367014719950362837190),(1286,100061799997494),(1288,111608819572762),(1289,1117006520397512823),(1295,14497112087),(1296,579423041480217957366827696266),(1297,113809520967815),(1298,12214575158),(1301,68727597441077),(1303,14942272563556993163270),(1304,576496490391183385),(1305,122105197422654854925770786),(1309,1085463728873414798),(1312,1094503917571219669),(1313,837769592356388886),(1314,72846377854976078946623630),(1315,132502896590990),(1316,8191286724913870004363),(1317,8486322025257252274310),(1318,2048207),(1319,896312544523829383),(1320,11745411214),(1321,1085463728604979342),(1322,70730351734181270345859210),(1323,136355146326136),(1326,8188248129),(1327,8117414157133615882380),(1329,1126003273486385299),(1331,990879889489084564),(1332,6107144206),(1334,114363102011527),(1335,91812442529806),(1337,133054799724679),(1341,873796744135131270),(1342,75566829861463123251609746),(1345,1121530461325639864),(1346,563012080190840849),(1347,1040432681274695830),(1348,132506721845419),(1349,8523413684433464967302),(1350,117111881121927),(1351,869298093987930257),(1352,127008761307302),(1353,8523413689381267292294),(1356,133603012305043),(1357,1080992567254687822),(1358,72543740526655808182812814),(1359,132504104689848),(1360,4353949574183454040102),(1365,127008760782983),(1366,91812375379982),(1369,1121528813870399654),(1373,68727396507707),(1374,113259361722383),(1376,5301985302),(1377,7584022607),(1382,1099011915513610422),(1385,113254932635670),(1388,6936818044912077586578),(1394,864749957629435968),(1397,563008783400951834),(1399,1126002722925133966),(1404,136349643128921),(1405,12483526670),(1409,73450730043775005798588550),(1411,100617260753031),(1412,8670987641421523443850),(1414,1278045),(1415,475425800392079190192571941004),(1416,6936818044912077586583),(1417,68727060783121),(1419,1022384192871030826),(1421,1040455770549117063),(1423,96768768532615),(1425,7158165463547868733606),(1426,1062978720112394410),(1430,15906234534),(1432,1121528814205984944),(1434,4362567736),(1438,131957033476281),(1440,2031745),(1442,136355549880529),(1443,8929174493463661822102),(1446,134704335896755),(1449,1089997567486255182),(1451,96768768655499),(1452,1116971880411979792),(1453,1089973376754573478),(1454,101167352037529),(1456,1053968764628787306),(1459,563012083009462289),(1460,1080977172481056822),(1461,62129386946608),(1464,927841582420713487),(1465,35738087718941),(1467,132506923163790),(1470,70376462573671),(1473,128106460790951),(1474,113259362353233),(1476,75264635363083714307678358),(1478,105565599522880),(1479,8486502186283435081811),(1480,122059884773465),(1481,1126034063570411698),(1483,101167351849095),(1485,95663619170363),(1492,129204428857510),(1493,1085473625619234991),(1497,56826413423919739052351627),(1501,1094478076094857386),(1505,9150666051479267631279),(1506,106115422945455),(1507,16443654355),(1509,74961887160654662267519095),(1511,16644006008),(1514,1117021362663121002),(1515,563012083009675324),(1516,123615100178949695544115210),(1518,15772278971),(1519,1126002722589614234),(1521,1094478076094898346),(1524,106115489947808),(1525,1117019166324777079),(1527,1966209),(1532,132502896591014),(1534,102816686727315),(1538,1085494516071653546),(1540,114363102478478),(1541,1053944575707963435),(1542,136905439903928),(1544,9150679559528766914738),(1545,14966014030),(1546,10469466139),(1547,10469466126),(1548,9187564043226314096814),(1549,481918149437243418),(1550,481935743771074619),(1551,4243215040154167599151),(1555,8855491099955487432747),(1556,106115489833105),(1557,8633913996085943459883),(1560,657601420891480078),(1563,26391433527313),(1564,3154329617),(1565,50031738871825),(1566,481920898216353809),(1570,576496490458308633),(1571,106662896787594),(1573,3154296849),(1574,137455598461123),(1576,136351925075995),(1577,130307631538351),(1580,123617277192009961460531234),(1581,15053106169082238533698),(1582,837770698042949747),(1584,111606604980283),(1586,842269899086766219),(1587,932341891634380939),(1588,16107126902),(1589,122059751022787),(1593,1121528813869990059),(1595,563016478237351991),(1596,96768768655375),(1597,14942159963120948363279),(1598,4722902446963457187863),(1599,15704522870),(1600,35738154885145),(1601,68723436568605),(1603,4612231019409349025851),(1605,62126769504304),(1606,70376663900219),(1607,563012080190840879),(1608,101713214709819),(1609,136351656673399),(1610,69822218379274472909185083),(1612,10134183995),(1614,50033081147439),(1615,16241868923),(1616,1116994972370542650),(1618,16643981405),(1620,16643981400),(1621,100063947456566),(1622,1116994974384078906),(1626,122608097312922),(1627,130307094700186),(1628,14899937475),(1629,932341891634348167),(1632,9664438288),(1634,927827290380312637),(1640,136905372786877),(1642,1121528812595069073),(1643,1982587),(1647,932341341542989959),(1650,9187527987483609186358),(1651,128102769434758),(1653,122608029384762),(1658,102816082436238),(1659,1049465170840576134),(1660,6862751807501821812753),(1663,16242262139),(1669,936828445408493674),(1673,481935193209880623),(1678,5301985306),(1682,869298093920854161),(1683,128655343747190),(1685,102260823253050),(1687,73753441132041179489550482),(1688,563012083009323025),(1690,68727060783183),(1691,927847088837361711),(1692,16241393782),(1693,4362567728),(1694,15571148995),(1695,4362534960),(1696,9187523502581048852632),(1698,1058470172212813978),(1701,131955220496465),(1703,1126033510593151158),(1704,12483518599),(1705,1080925487582634032),(1706,837769592356388891),(1707,1116998272918962240),(1710,122407096840666035288981519),(1711,122608097140875),(1712,1085481871218172070),(1713,67405215344333396605190222),(1714,4390680909651254837295),(1727,126456051982426)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577775 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44457d89590571 0x7240ea81f100ce 0x23422980a903a6 0xbe42bf80bb018b) (w 0x10c12940bb82de 0x1d6409f4043957a 0x10a069c43d0193 0x2e455e80d308ae)) (q (w 0x64221803f0176 0xfe01980ab0052 0x35c1f082311725 0x74c0ea815114be) (w 0x15fc2298afb0152 0x5bc0148019067e 0x110c55e81f70156 0x15f2021c033007e))) (q (q (w 0xdc054c0c9014e 0x110c55e804308ae 0x5dc01988610032 0x2e201bc0ab0052) (w 0xfc0fb8037018a 0x6417c844302de 0xde05580330052 0xfec2008ac30099)) (q (w 0x20dc1e18443017a 0x10045618092807f 0x53c09080c307f6 0x2642738837007e) (w 0x2ac19f8afb14be 0x11d423881d503a6 0x7c408c83c3165a 0x114c33a80290392)))) (q (q (q (w 0x641058443011a 0x26452f403f806e 0x29145ab81c5001e 0x139402f84710d96) (w 0x19d417c8afb09c6 0x21da021c20b08a6 0x1a5a026c6e5013e 0x94c21889a50eb2)) (q (w 0x10c41b8093809a 0x2ac014833f007e 0x6401b820b011a 0xaec622403f8886) (w 0x19fc34b86ab0c3a 0xaec640404390c2 0x188c5eb861e8177 0x1a045eb8686817b))) (q (q (w 0xaec05e80bb018b 0x32669a8698817b 0x1864069c0e10e51 0x2f433c80eb8d5a) (w 0x1c3a05ec0430192 0x3fe37286f30cca 0x1a84376856b0e11 0x15a407f8043017a)) (q (w 0x7cc0f884710346 0xcc227803f00ce 0x23422980290156 0x6422180370416) (w 0x10c03b80a8807f 0x21841e6817710c2 0x302c07f408d82ee 0xd1c20c893e8153))))) (q (q (q (q (w 0x36441b857d0862 0x10c03b809304a6 0x113c04684570152 0xfc05c886102ee) (w 0xa400c8443006e 0x1fda01bc0330156 0x18ac3ac893103ee 0x187430c861f0c2e)) (q (w 0x2e4105860e807f 0x342a046c07700d6 0xde41c78b85072a 0x2360fb8931011a) (w 0x2e410588b5024d 0x17441a2808d04e6 0x23624e857f03ee 0x114c04687f70eb1))) (q (q (w 0x15fc22180bf0886 0x1a844f285f6811b 0x112c4d2838f072e 0x23434b86a70862) (w 0x236221845310c2 0x1dc3fb83db0c01 0x1b5c229815b111a 0x1c642cd40938886)) (q (w 0x67c0fb81790fee 0x4b451887731262 0x1a6435680930252 0x1b0437386d70de6) (w 0xfc430808d0c9e 0x17ba01fc44308a6 0x4ec378408d82ee 0x24e15d857f13b6)))) (q (q (q (w 0x19c10387b50171 0x16ec498875903ee 0x31e40ad40938126 0x2e4098818b011e) (w 0x24e04982730d5a 0x62c0478c911645 0x103c49e40a98886 0x1b414680ab99aa)) (q (w 0x1ab405480b9191e 0x24c2188ca50dae 0x2ac2fb406d8886 0x1a9406487610d42) (w 0x1b434c86970d3e 0x1b622b82f90886 0x2cc4033804d0e29 0x314c0c5808f03e6))) (q (q (w 0x1b4388871b0172 0x2282026c4570886 0x136c2c9406d811e 0x1c4413981770576) (w 0x1a6465085ec8127 0x1c4404980a98a56 0x14ac144806d0172 0xfc2218457009a)) (q (w 0xfec08782e8807f 0x3c0e381c5063e 0xd540478b5703de 0x2944281822d00ce) (w 0x115c0c58799150e 0x5c17c833f0886 0x247c012404d81e2 0x1e6c012406d81e2)))))) (q (q (q (q (q (w 0x7bc03684f904aa 0x114c0d880f110c2 0xdc01f8017009a 0xa40bb80190066) (w 0x9601988611026 0x247c13f84f91711 0x92036c0f1002e 0x1a9435c80258576)) (q (w 0x114c13e806d0e36 0x15fc2218017009a 0xdc0148033007e 0x1314046408f8032) (w 0x94244808c8127 0x114c13e806d0126 0x15fc2218017009a 0xdc0148033007e))) (q (q (w 0x147c04640258032 0xfc02680250e0e 0x640148033006e 0xd443474019811e) (w 0xa621886e4804b 0x1a9a019c0770dbd 0xde3e486310586 0x1602014c0290dad)) (q (w 0x293201fc01909fe 0x57c0fa404d8ac6 0x2360fe860080db 0x1860b080610299) (w 0x135c26983951535 0x1a542ac86cc811f 0x2f620d89cc8157 0x2fe1eb872109c1)))) (q (q (q (w 0x316a064c3950d41 0x366224844d0726 0x142a07fccff10d9 0x27e41168a990a7a) (w 0x114c2868c110afe 0x27e411683c30626 0x2fc4e441078032 0x1c9415540bf891a)) (q (w 0x4c43184109855e 0x43660a8699024a 0x43e033807706dd 0x1e5a08ccd550d01) (w 0x1d043c6838b0096 0x46e00c8b028097 0x1408d411f8e5a 0x49e27589ca8237))) (q (q (w 0x158c094c0190b01 0x2cc41b4887a825b 0x4e6298819c826f 0x641de841107f1) (w 0x1b9403b8024827f 0x694122857c804b 0x5162c3856e8283 0x335a0a5c019094d)) (q (w 0xd3c52441518032 0x2904198830882bf 0x616647870682db 0x29ca0c8c48d0cd9) (w 0x110c1bf898b04c2 0x644335818f0006 0x676010880e8323 0x35c0a48c1713e9))))) (q (q (q (q (w 0x2e442388911aa2 0x19c042816f06ca 0x26f420b841308b2 0x2a345118a6d11b2) (w 0x110c29480f50a2a 0x5260248007000a 0xe8400389bd0a51 0x100429441498292)) (q (w 0x1cf40248861089a 0x172a0cfc1910292 0x25820d9c25f092e 0x1240a4882b10c2) (w 0x3d428a84130366 0x6441ac804d0a52 0x6460cf81d90292 0x26820cfc89119ad))) (q (q (w 0x12443081910886 0x1fc07a8a228323 0x28c1c541918322 0x3d418d87e9005a) (w 0x6240f984430a52 0x2e2016c149010a 0x17e2016c02d0322 0x2a3420087c10ea6)) (q (w 0xb435a852901ea 0x5240248861000e 0x335c00c8668805b 0x3d60ff8b6a8147) (w 0x2920a4c5870e1d 0x6b45fc40a58cb6 0x27b402941918312 0x1ec44d834b00b2)))) (q (q (q (w 0x147406f827880a7 0x16940ba859b0b6e 0x21ac05a823702f2 0x19ec32386830352) (w 0xaec2ae82990406 0xaec16a82bb05ae 0x1660ac8589191a 0x323402c8c7d02b1)) (q (w 0x29f202cc2bb0b12 0x26f20baca8b07e6 0x26020d4c5c50c26 0x220c184832f0fc6) (w 0x26f449e88f50032 0x6ce24685c5026e 0x83460c84f10b01 0x1d7435941b791ea))) (q (q (w 0x9402180771aca 0x85c05c828b047e 0x6a420b81f708ae 0xbc00c81b3036e) (w 0x12344d6823f0a4a 0xbc0d9820d047e 0x137c0f440258a4a 0x10e18c89df1522)) (q (w 0x1c341a388971925 0x129c11f894d0a42 0x4c4292802f0032 0x1b8c012823f129a) (w 0x288a0d4c521004a 0x32644da41b7804e 0x8fc0e6c94d1406 0x15c41844025804a))))))) (q (q (q (q (q (q (w 0x9601281a883a3 0x15120d4ca030715 0x504358415782ae 0x15e410682170172) (w 0x7dc01285270af6 0x1514452850a8283 0x20c61d80b883ab 0x14c1c481d71afe)) (q (w 0xbc00c83a10696 0x75e012823f0a4a 0xef428b815707f1 0xd3c41d830902af) (w 0x7a64de80190ac2 0xef428b81d507f1 0x7a40eac4531402 0xbc00c81d7137a))) (q (q (w 0x149c362828b0a4a 0x75e11f80250eb6 0x7564de801903a9 0x17020abc01902ad) (w 0x2064184874111f6 0x26f40ea856102ae 0xd2425441e98d8a 0x251a101c3a10ac2)) (q (w 0x1c1c1d086c50282 0x7a4101883d060e 0xa2c3ad81d70a4e 0x9411f8525005e) (w 0xd142b084a88283 0x10c460e887f107a 0x149401787071afe 0x940a086db047e)))) (q (q (q (w 0xef43bf41418a4e 0x75e00c8305081e 0xe3c2bc89090e0d 0x35fc01285270282) (w 0x2382012c23f004a 0x149c3838d7f0862 0x32641fc4141847e 0x35fc00c81410772)) (q (w 0x50611f8525005e 0xe5420088d31afd 0x15e436d802512aa 0x74293823f0282) (w 0xd3c0074141847e 0xce4229862d0e82 0x2134480854111f6 0xa2c292802f0032))) (q (q (w 0x1b1411f875b004a 0x10c447c81410a4e 0x1c1c11f8d7f0af2 0x100443941e98a4e) (w 0x149c3838d7f0af2 0xce449d4203847e 0x21342a083030622 0x640f485610406)) (q (w 0x1d6c0128525005e 0x1a120a0c141047e 0x944aa857b0af2 0x143c383823f1afe) (w 0x158441e85270282 0x506292802f047e 0x5042928129005d 0x171c64787848253))))) (q (q (q (q (w 0xc640e841418f06 0x7a669a86ac83a3 0x6448783bd03a1 0x71466885ae8407) (w 0x25741c183b0840f 0x1c0c2b1845d066e 0x8760d685af148e 0x117423b83830115)) (q (w 0xa1c0b181090ac6 0x291c2d78099043a 0x6b44b48bc5058a 0x12427184e706d2) (w 0x2240888bb28117 0xb140f78a470046 0x8f2084c049035a 0x2f142d781030226))) (q (q (w 0x4244b38049035a 0xb1c14387b08207 0x40e081804902d2 0x1234084c1ad0b5d) (w 0x40e04580490206 0x6b4143848d0b5d 0x25a408181670092 0x2302045cbab0116)) (q (w 0x273c41480670eb2 0x9a2081c08b0f62 0x51c2be89bb03ae 0x288c24685510b0e) (w 0x65c0f58007163e 0x12342d781c909ca 0x249c0a741138092 0x5a41da83b101ae)))) (q (q (q (w 0x2640028cbb1aa2 0xbdc0068d2e828f 0xe142c0856703aa 0x22c02480890742) (w 0x29440a3809908a6 0x71c5f484e50226 0x16bc10381af0392 0x123424982810a76)) (q (w 0x22e081808b0092 0x12435c88610e7d 0x56406d870d0aba 0x1ae415d871a8207) (w 0x4c437841138092 0x51c0898102828f 0xbc19d8d388207 0x32e0b080ca805f))) (q (q (w 0x44e01380210b7d 0x51e1c6805104ed 0xe2a0b4c7d70e89 0x71e27381f31706) (w 0xe620eac18b0735 0x19c2e8820b068a 0x1b435581ef0b7e 0x1ad40c582290d52)) (q (w 0x1240dd8565180a 0x1b60dd856503aa 0x1b4348803d0d59 0x1e643e3806701b6) (w 0x6f4158403d8092 0x1240c586a9007a 0x7bc58d8886807b 0x1eca0eac18b0092)))))) (q (q (q (q (q (w 0x115c0ea81c3039e 0x225404441cf807a 0x22940028009019a 0x1f1c1058b5b046a) (w 0x1b40e7803d0316 0x197c0c58ba90386 0x2b941be403d8092 0xc2c01e86b30d56)) (q (w 0x2a44024865f078e 0xf422e818b00ce 0x62c52880490cbe 0xa22036c0490cbe) (w 0x3a6024800f01d2 0x1e1411689990f31 0x12432f80850106 0x8345ab41cf80da))) (q (q (w 0x752044c0210112 0x2243cc820d007e 0x197c0c5806d039e 0x834450403f8092) (w 0x1aec1788aba8113 0x2c6c1c0844f0d22 0x7bc5ab81a30f0a 0xf4359865f0316)) (q (w 0xf602486b500da 0x17e435a88610ffd 0x1f14185828e83ab 0x1ad432f81f703aa) (w 0x17e40e786ab007e 0xfc088803d0092 0x70c0f9403d839e 0x62c01e803f8f8e)))) (q (q (q (w 0xfa01ec0490cbe 0x197c0c5803d00ce 0x82c32f403d8092 0xac201fc03d0092) (w 0x2d5c33a8785045a 0x62c036803d007e 0xf602486a90cbe 0xba01fc0ff005d)) (q (w 0x19cc45b406d894e 0x10bc3d040ff80d6 0x161c31541cf885a 0x4ee09d802e83ab) (w 0x81e2fa806b0cfd 0x876306806b0dc5 0x8be17c82f50e15 0x5ca11ac5871815))) (q (q (w 0x5f40c082250442 0x5ce2bc8251049e 0xba04ac0950469 0x5ce0b9821f1776) (w 0x1c1a0bec563005d 0x161c36941818b0e 0x8962c386fc8443 0x218211bc891005d)) (q (w 0x9165f78235153e 0x99c16e8173049d 0x21840a48579048a 0x68c11a8221044a) (w 0x161c3074095812a 0x1242c3868e82e7 0xa0454f422190c2 0x161c5a088610c56))))) (q (q (q (q (w 0x2fbc110809501c2 0xb144304095846a 0x2fbc10b8860844b 0x91625d8b16846b) (w 0x7541108579104d 0xb8c1338b410502 0x87e11a821f10c2 0x1ada11acb4d07f1)) (q (w 0x18e40b9821b03a6 0x86e430807700d2 0x33440c0424b843e 0x8845a088070306) (w 0x9462c386a6849f 0x942112c225043d 0x87c1258225049e 0x1ada10fcbef0292))) (q (q (w 0x4840b982a90392 0x5740ac863900d2 0x75412880e10202 0xb8c1338281183e) (w 0x2d040178221043e 0x161c322410190c2 0x1a4091817302ca 0x754070815d02b2)) (q (w 0x218417382e30502 0x48e12882211682 0xab40ea81210325 0x48c17185630502) (w 0x2d0410f88610202 0x7dc2ef41018442 0x40611080950202 0x306410b824509c5)))) (q (q (q (w 0x21840248577091a 0x40410d81e28247 0x88409181810306 0x2540ec81491682) (w 0x161c379409597de 0x2c94425877e8203 0xb8c22d81c51042 0xc2429d851707a6)) (q (w 0x261c59884e509c6 0x2544de82170992 0x25ba091c8610b86 0xb8a0a4c861042e) (w 0x14ec1af85610fd6 0x85c0a484810a32 0x254091830710c2 0x52c01741238b86))) (q (q (w 0x48c2e18a828297 0xb8c0e28b2506be 0x25426484e51662 0x27fa0b2c861042e) (w 0x88c01741738af2 0x5cc3498acd04a2 0x6040c1816504ce 0x13240a48b3108fe)) (q (w 0x1241108123042e 0x2d045f7809510c2 0x48e5218680812b 0x2e410880490b5d) (w 0x7520a4c861012a 0x123409b80bd0ede 0x7c40338b410292 0x218404a80b90422)))))))) (q (q (q (q (q (q (q (w 0x2f65f785c30442 0x1ec4140819303a9 0x25405c80bd038a 0x2d045f7822110c2) (w 0x52409881008293 0x25405c81ad04a2 0x13c5244095817a 0x22a422183190bc2)) (q (w 0x2140dd8146817b 0x337a080c4430636 0x4060428101036e 0x35420a4c0950af9) (w 0x2fac0a441018202 0x1c120b2c467033e 0x59622181651152 0x1c3205ec5e50179))) (q (q (w 0xbc22d8b7d0e16 0x254382804f1122 0x5cc08085e082e7 0x103466f40bd817a) (w 0x2543974101810a 0x72c44a85ae82e7 0xacc1148a7b019a 0x240b2817314c6)) (q (w 0x3a002c6d1000a 0x72c4148c67010a 0x33600286d1055e 0x1405ec4430179) (w 0x4042f040cd819a 0x2545be87048203 0xe2c26f8b4482e7 0x1174633831908ee)))) (q (q (q (w 0x14080808302e6 0x158c01785650e1a 0x1cb2002c0cd0afe 0x2bba066c8570f8e) (w 0x20c066826d0ac6 0x18d42f04101800a 0x143ad826d0bca 0x26dc2f041738202)) (q (w 0x33439680850316 0x14080817310ae 0x140b280bc800b 0x9b423687f0800b) (w 0x11c00286e30f8e 0x2ca05ec04f026a 0x2f8c35c82b51026 0x2f43ad872d0092))) (q (q (w 0x3cc08f40b3812a 0x1cb41158b070bc2 0x322c38940bd8eb6 0x17845cb826717f2) (w 0xf40f781f7136e 0x2f40ec87c70316 0x9b2059c0050166 0xffa059c0b3025a)) (q (w 0xc7c0fa85030042 0xacc2f0818d1336 0x9b42b186350032 0x40600280bd0166) (w 0x266c22e81cb0d79 0x62c0f789b70bc2 0x1405e810110ae 0x15943d141018166))))) (q (q (q (q (w 0x2a1c4a8845d0396 0xcf44cc818b0da2 0x7bc033818b0006 0x2cc42b80cd0316) (w 0x45c32140cd8202 0x9b42b182af0592 0x2cc00286e3019a 0x2f2c3ad40cd8202)) (q (w 0x15f2059c0b3019a 0x2540dd80b3179e 0x1f403c85e0819b 0xd604a803480fb) (w 0x3c05e839d1335 0x1b4405981a30372 0x1b8c066870d0de2 0x33401a80910222))) (q (q (w 0x2f64db826c806b 0x2f42b1839d02a9 0x1b8c05981a303d6 0x1f4066870d0de2) (w 0x295c2be80350c1a 0xba01ac095019a 0x13405e407d8236 0x2142f0800503d6)) (q (w 0x33463f80350106 0xf43584005812a 0x25463f403584e6 0x2f63ac86768167) (w 0x1bcc3008cf90dd9 0x8345d440cd8d5a 0x44604a89528203 0x1afa08dc0950c4d)))) (q (q (q (w 0x1424017411f80ee 0x4d6285802e825b 0xba0aac561005d 0x13ac22e416588ae) (w 0x60627f802e82e7 0x11320c1c4f7005d 0x2542244193812a 0x6de1de802e833f)) (q (w 0xba0dcc3c1005d 0x13cc01741bb8a02 0x7ae04a84d483ab 0x134a10dc0950ae9) (w 0x254225421f812a 0x88e27585668443 0xba112c517005d 0x13ac3d6422b845a))) (q (q (w 0x916275845a845b 0xba125c4eb1091 0x13ac4bf424f90d2 0x94e04a895a84a3) (w 0xba12fc4eb066d 0x281c017426193f2 0x9a6275896484cb 0xba137c331005d)) (q (w 0x2546464277989a 0x9ee04a88ba84f3 0x3b213ec0950e75 0x1ccc01740ed812a) (w 0xa1604a889c8507 0xefa143c4eb0e59 0x13ac5a9428989d6 0xa3627585d68517)))))) (q (q (q (q (q (w 0x1cfa147c4eb193d 0x2a640174295812a 0xa6e2758b468533 0x2622067c095019d) (w 0x13ac136429d812a 0x6e00d802e84db 0x14ca151cd4f005d 0x2542e942ad89d6)) (q (w 0xb0e27589d08573 0x335a162c4eb178d 0x13ac60642c789d6 0xb5627583c4859b) (w 0x349a16bc4eb108d 0x13ac3a842d9812a 0xb7e189802e85bb 0xba171c3df005d))) (q (q (w 0x64017404d809a 0x36604a80d88033 0x23a083c107005d 0x13ac055408f812a) (w 0xb9e04a89088157 0xba05fc4eb017d 0x254247416d82da 0x5d60ba802e85d3)) (q (w 0xba101c203005d 0x4fc017415782ae 0xbc604a8824827f 0xba119c4eb0465) (w 0x75c01741b38366 0x2542758d38805f 0x13ac04a803e83af 0x2561438018807f)))) (q (q (q (w 0x247c07884170469 0x8d62bf827f0f36 0x522182c5230291 0x12ec10d43138136) (w 0xc861c78220862b 0x79655981e518e5 0x87a191c41701ed 0x9f2193c1eb0656)) (q (w 0x1dcc347432b8a46 0xb6a197c81704ce 0x5dc0a44025804a 0xcd60d78c668663) (w 0xcde2008cab0d1d 0x1aea139c2730079 0x160219cc037106a 0x1de219dc17d0032))) (q (q (w 0x28c0a4433d84fe 0x213445f82dc867f 0xa9e22182a68683 0x229c1a1c4430719) (w 0xc1411b434d81b6 0x312c0518605062e 0x21c410143518886 0x2d640a4420385ba)) (q (w 0x96418b823705aa 0xd443cb82031896 0x14a41c580a305ee 0x110c06d80c707ce) (w 0x4340b7842285bb 0x12405183b90852 0x6dc40c80cc86a3 0x1ba40a48523046e))))) (q (q (q (q (w 0x12422180a305ee 0xccc4148350819b 0x96c1c58045019a 0x14402787c703ea) (w 0xf9c29482f7001e 0x3c416e80b9018e 0x229c221834d068a 0xbdc007405181b6)) (q (w 0x33606383e70a52 0x5220fac3050d39 0xf4c42682dd850e 0xea41d38203036e) (w 0x28c17b838b0e8e 0x1ec12c83e70886 0x33a066c0cd00a2 0xa22067c4970a8e))) (q (q (w 0x14a422180cf0682 0x6dc0b983d307ce 0xe2c3a383a9074e 0x1ec066844305ee) (w 0xd34027834f00a2 0xbdc1f38529001e 0x58402a4051818e 0x1461f9805080ab)) (q (w 0xde19c80370d21 0x33621883210339 0x33e2c08211095d 0x33c0b78a670bc5) (w 0xc06d8113027a 0x33e06380f70042 0x2e446380db062d 0x1d041c687ed019e)))) (q (q (q (w 0x31c02880f70042 0x52c12883d107aa 0x33e22183e707e6 0x2e40af87290f0d) (w 0x44e2218bdd062e 0x1e041a788a70719 0x33c07784430226 0x33e1f980c701b6)) (q (w 0x75a077c2f7188d 0x44434741138136 0x33616380cd027b 0xb1c06681110d01) (w 0x14407780f70296 0x75a066c443018e 0xe9406640ef8a4a 0x3361f98443019e))) (q (q (w 0x10c041814718cd 0x10e0b984431526 0x66404181471495 0x10e22186ef0086) (w 0x9c08b8a930331 0xe3402780550bc6 0x24ec02187ed00f6 0x36c377802701ee)) (q (w 0x3340b980c700a2 0x9441e883d5060e 0x10e22183e707e6 0x10c548809b0165) (w 0x10e02880cd02e6 0x1ca46bf404d809a 0xc84025404f814e 0x13e17b8443009e))))))) (q (q (q (q (q (q (w 0x7540c1820902e9 0x1ab414082e10a8a 0x2c343798cc1150a 0x1bb44a6804b0e8e) (w 0xa9c22186991afe 0x3dc02782f7036e 0x10c02680c70006 0x36c02883e707e6)) (q (w 0x10c3948d2a8087 0xf9c1f9804d009e 0x33405980db00a2 0x12e09480a68087) (w 0x110c06d87d502b9 0x10e02180cd07e6 0x110c1f684110cb9 0x1a0413e8676809b))) (q (q (w 0x5542298134809f 0x156218814480a3 0x8f2028c0510259 0x62063c90f0086) (w 0x26f406340cd8a4a 0x5b208bc613019f 0xb1c0aa81651372 0xbb43fc4129818e)) (q (w 0x110c0f3412d85de 0x57e0428a22828b 0x28c360812d0da5 0x8bc1278a8a825b) (w 0x1c17b82f30ab6 0x148c01a417585f2 0xd606680190cf2 0x336038812f02b5)))) (q (q (q (w 0x60e09680dd17b1 0x5f60be856502e5 0x5720ccc3a914d9 0x251a0cec12d1aba) (w 0xae43a241e7841a 0x80e09686e90dea 0x2b0c1c784e50e01 0x1884000820306f2)) (q (w 0x1bfc00b8011068e 0x32d46a281ad0a26 0x2f7c6af81c3196e 0x91432886c50afe) (w 0x1efa008c12d0dd2 0x18ec5ef8011035a 0x494097812b0d3a 0x15fc04d86e90262))) (q (q (w 0x295441940118242 0x31c20b82888407 0x8f60ec8850845f 0x1a82128c7310291) (w 0x88c2c040bb8176 0xae6096859a854f 0x16f2000c12d0001 0x4b43d042e1825a)) (q (w 0xbbe096859685db 0x5c218bc12d145d 0x4b463d4171825a 0xce609687e68667) (w 0x1d121a0c12d06b9 0x4b400a434d825a 0xd4609685a6802b 0x73a06cc12d01b1))))) (q (q (q (q (w 0x4b40b441cf825a 0x5a604185c6825b 0x982025c23f0095 0x12413942618032) (w 0x9611f802484e7 0xb7a1a9c56515dd 0x148c55042df8886 0x31c16b889486ab)) (q (w 0xd6624386a085af 0xc121adc3050e0d 0x7b4315435d858e 0x74649898b082e) (w 0x25d452841ed8d1e 0x6ec2c0435f8032 0x64583818906be 0x29420c4c01903da))) (q (q (w 0x860c48021004e 0x2e2013c09f06f9 0x6411b80210d8e 0x8dc16c802d0dca) (w 0x139204fc14b0032 0x6c42648205015e 0x1daa057c20d16ee 0xd5409a83fd036e)) (q (w 0x138c23f853f0a76 0x114c383870f09ca 0x8c12c817b015e 0x8340f78255148e) (w 0x6dc46189468047 0x13344de83f903aa 0x1b540f7802304b2 0x1c6c00e80190b02)))) (q (q (q (w 0x8e10687070a3e 0x138c3c1853f04c1 0x83401181c9035e 0x1c1c28f871b013e) (w 0x11ac5234023803a 0x8c14c800f035e 0x6436a8237013e 0x1c1c28f871b003a)) (q (w 0x27e1338b348047 0xc3c057c2e10bb5 0x6be0fb8d3e8313 0x1aca0ddc28f0291) (w 0x14e465c41ed908a 0x34f411881350a36 0xbdc2dc82a30afe 0x44209ac00f0602))) (q (q (w 0x1f42055c00f0156 0x15fc118c7811932 0x19f41e381c11346 0xbd417985b90156) (w 0x702055c787001e 0x2ac09a83c70506 0x3c17a82f30b72 0x20cc3b888948157)) (q (w 0x1f3209ac2f505ee 0x68c09a811f155a 0x3c17983c70172 0x6b4545411f8b72) (w 0x2ac00785b905e6 0x8c43c340ab823e 0x47e00c82370032 0x47a09ac7590d85)))))) (q (q (q (q (q (w 0x2ae05585c106ba 0x2aa08fc19714a1 0x65e1588b07001a 0x68e09b89bd11e9) (w 0x1f1a0e0c20d0171 0x1e3a118c1c30942 0xa340a44237835a 0x19fc106823684ab)) (q (w 0x64085828b0a4a 0x522085c4431826 0x9f4609426182a2 0x42e221810b0d2e) (w 0x149414687770cfd 0xa5c0b9810b0516 0x144a085c4430032 0x1b943b98ceb05fe))) (q (q (w 0x1f3c543879904ce 0x62c35f81731336 0xa2c292867f04e6 0x1642141c4430032) (w 0x1e3c10585ff0052 0x19fc14184430362 0x1b7c00c828b0a4a 0xbfc43342838886)) (q (w 0xa3e00c826318ba 0x54408582830291 0x5e413a8d3e8217 0x193436c82b71466) (w 0x524292867f01da 0x54400b861d0d2e 0x110c08580b90032 0x7fc43d86de84eb)))) (q (q (q (w 0x9d414a428383ee 0x193406d80dd0666 0x524292867f01da 0x5c30e8697049a) (w 0x2e4221801902a2 0x110c12681590216 0x110c60986970eb2 0x99c537825c849b)) (q (w 0x2e4076824d1a7e 0xc7c20e42758216 0x72431b83fb17be 0x68c53483d307b2) (w 0x1b7c4dd84dd1662 0x7f40ff82830bfe 0x304c35f857f03ee 0x2e413a844301da))) (q (q (w 0x7f6126810b002e 0xf6465b85350839 0x2cc40d18173058a 0xa0c36f81ab1376) (w 0x99c69f874d03ee 0x3b412686bf0032 0x2e422181fd157a 0x63c6b141ab8216)) (q (w 0x110c0d5825d17fa 0x86407341ab849a 0x5ac05c844300ae 0x63c3e9810b002e) (w 0x124126825d17fa 0x110c0fe8abd00ce 0x15e0d5810b0172 0x15c1338cc51669))))) (q (q (q (q (w 0x42c05c80ed0356 0xd7436d40578886 0x110c00c805701cf 0xa342c786e280af) (w 0x54400c80ed00ae 0x15e221810b0172 0x6402b81110cfd 0xbba02bc1510886)) (q (w 0x252438d40ed8256 0x6428e85230e0e 0xe3c13085ed0e2a 0x42e02b8ac30326) (w 0xde4110842102b5 0xd040f5416b872a 0x73c2d482eb12c6 0xe5420484050862))) (q (q (w 0xe54110816b00ea 0x4b60968158831f 0x19440088221085e 0x63c0fb81f30316) (w 0x1dc03880750172 0x148c1ca816b00ce 0x10bc038812c8023 0x4bc076412d86f6)) (q (w 0x73c2d482eb025a 0x1d438c40ed8812 0x15c130852301da 0x10c432c810b0032) (w 0x60c0ac40ed8442 0x3b41c8834d019a 0x572066c0570216 0x4ac0c1800100ea)))) (q (q (q (w 0xe441a680cd025e 0x336085805701da 0x194c32889490cad 0x44076838f019a) (w 0x147429180570216 0x3502008c01904c2 0x28344d240cd99ca 0xcdc16780cd00ae)) (q (w 0x148c292801104da 0x33607c801904c2 0xe5429282e70d1d 0x2640f889ac81db) (w 0x8141da81c902e6 0x2524277824b1662 0x3b43448ce5042e 0xcdc13680570a46))) (q (q (w 0x6413085250136 0x4406680350886 0xab445c401184c2 0xd61c7801900ae) (w 0x13340e184b702e5 0x26f43a1888b08ee 0x137401a840f07d2 0x1b0c00c857f1292)) (q (w 0x1cdc02b80b900ee 0x1bc407c82cd04ce 0x148c37482730a3a 0x6413085250d02) (w 0x3d201ac0b90022 0x11fc24686ed1a96 0x147437880b9006a 0x1a0429186e904e6))))))))) (q (q (q (q (q (q (q (q (w 0x6413085250022 0x1dcc34c40358886 0x1bb204cc273046e 0x2640fb820d1916) (w 0xd40c5828f04ce 0x148c37482730d86 0x6413085250d02 0x3172008c0110de6)) (q (w 0xd600c818b04ba 0x118c37380550df9 0x460a8801108ca 0xd600b827f0069) (w 0x252202ac7c50171 0x10c469a86250642 0x15c01a861f0c56 0xd7431040358022))) (q (q (w 0xfec47782d48133 0x17a43bc841719ee 0x26400b80f104fe 0x442218019006a) (w 0x11046a5837a806b 0x1ab409886908133 0x54404a8148819b 0x6c40134095806a)) (q (w 0xa74033878f0576 0x4c41858a510462 0x15c14d86a507f6 0x5c078818b04e6) (w 0x64130851d0de2 0x9c00288bc804f 0x2540c582610a3a 0x1600b80350032)))) (q (q (q (w 0xf1c502829702e5 0x1d3c2e340278f8a 0xc42738079022a 0x82c05680b10196) (w 0x2c34660816100be 0xe3c1cb842b002e 0x12640c98ac3033e 0x10041f48415004e)) (q (w 0x15c00c8017000a 0x94c3144005806a 0x6401a80050c3e 0x44430a40058022) (w 0x642928a24804f 0xc600282610442 0x74c161810f0179 0x17d410984e50392))) (q (q (w 0x5c2bf86810d12 0x5440088005004e 0xe5c1ca838f0032 0x6408880570062) (w 0x7fc05c400582a2 0x5e20781568023 0x32e200cc5250375 0x142c04027800a)) (q (w 0x26d402680c68063 0xff400f8ce6806b 0x52200fc005023a 0x12c0a4404d8912) (w 0x14611280508097 0x10c1fb4057836e 0x17e04080b88087 0xffa03cc2130171))))) (q (q (q (q (w 0x25600283fd07ca 0xc3f7831d1441 0x59c07f86068007 0x1b7438483950f12) (w 0x105c14080c7102e 0x12441e8bd5000a 0x1a7a056c6630292 0x2cc292833b01a6)) (q (w 0x188c02486870dd6 0x6b405c40ad815a 0x2f60c880b88163 0x9aa065c3530171) (w 0x250431740d38576 0x291c05c40ed8cfe 0x12410480fc81eb 0x3f663b86f281f3))) (q (q (w 0x42207fca0d0849 0x36c14a4109841a 0x43e3f986a68217 0x4560f1858303c1) (w 0xa7208ec18b14a1 0x43401e815901b6 0x164c346412b83b2 0xdc09587af0d1e)) (q (w 0x1654012857b161a 0x294c10e40378662 0xdcc0c5875900ce 0x9b437886a51736) (w 0x4ae16381490a3a 0x3a43e8822b032d 0x84c33a8b5703de 0x52c34f87610bee)))) (q (q (q (w 0x46434a818b0112 0x3a600280250262 0x17dc0ad806714a5 0x4b616d818b111a) (w 0x1ebc3468c871925 0x181c6608c1c825f 0x56c033806b14a6 0x4b4097818b0296)) (q (w 0x3a6012812b01d2 0x25c42fb80610e69 0x52c34f83470ec2 0x2a400d82b501e2) (w 0x1a5435284310a5e 0x33409881190c7a 0x142bd83730242 0x3a405c807702b6))) (q (q (w 0xcc40958037004a 0xaec04f8088806f 0x1e2a030c6f30d32 0x77c0fc858d1456) (w 0x1dc0a586eb034a 0x10dc21c80610172 0x253437982bb0a5e 0x1ab419886f10d32)) (q (w 0x1a9201bc12b006e 0x62c080408984a6 0x2a614d8b90813f 0x3a609884a10239) (w 0x4ae37888750c3d 0x95207ec0fd0d01 0x31a096c2c7006e 0x147438d812f8286)))))) (q (q (q (q (q (w 0x50c13e810e8287 0x384314410f825a 0x4b636881590e6a 0x117a097c12f0d4d) (w 0x50e0028c6b0752 0x66c37280290a5d 0x1aac37282bb0dc6 0x31a0a8c0370d2e)) (q (w 0x5544dc827702da 0x51c3e3415782ca 0x4bc0a841478106 0xf1c0a385b8825f) (w 0x6a20a3c0050956 0x22520b0c0050632 0x58440c81b71086 0x30ec2fc41678262))) (q (q (w 0x43c0b3815082d7 0x280c288410f825e 0x140a8810f0d2a 0x1404f82a6821f) (w 0x10443b388a2813f 0xc6409580350e6a 0xaec00286c3018e 0x9e4375412b8d32)) (q (w 0x1bc428e809f0256 0x51a04fc6990de6 0x232095c31905be 0x19c3c081df0332) (w 0x1405c838b0652 0xc6416f84010986 0x69437886ad018e 0x55c37580610172)))) (q (q (q (w 0x1a6401b86d7013e 0x1bc407e810f0d5a 0xde08786990d5a 0x522030c0890d31) (w 0x62c05440898a3a 0xba457c80b901e2 0x1bc437683951586 0x23600282c70dae)) (q (w 0x2e464a80890e35 0xb1c12a82c7193a 0x22601b8061011a 0xb1c046c26d0291) (w 0xb1c044808c813f 0x1425087e88113 0x20cc1a7837e8153 0xa240b98a03136a))) (q (q (w 0x22401b851d0de2 0x2972030c1d700c2 0x186030826d058e 0x171a044c337018d) (w 0x8b40eb40fd80f6 0x325438a406180c2 0x14b4087cc9d0172 0x1a8426c86ed0292)) (q (w 0x1602097c0370dbe 0x51e3cc89510302 0xa7a0a8c0050316 0xba405c815101e2) (w 0x15ec34b86a5072a 0x2e4033811c82a3 0x55e1a38c9d06f2 0xe540ab814b0e19))))) (q (q (q (q (w 0x325438741678dc6 0xe5417481570172 0x5440b3814b0af6 0x89c15c85b282db) (w 0x1bc16882d3016a 0x1b7408e80b903fe 0x1ca403380130296 0x59c0b6864d0eb2)) (q (w 0xb6a009c23f02a2 0xeec02e406f8e52 0x10b403880010b9a 0x1c341a3887f06f2) (w 0x1bc0a580e501c6 0xe542bd86570d1a 0xff2000c2db0f22 0x1ca406d84010e3e))) (q (q (w 0x1a1c1a38ac3000a 0xb6c00085210296 0x472000c0130f22 0x36c0a34013914e) (w 0xba405c818b0026 0x4378894d1a96 0x1f0a000c0050af6 0x40a480138296)) (q (w 0x601b8061025e 0x1afc34b832504d5 0x19c06d809480df 0x1c618c875902b2) (w 0x1e1a04ac6a10266 0xe2c19485f700fe 0x2e4174838f073e 0xb7c47281650256)))) (q (q (q (w 0x28c35280c70632 0x1840a540b5800a 0x36c03389b481c7 0x25405a872b0eb2) (w 0x39601b80610002 0x58405c838f0949 0x2d407180e50256 0x40308037012a)) (q (w 0x180403f8780812b 0xe3c1cf83290716 0x4ac00280b905d2 0xc6416f88e502ca) (w 0x25437886ed018e 0x40518061006e 0x2407b407f867e 0xc4da80350406))) (q (q (w 0x2a2001c0050102 0x4b434640359426 0x5841c783a3094a 0x14b401a80030172) (w 0x253409880c71426 0x284c06388e502ca 0x4030803705b6 0x38c3e1814900fe)) (q (w 0xd604281688003 0x1a443568c9d0079 0x45c686ab1aae 0x33403886ac806f) (w 0x601b80010d22 0x88201bc315096d 0x362030c3910872 0x9c42cf8071869a))))))) (q (q (q (q (q (q (w 0x2f0c05c407f80c2 0x2561e380b8810b 0xb72054c18b18b9 0x13205ac2c70002) (w 0xa1437440e38002 0x1f0c05a814a81cb 0x4b603687c2823b 0x143a387bb0611)) (q (w 0x38e08e80e2825f 0x109c002806d0205 0x38e07180b50002 0x407182850e0d) (w 0x2e2009c0b50026 0x42c39440b58956 0x4c15d817701c7 0x109c35286f10262))) (q (q (w 0x132081c00102ee 0x4c4072404d82ee 0x38a072c177009a 0x52428f86e90576) (w 0x40c0728177009a 0x421380010026 0xaec09d401382ee 0x1a02071c155009b)) (q (w 0x20bc18440e58276 0x4c04941038e6a 0x26fc12540018002 0x12344a4838f076a) (w 0x27410240138002 0x36c1f085e319a2 0x103c15683f911ea 0x252412f89bb017e)))) (q (q (q (w 0x4c00280010b8a 0x2009c005054e 0x6bc0d940939292 0x4009881704ce) (w 0x4e049838f137e 0x2da2049c52514b9 0x32545cd409d8222 0xe5438a86a1017f)) (q (w 0x1be03786de8223 0x1a9a088cd4b0222 0x4ee34c811d85ce 0x2e6a087c10f0dd9) (w 0x34c37940e981d2 0x4ec08780e90d86 0x1a02037c11100de 0x27409e82e70126))) (q (q (w 0x1be009817700de 0x1d62049c0c90d2d 0x1c5464a80b90066 0x55c05f870e8067) (w 0x44498409d8296 0x2743724011992a 0x4608e80330022 0x1b0c37980d30dd9)) (q (w 0x1bc08880110d32 0xdd444b40118026 0x4c41ca87150eb2 0xaec0a587b88067) (w 0x24c01980290dca 0x52c34340339a96 0x1a2415d84310b32 0x90c394409d8d1e))))) (q (q (q (q (w 0xff205fc7f30ee6 0x1c3c31584170482 0x1ca406d814b01c2 0x2fc3728005017e) (w 0x5dc019811d013a 0x32043308350813b 0x10e421b89190576 0x52c37584bd0442)) (q (w 0x1bb437380010a56 0x27437986810d32 0x4c03781770066 0x522008c0110002) (w 0x5dc0fa40138516 0x1be19587068067 0x2ddc111409d8066 0xa2c03b80b90b02))) (q (q (w 0x2743ac827b00ce 0x335204ec0050066 0x1a5c1cb85f70d2a 0x1a9c2188221005e) (w 0x1b940118b9a817f 0x17f40f3402384fa 0x1ea412d82e28193 0x33542738d611972)) (q (w 0x32600280c90426 0x34e098888d1736 0x2e2074c6bf03cd 0x34c36e80e9075a) (w 0xc8407182bb0262 0x10c401780e308a6 0x4404e80bf0046 0xd7437440238002)))) (q (q (q (w 0x2fe0118011013b 0x34e1c783970191 0x1b0c30089bb0191 0x1f6079807c81c7) (w 0x56c0908a670219 0x244035816f01ae 0x42c0823501c6 0x2941314091800a)) (q (w 0x1fc30f80f1082e 0x1dcc373864f04ce 0x1dc0d281df03f2 0xbc03e80910172) (w 0x1a6437986d70036 0x2fc0a586eb08a6 0x6e01180010022 0x1cc2011c17706b5))) (q (q (w 0x8c2188149134a 0x2e3a011c0e702ee 0x14394805d01b6 0x6c008802280bb) (w 0x1a9a011c011013a 0x8c0a5407d9a6a 0x1a5c03e86a08123 0x174010814880fb)) (q (w 0x10c449240218e1e 0x2e6c03e81770042 0xa4404402180fa 0x8436e86df0dca) (w 0x6c008809100fa 0x42c0ac40218046 0xce424182ec8053 0x1d4186809880bb)))))) (q (q (q (q (q (w 0x1d402e802880eb 0x88425e8439086e 0x1bb434c86f30576 0x193c3738d4b0dae) (w 0x52c37581770dd2 0x4400d80230042 0x440bb83128037 0x29c0a440218036)) (q (w 0xa66bf81488047 0x55413e804d0039 0x5dc010802906c2 0x72010c01b0022) (w 0x9f441e84a30ad6 0x5dc010802906c2 0xfe2008c01b0022 0x4dc0d189bd058a))) (q (q (w 0x104c093401b800a 0x8619b832e803b 0x343d483231971 0x3492014c005000e) (w 0x178c300804d8596 0x2e40ae806b0e52 0xeba02ecad31582 0x11cc1408a511406)) (q (w 0x16040ea85410a8a 0xfe41fe82a50172 0x1405680db0092 0xebc2b5862a80eb) (w 0x2b40248075082e 0x58c4f9801e80eb 0x105c1408637139a 0x1d4372861d1906)))) (q (q (q (w 0x52c0708249048e 0x88200fc05d01b6 0x17dc10a81b30126 0x10c40a580ad0ec2) (w 0x17634c86970d4e 0x5dc02e801f0291 0x7c40e28a8e803f 0x19c03b80b9041e)) (q (w 0xd1c4a183790c1a 0x52c070870d0c52 0x14b4628839502b2 0x942908791129a) (w 0x52200fc01f0092 0x7e002801f025a 0x1a3a012c0490245 0x52c3438347112e))) (q (q (w 0x7c08c867f0d02 0x176077801f8092 0x3fa027c049009d 0x1a0416383f90772) (w 0x32640028049066e 0x17434081190cee 0x185a00fc049003e 0x105c03383af0eb2)) (q (w 0x36c07080c7136a 0x31c20781d080bb 0x22203ac0050a22 0x1f600f804901de) (w 0x36c4da81190941 0x960128049003e 0xa8c094826f04c9 0x31c024854b0cc6))))) (q (q (q (q (w 0x1f40a480918632 0x1240e64093803e 0x244656801f0126 0x1f603e801f0092) (w 0x1f4024805d0049 0x15c4033815d003e 0x1f40248029019e 0x7e002801f0632)) (q (w 0xbe417e82f311e5 0x17600282a6804b 0x2b203ec5c5022d 0xad461440918aba) (w 0x16c461c821b0bea 0x2443478431097a 0x46434080b9015a 0x7c02580490d12))) (q (q (w 0x293c52540938122 0x47a04cc005071a 0x18bc026820702be 0x7c3ac8067057e) (w 0x12434080930d1e 0x1a0421880910436 0x1a24056868f097a 0x12408c88430092)) (q (w 0x136048801f0096 0x132048c09b0235 0x12a049c01f01f2 0x17cc097409d803e) (w 0x12400f8090815b 0x1a045b887588123 0x17d403380ac817f 0x5c05f8c3902b6)))) (q (q (q (w 0x55433e804f0eb6 0x7c04880b90232 0x12404e804d0126 0x1ff40f14017800a) (w 0x11143b4404f82a6 0x157c1488293009e 0x24668e86d6809f 0x19c03480ad111d)) (q (w 0xebc09f809102b6 0x157c2ac80db0f52 0x24c05c8017009e 0x14024801f009a) (w 0x2e4024804f02b2 0x263c00b801f0126 0x46200bc049002e 0x22c544404d8092))) (q (q (w 0x5243ad868f0b5e 0x7c024809d0d02 0x71a027c0170422 0x20600283a90102) (w 0x17d2026c09d0099 0xe22045c0b91876 0x19c5b883a91422 0x1a3c0458759000a)) (q (w 0x2e404e804d0d02 0x5e00b8049009e 0x12400f831300d9 0x143348005002e) (w 0x12400f8022802f 0x140814017802e 0xc2418887350086 0x19a400b401f800a)))))))) (q (q (q (q (q (q (w 0x8042fb4017800a 0x10e13480748047 0xff2025c1770095 0x141c3404d800a) (w 0x1b600283f8809f 0x1f42045c00508a9 0x143d44091800a 0x27600287548127)) (q (w 0x1972056c00511cd 0x1444d40bf800a 0x38600289c281af 0x1c8a071c005118d) (w 0x1454e40e7800a 0x3ce002860281d3 0x15c207cc0050a21 0x1402940ff800a))) (q (q (w 0x14e0de80b8800b 0x2e2081c1b10171 0x764043410b831a 0x4360f780b8810f) (w 0x2e2087c18b0171 0x7640ca40838106 0x45e4ac80b88223 0x2e208dcb090171)) (q (w 0x1dd405c411d9476 0x48e67a80b8823f 0x1d92093c1450171 0x76460c412983b2) (w 0x4be5bb80b8825b 0x2e2050c0a10171 0x155405c413785ca 0x4f65fc80b88277)))) (q (q (q (w 0x29209fcc650171 0x40405c40a583b2 0x5161b380b88203 0x2e2084c1090171) (w 0x79405c4147866a 0x34e06980b882a3 0x107a0a1c1d90285 0x20405c415383b2)) (q (w 0xd601a80b88103 0x2e2064c0c90171 0x2a405c40038006 0x26604c80b88153) (w 0x205cc12b0171 0xc6c04e412b802e 0x20c0298098813b 0x49c2724053869e))) (q (q (w 0x26626383a10692 0x22e045809d001d 0x1a42040c0790101 0x52a04ec0170022) (w 0xc2c02640198032 0x12f419341278802 0x643ab869e82af 0x199c30b415f8292)) (q (w 0xc6420b840f017e 0x29c16d809d018e 0x42053c23f02be 0x105c06340bf802e) (w 0x2baa075c0eb02bf 0x3ac35586ad019a 0x1acc09580a70096 0x3ae00b86bb0032))))) (q (q (q (q (w 0x18920b0c01905b1 0x318430040bb8176 0xe3c1cf89d30f1a 0x31c00184010326) (w 0x6400b80110632 0x29c11f804b01d6 0x2ee0af80ba8007 0x12c00187150022)) (q (w 0xe075812b002e 0xc64315866701fd 0x3fe36a815f019e 0xf2c3b180af0271) (w 0x2b0c4d284bf065a 0x3fc372808f10fa 0x4ac38786fd1816 0x3ac0ff804b0032))) (q (q (w 0x7fc49881610006 0xe00180eb014e 0x1c5407580bb0255 0x3ac0258003017e) (w 0x6600b8d368007 0x42047c1c1128d 0xc075801700fa 0x224001c12b0096)) (q (w 0x40c0fb836e8097 0x1ba43ac80671262 0x148c34e86b10e0e 0x86a044c331002e) (w 0x12f40bb86e90862 0x1ac434e87070576 0x2d843988523002e 0x392044c0890662)))) (q (q (q (w 0x1a3c15d808902aa 0xc00b86790cee 0x1a3c15d8689018a 0xc00b86790cee) (w 0x2be044814a814f 0x7dc1ed8d310bed 0x2ee34f86a10d4e 0x7a062cb730c89)) (q (w 0x5340a7816f01aa 0x1141a5887f0856 0x7e00b8345119e 0x1b424b8b4d0a8d) (w 0x247c13f80f1082e 0x1140b78972808b 0x3a43f683b706d6 0x31400f80e71812))) (q (q (w 0x3e400b86bb0de6 0x1acc69885f8803f 0x7e00b801f1262 0x5c00f8d530d69) (w 0x7dc0e583db0176 0x3e4083800f028e 0x4ac04480af005a 0x2c4c2f5401f814e)) (q (w 0x17c01a87810f06 0x7c05781070106 0x4ac04480a7005a 0x43201ac04b003f) (w 0xf40878103035e 0x7c01a80a904ce 0xc0c03a404580ba 0x52c05c4089819e)))))) (q (q (q (q (q (w 0x7e022801f006a 0x210430a80fb0ee5 0xc2439484310116 0x4347801d0d02) (w 0x19e433b867d003e 0x7c04c8003002e 0x6025814b00a6 0x17d4347811900b1)) (q (w 0x5c33c801f0102 0x400186870cee 0xd6097801e8003 0x744de80f30611) (w 0xd40418787003b 0x4ac04c802d0d2a 0x30c201ac001003e 0x20c033802d003a))) (q (q (w 0x26409a8001003e 0x7c095812f00ce 0x51a01ac05d006a 0x3a022c01f0382) (w 0x142007c0f9020e 0x2064047404b8372 0x414006822b0096 0x52c022800f00ce)) (q (w 0x7c01a812b005a 0xe0c4a4400f8002 0x4ac24680550056 0x7c000800f021e) (w 0x3e00b81ec8003 0x52c19b80c70625 0x306a00fc00302ee 0x19e434782bb0232)))) (q (q (q (w 0x46158677002e 0x7e001801f0d0e 0x5c015c3050d61 0x612022c177006b) (w 0x419887310a46 0x8e2022c033008a 0x1140a5404b80f6 0x12c2fd808680a3)) (q (w 0x1a5406780430692 0x4ac00f802d0002 0x266416b404b80a2 0xd242fd80870012) (w 0x10c0338135019e 0x4ac00f802d0002 0x33a004c04b00a2 0x59449789a30692))) (q (q (w 0x4ac028800902aa 0xccc0fd81788013 0x10e0b8880703ba 0x1ab434880b711c1) (w 0x5c0668159002e 0x10c410d82bd0086 0x1e1401d86bb097a 0x1acc00786ad020e)) (q (w 0x192c35786b50d62 0xb40bb80170d22 0x2402280010256 0x2dc212400f803e) (w 0x1cc18b8333033a 0x11a42428179022a 0x10c41ac82c1043e 0x1a640ff86a7097a))))) (q (q (q (q (w 0x1a6c34f86a10d3a 0xb6400081770c92 0x146498870e8097 0x562029c27f16b9) (w 0x5ec029862b01ba 0x196401d87630086 0x34ec15b81a50dfa 0x40ff812b0c7a)) (q (w 0xb400b8141191e 0x61408380010256 0x12c00081ff00a2 0x7c0048045001e) (w 0x1c5415d8c1a8077 0xec61387090266 0x24000800f0096 0xee0338088801f))) (q (q (w 0x1a4435486ad0eb2 0x10e007812b002e 0x452022c23b02ad 0x2a4403a817b00ce) (w 0x4095817311e2 0x12e004800f0086 0xb7c044807b0f0d 0x1a5434f86a70046)) (q (w 0x24095801f005a 0x26000804b001e 0x18f2011c4a10111 0x5040058023191e) (w 0x4095802d002e 0x7c00780430012 0x12c007801f05be 0x4ac09980228013)))) (q (q (w 0x2600780090d92 0x24c2007c06f0de5 0x1ce4374875903b6 0xd415d83310a46) (w 0x5dc0008033001e 0x3e004812b00fa 0x95c03640238296 0x8942a28057036e)) (q (w 0x2c3a019ca01137a 0x72c21f8031046a 0x302402089470b9e 0xe84002834b01ae) (w 0x41c3c38033060e 0x40a1802d002e 0x240958023001e 0x35803e))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,13893058606),(1,1523767),(2,936862535705043083),(4,16107823290),(7,13893058675),(8,113262584086593),(9,1035941172181098574),(10,1842015681525440546),(11,1581242),(12,113262180433967),(13,75264524642092372492206195),(14,75264524520495183022940275),(15,13893058742),(16,75264524642085767972610102),(17,15772278970),(18,136355549864131),(19,1769667),(20,16711704758),(21,1035933475599704128),(22,136903090692231),(23,1121522765348323442),(24,250),(25,616566985831185789500005998706),(26,126457730252858),(27,619041051487842783356552708156),(29,1121523314701385743),(30,127005874454574),(31,15704465523),(34,2535598340221989761005131152097314),(36,1581239),(38,14497136790),(39,114363102478534),(47,113809185431598),(48,8389255245),(54,14497235094),(56,15053106169081299042329),(60,132503030603822),(62,136905372786895),(63,309515235881713763414802972697),(65,113809051181102),(66,9150666051479267631150),(68,1121523314701385870),(70,136351656657011),(71,9187564032779745771566),(72,82473171107974),(73,1597590),(74,1040455772025577518),(75,131955221332032),(77,126456051982451),(78,13825949754),(79,16644489331),(80,1080966727187955758),(81,123),(82,8486475143245395574831),(85,94018043199622),(86,9150539939143084458167),(88,12550758446),(89,1917046),(90,113811735502894),(94,1085470326815514670),(95,13825949761),(99,15503917263),(100,5050916746720332653418503626670096),(101,1058448727105191982),(102,105565599039515),(104,43435675926575),(105,5050916746720332540790577576927278),(108,1837537374155505743),(112,127008090022023),(113,1925307),(118,62266395027626501302083638),(119,942135),(122,132502560817198),(126,72543186786529536023511152),(128,132506923089966),(129,15771983918),(131,1053956124540297330),(132,1085493966584332334),(133,127004801294382),(134,96768433111086),(135,127005875298350),(136,126455045472303),(137,15436529779),(139,7158129427602614665262),(141,8670987641421523140654),(142,1085460978416599086),(143,1044962122311065646),(145,102814069145646),(147,10067058759),(148,1035930730914537519),(149,2031802),(150,9187564043226314096687),(155,1062978719843835950),(157,9224430507025914486830),(158,132502561013806),(159,842269897073451054),(161,132505044279343),(162,7158178967747667476526),(164,999542),(165,1925234),(168,9187564043226314006574),(169,127006680727599),(181,7084198292682883686447),(185,15705333875),(186,1040438728856658034),(190,16846184635),(191,8120893520),(193,1841990940970115082),(195,10847144912192706764806),(196,297137347494842347175700660264),(201,720976),(207,753752),(217,1121528813869990002),(224,16174686254),(235,966771),(244,864759855515820096),(272,753744),(279,8855477611153214087283),(281,116010692010099),(286,8486326530504804843567),(290,15436898419),(295,1017928977057505394),(296,1080990362594336880),(298,1117005965473767502),(302,1121499123901980838),(308,136903090839667),(323,136354877857907),(325,1035941171979771982),(355,1007731),(358,136904768422003),(363,1040445323443585139),(366,136354877882483),(372,4501550551667818635311),(376,508966136890007599),(381,7084031653450363699214),(408,1523830),(411,14564114486),(413,1532018),(414,136904768413849),(415,118),(417,113813011087502),(422,1837523629521862681),(427,128656686538890),(433,1085481873164558512),(443,927820691297132582),(553,15705358563),(598,10134085679),(616,7600878282227577479222),(649,7158178974346951868550),(720,93469629595694),(721,43985767284783),(726,3350823),(730,1080969473349263407),(736,1035908187906162790),(738,136905372786883),(739,1080944184179867760),(750,107212048482320),(934,62126769504303),(944,58829979639825),(957,873801142584434822),(960,80273610948698),(961,80273610948732),(962,864771402066083904),(1006,7584022545),(1038,1126029114626760843),(1039,1126029114626662539),(1094,5301813265),(1098,127007687565462),(1108,127007485812883),(1111,8892267471974620553352),(1171,132505983885488),(1176,68723839295536),(1187,9187564032779745771696),(1195,15704481907),(1228,1237006),(1245,1085484072456175761),(1246,136903761952962),(1263,127558852821199),(1295,14497112087),(1335,91812442529806),(1352,127008761307302),(1365,127008760782983),(1369,1121528813870399654),(1376,5301985302),(1377,7584022607),(1388,6936818044912077586578),(1414,1278045),(1415,475425800392079190192571941004),(1416,6936818044912077586583),(1434,4362567736),(1438,131957033476281),(1456,1053968764628787306),(1459,563012083009462289),(1461,62129386946608),(1534,102816686727315),(1540,114363102478478),(1563,26391433527313),(1566,481920898216353809),(1573,3154296849),(1580,123617277192009961460531234),(1588,16107126902),(1618,16643981405),(1620,16643981400),(1640,136905372786877),(1673,481935193209880623),(1690,68727060783183),(1693,4362567728),(1695,4362534960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577775 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1c3c61e80050c1d 0x5aa021c6bb0f06 0xe843568785000a 0x50c01a81070066) (w 0xb4004800f0046 0x5c000812b003e 0x18040fb8c368097 0x1e040d28005128e)) (q (w 0x161d083070dd6 0x19c0fb83631811 0x1461d0815b1262 0x12c02881310009) (w 0x41c01983a10086 0xb400b8023006a 0x40a1812b003e 0x2403e800f0012))) (q (q (w 0x1605f80018256 0x5c00082fb0d55 0x3e0f486ba8013 0x400b8011012d) (w 0x1acc0358008803f 0x400b86ab0bf2 0x8e00080188013 0x9fc20b80a504c5)) (q (w 0x244dd80c88067 0x114c06980cd111a 0xcc4291814b005e 0x5c35586790d62) (w 0x7c09580010006 0x140114009800a 0x272004c0090047 0xf433c402f8002)))) (q (q (q (w 0x5ca01ac003002e 0x8408f810f0202 0x1234001802f006a 0x1840384003803e) (w 0x2400c80028043 0xe00280010256 0x7c0d981c1003d 0x2409580030046)) (q (w 0x1aa400080108007 0x1594000c003002e 0x160da80008007 0x2004c1bf0001) (w 0xabc00040118556 0x661598000802f 0x200fc2a90001 0x8a400040238162))) (q (q (w 0xd61508000805f 0x2021c2c90001 0xcec000404b849e 0x14e071800080a3) (w 0x202acb110001 0x46c000405795b2 0x176091800080b3 0x2037c1290001)) (q (w 0x1dec000407197fa 0x1d6050800080e7 0x2040c1370001 0x4fc000408784ba) (w 0x25e05e80008117 0x204cc1450001 0x144c000409d8212 0x2960ba80008143))))) (q (q (q (q (w 0x2053c17d0001 0x207402c40018196 0x26c63440a98006 0x26e04e8051058e) (w 0x4ec05081d30021 0x40c001809b016a 0x2008c2450102 0x4402c80a9103e)) (q (w 0x2cc0288003048a 0x172000c051050e 0x2d9c302401180be 0x2d8438386b10022) (w 0x52402980490a46 0x23a008c075058e 0x16600e83070742 0x2642e0808301e9))) (q (q (w 0x75c2918059005a 0x4604d80010022 0xa2c3748d350e0d 0xb1c03a81490a46) (w 0xdc202cc09b0022 0xeac2668063124e 0x22c1ab85c1003a 0x1ba43b0860500f2)) (q (w 0x148c1458b61012e 0x4029805903ae 0x602880110136 0xc2008c09f00a1) (w 0x44042801d814e 0x8c09e40598002 0x40088059021e 0x1a3c07686808023)))) (q (q (q (w 0x1a0202cc5250d0e 0x176344868f09a2 0x3da02cc0590291 0x225202fc2d7045e) (w 0x10c00f80550466 0x67a031c0230002 0x40638b0d0802 0x10c02b406380c6)) (q (w 0x53c215819e80af 0x1b44de840100ca 0x8cc06080430022 0x15c021801f00aa) (w 0x14c02c401f8046 0x7e03182c7003e 0x14c0b988a900bd 0x162021c01f0002))) (q (q (w 0xb1c021805300e6 0x74555401f803e 0x8c00f810b0b42 0x45a00fc0510002) (w 0x70400d80550186 0x1440b9815119a2 0x4400f800100a6 0x99c69f803c803f)) (q (w 0x21c011810d03ee 0x7c000810f0022 0x232008cac10003 0x14c0b9805d025a) (w 0x1a3c2a681130002 0x3bc19b80c701de 0x36c093401f8226 0xe545608ac30b46)))))) (q (q (q (q (q (w 0x99c53780868047 0x1400c403d8e9a 0x8c35540058006 0x622011c6b50033) (w 0xf2c25f81a1065a 0x64c11082f116d6 0x1c3437d83950e9a 0x7fc4ab81490a3a)) (q (w 0x3a021c25508ce 0x1dc01e400f8092 0x1143a6403d83fe 0x3a022c1ff1a76) (w 0x11436e400f807a 0x193437280490d56 0x3c000852b08ce 0x3e0298001003e))) (q (q (w 0x148c32880450e0d 0x8c4ab814916c2 0x7c024852b001e 0x62007c0530002) (w 0xb744ab80490086 0x255c000801f001e 0x11cc043400f80a6 0x1894026827f067a)) (q (w 0x1bdc06c834d0802 0x12459a86b48033 0x6407886248047 0x18437b80d9069a) (w 0x6462c80228033 0x7e438a86530dee 0x1b7c00080490d6a 0x3c4239804c8047)))) (q (q (q (w 0x1892021c417067a 0x99c043804300fe 0x1bdc00081f90046 0x1ad438a86df0ca6) (w 0x5400c40238092 0x1b7c32980010046 0x664ab82510e2a 0x3c00c803f0e25)) (q (w 0xdda007c053003e 0x96400d81f70432 0x1234559817b059a 0x3c00f805302e6) (w 0x124015400f8002 0x69c0f1401992ae 0x37c2d68183030e 0x1dc56081f90042))) (q (q (w 0x6c00a80208037 0x1c1c25680330c42 0x2d8429186510dea 0x4c029823f03ae) (w 0x3c02989570032 0xda007c01f0002 0x34400b8345056a 0x134048830b0012)) (q (w 0x32940cf840101c2 0x36c0908005005e 0x1dc0018ac102b6 0x147438d857b0002) (w 0xc2c68986f08007 0x32940cf8401009a 0xc386801101b6 0x7c00781d70a3a))))) (q (q (q (q (w 0x14c01f40038002 0xe001800f0dc6 0xc007828703ad 0x1e1403d85f88007) (w 0x100459e80710fba 0x31c04489df0d6a 0xb402486b100fa 0x29bc54840058a46)) (q (w 0x40ff80098002 0x3f2007c173000a 0x2459e85b500e2 0x3c063808913be) (w 0x5cc01680490002 0xc029833f0076 0x26001807d003e 0x99c007c111010d))) (q (q (w 0x5cc00287010e9a 0xb4291800100a6 0xcfc0048003003e 0x461d488ae800b) (w 0x18ec01a805b161d 0x36c0908125047a 0x443028c4b02b6 0x170401886e90092)) (q (w 0x2c3a009c02d00de 0x49411e863b006a 0x1814625815b01b6 0x4c023804100f6) (w 0x1ba4024827f0072 0xb4000806f0b82 0x4430240138062 0x4c01c806700d2)))) (q (q (q (w 0x9a4002800f04fe 0x148c004806f0b82 0xc0168001067e 0x10046544001803e) (w 0x419f851d018e 0x28c00082dd0006 0x10040bf400180a2 0x1600380008007)) (q (w 0x2003c2fd0001 0xbcc000400985ee 0x461808000801f 0x2005c00b0001) (w 0xbd4000400d801a 0x1400680aa8027 0xa401240158016 0x3c00e8001012a))) (q (q (w 0x1b0c2ab80a4802f 0xc36840198002 0xe5411f8029004e 0xf436840038002) (w 0x19f402486a905d2 0x171c35f83950006 0x2c00680010032 0x19f2001c017000a)) (q (w 0x2429185270096 0xcfc005c001003a 0xe00080030d8a 0x42e280ad02a5) (w 0x240088007001e 0x2608e85dc800f 0x1c362800b0291 0x1e00080a30006))))))) (q (q (w 0x2e00089990125 0x1afc033806b0011 0x5400280010006 0xd0c001c0070016) (w 0x13a002c013001e 0xe0098003001e 0xa002c0670009 0x100450f4003871e)) (q (w 0x14000819302ba 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h16 h31 h48 h55 h79 h84 h86 h95 h107 h109 h112 h119 h123 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577775 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1192,Z2223,(R Z3908 u109 109)⟩,⟨Z336,Z1439,Z2652,(R Z4040 u109 109)⟩,⟨Z596,(R u98 Z1732 98),Z2957,Z4154⟩,⟨Z934,Z1988,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z934⟩⟩,⟨⟨(R u65 Z125 65),Z1239,Z2285,Z3934⟩,⟨Z397,Z1480,(R (R Z2722 u55 55) u181 181),Z4061⟩,⟨Z618,Z1795,(R u63 Z3025 63),Z618⟩,⟨(R u18 Z985 18),Z2040,Z3357,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1350,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3958⟩,⟨(R u65 Z440 65),Z1513,Z2761,(R Z4083 u109 109)⟩,⟨Z711,(R u98 Z1841 98),(R (R Z3118 u123 123) u128 128),Z711⟩,⟨(R Z1075 u81 81),Z2100,Z3637,(R Z1075 u81 81)⟩⟩,⟨⟨Z288,(R Z1391 u123 123),(R u34 (R u18 Z2557 18) 34),Z4020⟩,⟨(R u15 Z518 15),(R Z1653 u95 95),(R (R Z2906 u119 119) u128 128),Z4111⟩,⟨Z814,(R u98 Z1936 98),(R u127 Z3161 127),Z814⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2163 98),Z3823,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u86 Z1210 86),(R u48 Z2241 48),Z3914⟩,⟨(R Z348 u79 79),(R (R Z1446 u84 84) u90 90),Z2671,Z4046⟩,⟨Z604,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2961 u123 123),Z4158⟩,⟨Z960,(R Z2008 u119 119),(R u63 Z3268 63),Z960⟩⟩,⟨⟨(R u65 Z129 65),Z1273,(R (R Z2302 u47 47) u173 173),Z3938⟩,⟨Z401,(R Z1494 u95 95),Z2733,Z4066⟩,⟨(R u15 Z630 15),(R u34 Z1810 34),(R Z3042 u43 43),(R u15 Z630 15)⟩,⟨Z1043,Z2047,Z3495,Z1043⟩⟩,⟨⟨(R u65 Z232 65),Z1361,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u176 176),Z3985⟩,⟨(R u65 Z449 65),(R u86 Z1534 86),(R u86 Z2783 86),Z4096⟩,⟨Z719,Z1881,(R (R Z3122 u123 123) u128 128),Z719⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u34 Z2125 34),Z3697,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u15 Z308 15),Z1399,Z2603,Z4026⟩,⟨Z541,(R (R Z1657 u95 95) u128 128),(R Z2911 u128 128),(R Z4127 u109 109)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1943 98),Z3184,(R (R Z825 u79 79) u112 112)⟩,⟨Z1161,(R u107 Z2201 107),Z3854,Z1161⟩⟩⟩,⟨⟨⟨Z88,Z1217,(R u107 Z2253 107),Z3918⟩,⟨Z353,Z1466,Z2681,Z4050⟩,⟨Z608,(R u107 Z1777 107),Z2966,Z4162⟩,⟨(R (R Z964 u81 81) u84 84),(R u48 Z2013 48),(R u63 (R u48 Z3272 48) 63),(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨Z172,(R (R Z1282 u81 81) u90 90),(R u48 Z2332 48),Z3945⟩,⟨Z405,Z1498,(R Z2747 u119 119),Z4073⟩,⟨(R u15 Z634 15),(R u98 Z1827 98),Z3079,(R u15 Z634 15)⟩,⟨(R u86 Z1053 86),(R Z2059 u112 112),Z3553,(R u86 Z1053 86)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1366 u31 31) u155 155),Z2499,Z4005⟩,⟨Z463,Z1617,(R (R Z2880 u55 55) u184 184),Z4100⟩,⟨Z723,(R Z1899 u109 109),(R u63 Z3127 63),Z723⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u98 Z2148 98),Z3726,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u15 Z315 15),Z1406,Z2624,Z4031⟩,⟨(R u107 Z548 107),(R u34 (R u1 Z1669 1) 34),Z2943,(R Z4131 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1955,(R Z3199 u190 190),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u107 Z2209 107),Z3898,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u86 Z1224 86),Z2265,Z3925⟩,⟨Z388,(R (R Z1471 u31 31) u157 157),(R (R Z2697 u84 84) u114 114),(R Z4055 u109 109)⟩,⟨Z614,(R u107 Z1789 107),(R (R (R Z3016 u90 90) u114 114) u126 126),(R Z4166 u126 126)⟩,⟨(R Z969 u81 81),Z2021,Z3318,(R Z969 u81 81)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u18 Z1297 18),(R u48 Z2343 48),(R Z3951 u109 109)⟩,⟨(R u1 Z424 1),Z1503,(R Z2752 u119 119),Z4077⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1837 98),Z3111,(R (R Z667 u79 79) u109 109)⟩,⟨Z1063,Z2064,Z3613,Z1063⟩⟩,⟨⟨Z277,Z1375,(R (R Z2537 u81 81) u114 114),(R Z4015 u126 126)⟩,⟨(R (R Z510 u66 66) u90 90),(R (R (R Z1631 u16 16) u31 31) u160 160),Z2897,Z4106⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1905,(R u63 Z3137 63),(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1129,(R u98 Z2157 98),Z3774,Z1129⟩⟩,⟨⟨Z329,Z1418,(R (R Z2642 u119 119) u123 123),Z4035⟩,⟨Z565,(R u98 (R u65 Z1695 65) 98),Z2947,Z4147⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R (R Z1982 u47 47) u55 55) u167 167),(R u63 Z3233 63),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1187,(R (R u107 Z2219 107) u123 123),Z3903,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1199,(R u48 Z2235 48),Z3910⟩,⟨Z342,(R (R Z1441 u84 84) u90 90),Z2653,Z4042⟩,⟨Z597,(R u98 Z1735 98),Z2958,Z4155⟩,⟨Z935,Z1991,(R u63 Z3265 63),Z935⟩⟩,⟨⟨(R u65 Z126 65),Z1248,(R (R Z2297 u47 47) u173 173),Z3935⟩,⟨Z398,Z1490,(R (R Z2724 u55 55) u181 181),Z4062⟩,⟨(R u15 Z621 15),Z1799,(R u63 Z3029 63),(R u15 Z621 15)⟩,⟨Z1023,Z2041,Z3422,Z1023⟩⟩,⟨⟨(R u65 Z225 65),Z1351,(R u127 (R u107 Z2425 107) 127),Z3959⟩,⟨(R u65 Z443 65),Z1516,Z2767,(R Z4084 u109 109)⟩,⟨Z712,Z1850,(R (R Z3119 u123 123) u128 128),Z712⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u107 Z2106 107),Z3639,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z4021⟩,⟨(R u15 Z524 15),(R (R Z1654 u95 95) u128 128),(R (R Z2907 u119 119) u128 128),Z4112⟩,⟨Z815,(R u98 Z1937 98),(R u127 Z3163 127),Z815⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u107 Z2197 107),Z3848,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u86 Z1211 86),(R u48 Z2242 48),Z3915⟩,⟨(R Z350 u79 79),Z1447,Z2673,Z4047⟩,⟨Z605,Z1746,(R Z2962 u123 123),Z4159⟩,⟨Z961,(R Z2009 u119 119),(R u63 Z3269 63),Z961⟩⟩,⟨⟨(R u65 Z130 65),Z1274,Z2329,(R Z3939 u126 126)⟩,⟨Z402,(R Z1495 u95 95),Z2743,Z4067⟩,⟨(R u15 Z631 15),(R u34 Z1811 34),Z3071,(R u15 Z631 15)⟩,⟨(R Z1048 u22 22),Z2053,Z3496,(R Z1048 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1362 u31 31) u155 155),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u176 176),Z3987⟩,⟨(R u65 Z450 65),(R u86 Z1540 86),(R u86 Z2789 86),Z4097⟩,⟨Z720,Z1882,Z3124,Z720⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u34 Z2128 34),Z3703,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u15 Z309 15),Z1400,(R (R Z2616 u55 55) u179 179),Z4028⟩,⟨(R u107 Z542 107),(R u34 (R u1 Z1663 1) 34),Z2912,(R Z4128 u109 109)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1944 98),Z3186,(R (R Z826 u79 79) u112 112)⟩,⟨Z1167,(R u107 Z2203 107),Z3866,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1218,(R u107 Z2257 107),Z3922⟩,⟨Z381,Z1467,Z2690,Z4051⟩,⟨Z610,Z1778,Z2978,Z4163⟩,⟨(R (R Z965 u81 81) u84 84),(R u48 Z2016 48),(R u63 Z3273 63),(R (R Z965 u81 81) u84 84)⟩⟩,⟨⟨Z174,(R (R Z1285 u81 81) u90 90),(R u48 Z2333 48),Z3946⟩,⟨(R u1 Z417 1),(R Z1499 u95 95),(R Z2748 u119 119),Z4074⟩,⟨Z650,(R u98 Z1828 98),Z3081,Z650⟩,⟨(R u86 Z1057 86),(R Z2061 u112 112),Z3560,(R u86 Z1057 86)⟩⟩,⟨⟨Z244,(R (R Z1367 u31 31) u155 155),Z2512,Z4009⟩,⟨Z486,(R (R Z1628 u31 31) u160 160),(R (R Z2881 u55 55) u184 184),(R Z4101 u126 126)⟩,⟨(R u15 Z735 15),(R Z1900 u109 109),(R u63 Z3128 63),(R u15 Z735 15)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u98 Z2151 98),Z3729,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u15 Z317 15),Z1407,Z2630,Z4032⟩,⟨(R u107 Z554 107),(R u98 (R u65 Z1689 65) 98),Z2944,(R (R Z4132 u109 109) u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1958,(R Z3200 u190 190),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u107 Z2211 107),Z3900,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1228,Z2269,Z3927⟩,⟨Z394,(R (R Z1473 u31 31) u157 157),(R (R Z2699 u84 84) u114 114),Z4057⟩,⟨Z615,(R u107 Z1790 107),(R (R (R Z3017 u90 90) u114 114) u126 126),(R Z4167 u126 126)⟩,⟨(R u18 Z972 18),(R u48 Z2025 48),Z3325,(R u18 Z972 18)⟩⟩,⟨⟨Z194,(R u18 Z1299 18),(R u48 Z2345 48),Z3955⟩,⟨(R u1 Z426 1),Z1504,Z2753,(R Z4078 u126 126)⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1838 98),Z3112,(R (R Z668 u79 79) u109 109)⟩,⟨Z1064,(R Z2088 u43 43),Z3632,Z1064⟩⟩,⟨⟨(R u86 Z281 86),Z1381,(R (R Z2538 u81 81) u114 114),Z4017⟩,⟨Z512,Z1643,Z2898,Z4108⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1910 34),(R u63 Z3138 63),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1132,(R u98 Z2158 98),Z3799,Z1132⟩⟩,⟨⟨Z330,Z1426,(R (R Z2645 u119 119) u123 123),Z4036⟩,⟨Z575,(R u34 (R Z1729 u2 2) 34),Z2948,Z4149⟩,⟨Z917,(R (R (R Z1983 u47 47) u55 55) u167 167),(R u63 Z3237 63),Z917⟩,⟨Z1189,(R (R u107 Z2220 107) u123 123),Z3904,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1200,(R u48 Z2236 48),Z3912⟩,⟨Z345,(R (R Z1442 u84 84) u90 90),Z2654,Z4044⟩,⟨Z598,(R u98 Z1736 98),(R Z2959 u123 123),Z4156⟩,⟨Z936,Z1993,(R u63 Z3266 63),Z936⟩⟩,⟨⟨(R u65 Z127 65),Z1251,(R (R Z2299 u47 47) u173 173),Z3936⟩,⟨Z399,Z1491,(R (R Z2726 u55 55) u181 181),Z4063⟩,⟨(R u15 Z622 15),(R u34 Z1801 34),(R u63 Z3031 63),(R u15 Z622 15)⟩,⟨Z1038,Z2043,Z3488,Z1038⟩⟩,⟨⟨(R u65 Z227 65),Z1356,(R u48 Z2446 48),(R Z3960 u126 126)⟩,⟨(R u65 Z446 65),(R u86 Z1528 86),(R Z2778 u22 22),Z4092⟩,⟨Z713,Z1852,(R (R Z3120 u123 123) u128 128),Z713⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z2115 u109 109),Z3641,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z4022⟩,⟨(R u15 Z529 15),(R (R Z1655 u95 95) u128 128),(R (R Z2909 u119 119) u128 128),(R Z4113 u126 126)⟩,⟨Z817,(R u98 Z1938 98),(R u127 Z3165 127),Z817⟩,⟨Z1156,(R u107 Z2198 107),Z3849,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u86 Z1212 86),(R Z2247 u43 43),Z3916⟩,⟨(R Z351 u79 79),Z1455,Z2678,Z4048⟩,⟨Z606,Z1765,(R Z2964 u123 123),Z4160⟩,⟨Z962,(R Z2010 u119 119),(R u63 (R u48 Z3270 48) 63),Z962⟩⟩,⟨⟨Z139,Z1277,(R u48 Z2330 48),Z3943⟩,⟨Z403,(R Z1496 u95 95),Z2744,(R Z4069 u109 109)⟩,⟨(R u15 Z632 15),(R u34 Z1813 34),Z3074,(R u15 Z632 15)⟩,⟨(R u86 Z1051 86),Z2056,Z3506,(R u86 Z1051 86)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1363 u31 31) u155 155),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u176 176),Z3993⟩,⟨(R u65 Z452 65),(R (R Z1549 u90 90) u126 126),(R u86 Z2795 86),Z4098⟩,⟨Z721,Z1888,(R u63 Z3125 63),Z721⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u34 Z2131 34),Z3706,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z310,Z1401,(R (R Z2620 u55 55) u179 179),Z4029⟩,⟨Z546,(R u34 (R u1 Z1666 1) 34),Z2922,(R Z4129 u109 109)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1948 98),Z3187,(R (R Z827 u79 79) u112 112)⟩,⟨(R Z1176 u95 95),(R u107 Z2205 107),Z3868,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u86 Z1222 86),(R u107 Z2258 107),Z3923⟩,⟨Z384,(R (R Z1469 u31 31) u157 157),(R (R Z2695 u84 84) u114 114),Z4052⟩,⟨Z611,(R u107 Z1780 107),Z2989,(R Z4164 u126 126)⟩,⟨(R (R Z966 u81 81) u84 84),(R u48 Z2019 48),(R u63 (R u48 Z3274 48) 63),(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨Z185,(R (R Z1286 u81 81) u90 90),Z2339,Z3948⟩,⟨(R u1 Z420 1),Z1500,(R Z2749 u119 119),Z4075⟩,⟨Z652,(R u98 Z1829 98),(R Z3094 u188 188),Z652⟩,⟨(R u86 Z1058 86),(R Z2062 u112 112),Z3561,(R u86 Z1058 86)⟩⟩,⟨⟨Z275,Z1369,Z2513,Z4011⟩,⟨Z498,(R (R (R Z1629 u16 16) u31 31) u160 160),(R (R Z2883 u55 55) u184 184),(R Z4102 u126 126)⟩,⟨(R (R (R (R u15 Z745 15) u16 16) u31 31) u143 143),(R Z1903 u109 109),(R u63 Z3135 63),(R (R (R (R u15 Z745 15) u16 16) u31 31) u143 143)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u98 Z2152 98),Z3756,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u15 Z318 15),Z1411,Z2636,(R Z4033 u126 126)⟩,⟨(R u107 Z558 107),(R u98 (R u65 Z1692 65) 98),Z2945,Z4141⟩,⟨(R u18 (R u1 Z838 1) 18),Z1962,(R Z3201 u190 190),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u107 Z2214 107),Z3901,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1233 u84 84),(R Z2275 u112 112),Z3928⟩,⟨Z395,Z1478,Z2700,Z4059⟩,⟨Z616,Z1791,(R u63 Z3019 63),Z616⟩,⟨(R u18 Z974 18),(R u48 Z2028 48),Z3327,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1303 18),(R (R (R Z2376 u109 109) u112 112) u126 126),Z3956⟩,⟨(R u65 Z434 65),Z1507,Z2755,Z4079⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1839 98),Z3113,(R (R Z670 u79 79) u109 109)⟩,⟨Z1065,(R u107 Z2093 107),Z3633,Z1065⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z1389 u95 95) u123 123),(R (R Z2539 u81 81) u114 114),Z4018⟩,⟨(R u15 Z513 15),Z1644,Z2901,Z4109⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1922 34),(R u63 Z3139 63),(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2160 98),Z3800,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z332,Z1427,(R (R Z2646 u119 119) u123 123),Z4037⟩,⟨(R (R Z587 u16 16) u140 140),(R u98 Z1730 98),Z2955,(R Z4151 u126 126)⟩,⟨Z922,(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R u63 (R (R (R Z3247 u31 31) u47 47) u55 55) 63) u191 191),Z922⟩,⟨Z1190,(R (R u107 Z2221 107) u123 123),Z3905,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1202,(R u48 Z2240 48),Z3913⟩,⟨(R Z347 u79 79),(R (R Z1444 u84 84) u90 90),Z2665,Z4045⟩,⟨Z603,(R u98 Z1739 98),(R Z2960 u123 123),(R Z4157 u126 126)⟩,⟨Z941,(R Z2005 u119 119),(R u63 (R u48 Z3267 48) 63),Z941⟩⟩,⟨⟨(R u65 Z128 65),Z1259,(R (R Z2300 u47 47) u173 173),Z3937⟩,⟨Z400,Z1492,Z2732,(R Z4064 u126 126)⟩,⟨Z628,(R u34 Z1802 34),(R u63 Z3036 63),Z628⟩,⟨Z1039,Z2044,Z3489,Z1039⟩⟩,⟨⟨(R u65 Z231 65),Z1357,(R (R u48 (R Z2456 u47 47) 48) u176 176),Z3983⟩,⟨(R u65 Z447 65),Z1529,Z2782,Z4094⟩,⟨Z718,Z1866,(R Z3121 u123 123),Z718⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2117,Z3642,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨Z300,Z1394,Z2594,(R Z4024 u109 109)⟩,⟨(R Z536 u43 43),(R (R Z1656 u95 95) u128 128),(R (R Z2910 u119 119) u128 128),(R Z4125 u109 109)⟩,⟨Z820,(R u98 Z1942 98),(R (R Z3175 u109 109) u126 126),Z820⟩,⟨Z1158,(R u107 Z2200 107),Z3850,Z1158⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1216,(R u107 Z2252 107),(R Z3917 u126 126)⟩,⟨(R Z352 u79 79),Z1457,Z2679,(R Z4049 u126 126)⟩,⟨Z607,(R Z1770 u43 43),Z2965,(R Z4161 u126 126)⟩,⟨Z963,Z2011,(R u63 Z3271 63),Z963⟩⟩,⟨⟨(R Z164 u2 2),Z1280,(R u48 Z2331 48),Z3944⟩,⟨Z404,(R Z1497 u95 95),Z2746,Z4071⟩,⟨(R u15 Z633 15),(R u98 Z1826 98),Z3075,(R u15 Z633 15)⟩,⟨(R u86 Z1052 86),(R Z2058 u112 112),Z3517,(R u86 Z1052 86)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1364 u31 31) u155 155),Z2488,(R Z3997 u109 109)⟩,⟨Z455,Z1606,Z2859,Z4099⟩,⟨Z722,Z1894,(R u63 Z3126 63),Z722⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u98 Z2145 98),Z3725,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u15 Z314 15),Z1404,Z2623,Z4030⟩,⟨(R u107 Z547 107),(R u34 (R u1 Z1668 1) 34),(R Z2934 u185 185),(R Z4130 u109 109)⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1949 98),(R Z3198 u190 190),(R (R Z828 u79 79) u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u107 Z2207 107),Z3895,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u86 Z1223 86),(R u107 Z2259 107),Z3924⟩,⟨Z386,(R (R Z1470 u31 31) u157 157),(R (R Z2696 u84 84) u114 114),Z4053⟩,⟨Z613,(R u107 Z1781 107),Z2994,Z4165⟩,⟨(R (R Z967 u81 81) u84 84),(R u48 Z2020 48),Z3317,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u18 Z1290 18),(R u48 Z2341 48),Z3949⟩,⟨(R u1 Z421 1),Z1501,(R Z2750 u119 119),Z4076⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1836 98),(R Z3096 u188 188),(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 Z1059 86),(R Z2063 u112 112),Z3582,(R u86 Z1059 86)⟩⟩,⟨⟨(R u86 Z276 86),Z1370,Z2525,Z4013⟩,⟨(R (R Z509 u66 66) u90 90),(R (R (R Z1630 u16 16) u31 31) u160 160),(R (R Z2884 u55 55) u184 184),(R Z4104 u109 109)⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R Z1904 u109 109),(R u63 Z3136 63),(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143)⟩,⟨(R u86 Z1126 86),(R u98 Z2154 98),Z3773,(R u86 Z1126 86)⟩⟩,⟨⟨(R u15 Z320 15),Z1413,(R (R Z2641 u119 119) u123 123),Z4034⟩,⟨(R Z559 u79 79),(R u98 (R u65 Z1694 65) 98),Z2946,Z4145⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1979 u47 47) u55 55) u167 167),(R u63 Z3232 63),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,(R (R u107 Z2217 107) u123 123),Z3902,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1235,Z2284,(R Z3930 u109 109)⟩,⟨Z396,Z1479,(R (R Z2721 u55 55) u181 181),Z4060⟩,⟨Z617,(R u107 Z1792 107),(R u63 Z3023 63),Z617⟩,⟨(R u18 Z981 18),(R u48 Z2031 48),Z3328,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1341,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3957⟩,⟨(R u65 Z437 65),Z1510,Z2756,Z4080⟩,⟨Z701,(R u98 Z1840 98),Z3117,Z701⟩,⟨Z1069,(R u107 Z2094 107),Z3635,Z1069⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z4019⟩,⟨(R u15 Z517 15),Z1649,Z2904,Z4110⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1932 98),(R u63 Z3140 63),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2161 98),Z3813,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z333,Z1430,Z2647,Z4038⟩,⟨Z594,(R u98 Z1731 98),Z2956,Z4153⟩,⟨Z924,Z1985,(R u127 Z3255 127),Z924⟩,⟨Z1191,(R (R u107 Z2222 107) u123 123),Z3906,Z1191⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
