import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2577855 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (lf 127004935774343) (lf 14027399305) (lf 1941613)) (node (node (lf 43431850270727) (lf 113260167282716) (lf 43431850270727) (lf 43431850270727)) (lf 1433647) (lf 53331750412305) (lf 139104664576213)) (node (node (lf 954862087519248530) (lf 102266795671606) (lf 954862087519248530) (lf 954862087519248530)) (lf 4094074901) (lf 794713) (lf 3359007)) (node (node (lf 6862900449933387776138) (lf 15704342629) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 103916399665309) (lf 1585320401457315920) (lf 3178833))) (node (node (node (lf 1543626759) (lf 3441023) (lf 1543626759) (lf 1543626759)) (lf 15637749927) (lf 129207314784459) (lf 9298240007368016167116)) (node (node (lf 96216999387271) (lf 119857371365406) (lf 96216999387271) (lf 96216999387271)) (lf 96768768688270) (lf 941365585509941392) (lf 2072701)) (node (node (lf 100615582834835) (lf 12483076154) (lf 100615582834835) (lf 100615582834835)) (lf 12416639143) (lf 12765570287955625000986) (lf 3326251)) (node (node (lf 1288081172555055118) (lf 138554572243056) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 680003) (lf 1941733) (lf 3440987))) (node (node (node (lf 7305658333200028598407) (lf 9664462864) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218878664843) (lf 14027432139) (lf 132506789224625)) (node (node (lf 1187857) (lf 1597603) (lf 1187857) (lf 1187857)) (lf 97318524526737) (lf 1089987672217763986) (lf 3129438)) (node (node (lf 7969822186296669536392) (lf 15705071722) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064487963) (lf 68725718605901) (lf 3506487)) (node (lf 417827) (lf 1876181) (lf 127008828350631) (lf 3359079))) (node (node (node (lf 13624254603) (lf 113259898847256) (lf 13624254603) (lf 13624254603)) (lf 7315234859) (lf 12322848423588720590862) (lf 16443662515)) (node (node (lf 3422773267) (lf 16912449571) (lf 3422773267) (lf 3422773267)) (lf 63225610002451) (lf 6376071251) (lf 3211529)) (node (node (lf 87421711769747) (lf 14630559834) (lf 87421711769747) (lf 87421711769747)) (lf 102816283967642) (lf 995415378645057692) (lf 3178821)) (node (lf 1026919682631073954) (lf 927851487757353094) (lf 1925227) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 50033081294923) (lf 68726792478797)) (node (node (lf 25840603750411) (lf 126454307012636) (lf 25840603750411) (lf 25840603750411)) (lf 25841409253391) (lf 62128917192777) (lf 1135041812513980596)) (node (node (lf 17044108140551) (lf 12214599734) (lf 17044108140551) (lf 17044108140551)) (lf 16443154611) (lf 6510288981) (lf 3490079)) (node (node (lf 51129237069837) (lf 16241279077) (lf 51129237069837) (lf 51129237069837)) (lf 139100906021021) (lf 106994141352965631956762658) (lf 3162451))) (node (node (node (lf 4764917767) (lf 83572547584016) (lf 4764917767) (lf 4764917767)) (lf 15637881001) (lf 129207314768011) (lf 1974385)) (node (node (lf 113811198713999) (lf 126454441230366) (lf 113811198713999) (lf 113811198713999)) (lf 3288719405) (lf 7718215763) (lf 1711436585663037532)) (node (node (lf 100615985488019) (lf 131953878499386) (lf 100615985488019) (lf 100615985488019)) (lf 12282388631) (lf 121510733373595) (lf 3457327)) (node (lf 10671546511) (lf 1728707) (lf 57731273252903) (lf 3244381))) (node (node (node (lf 92918464454791) (lf 128652524994576) (lf 92918464454791) (lf 92918464454791)) (lf 102816082649227) (lf 14832771277) (lf 132506722107568)) (node (node (lf 10035389090457605750796) (lf 14631067738) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132503030849681) (lf 6241820755) (lf 3227907)) (node (node (lf 32437673631771) (lf 16241942642) (lf 32437673631771) (lf 32437673631771)) (lf 1414163272303001626) (lf 68725987057741) (lf 3473723)) (node (lf 1466531) (lf 56630151028807) (lf 7584161895) (lf 3506535))) (node (node (node (lf 11476885643) (lf 126454038577176) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 114912858267791) (lf 16309313715)) (node (node (lf 14161191059) (lf 11677491246) (lf 14161191059) (lf 14161191059)) (lf 102816619602099) (lf 6376022087) (lf 3244301)) (node (node (lf 102814874558611) (lf 131956025983066) (lf 102814874558611) (lf 102814874558611)) (lf 4094124061) (lf 6510338127) (lf 3293509)) (node (lf 56628540153895) (lf 5973286983) (lf 1630362445917470794) (lf 3457393)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (lf 3288670247) (lf 50033081278475) (lf 110016824881924623227781164)) (node (node (lf 43432789794823) (lf 138548935098396) (lf 43432789794823) (lf 43432789794823)) (lf 1360112928808026126) (lf 101553901283135817486237712) (lf 1990839)) (node (node (lf 30238650327059) (lf 128655075131446) (lf 30238650327059) (lf 30238650327059)) (lf 16443220149) (lf 6510288921) (lf 3227941)) (node (node (lf 12684861595) (lf 128658296356966) (lf 12684861595) (lf 12684861595)) (lf 1135011022027194524) (lf 8929260084949279064226) (lf 3359063))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (lf 58827831877675) (lf 8634058124478159274122) (lf 62129454063665)) (node (node (lf 96217938911367) (lf 138549069316126) (lf 96217938911367) (lf 96217938911367)) (lf 7583703087) (lf 6107586579) (lf 139104664527069)) (node (node (lf 819738705199775878) (lf 14630469699) (lf 819738705199775878) (lf 819738705199775878)) (lf 101717107875993) (lf 120960977551514) (lf 3162419)) (node (lf 10671562897) (lf 630857) (lf 1612345848116068390) (lf 3440993))) (node (node (node (lf 1812045835) (lf 85772107743256) (lf 1812045835) (lf 1812045835)) (lf 6862972516324592599178) (lf 1695823) (lf 64329148424243)) (node (node (lf 14027202705) (lf 15435874339) (lf 14027202705) (lf 14027202705)) (lf 1080961228892078224) (lf 7852499029) (lf 3326211)) (node (node (lf 50031738724379) (lf 13825253454) (lf 50031738724379) (lf 50031738724379)) (lf 103916399648923) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 1417379) (lf 5302181895) (lf 7584161865) (lf 3342697))) (node (node (node (lf 42333143965709) (lf 138548666662936) (lf 42333143965709) (lf 42333143965709)) (lf 11611234445) (lf 114363102445710) (lf 8389566579)) (node (node (lf 12013756563) (lf 11677728814) (lf 12013756563) (lf 12013756563)) (lf 133603213631667) (lf 1540282755513466950) (lf 3522833)) (node (node (lf 120409073885339) (lf 1876064) (lf 120409073885339) (lf 120409073885339)) (lf 33539064438813) (lf 6376087583) (lf 3162443)) (node (lf 56628540137479) (lf 7047159881) (lf 130307900334283) (lf 3359091)))) (node (node (node (node (lf 873787397950750854) (lf 3539325) (lf 873787397950750854) (lf 873787397950750854)) (lf 7046766601) (lf 99740291179273090748661770) (lf 139104127639757)) (node (node (lf 87420906365067) (lf 100066161770526) (lf 87420906365067) (lf 87420906365067)) (lf 96218744414351) (lf 114912858284177) (lf 206715971502168)) (node (node (lf 2080563207) (lf 13087752250) (lf 2080563207) (lf 2080563207)) (lf 170427993702422) (lf 51133398278171) (lf 3162407)) (node (node (lf 8117414155484147122316) (lf 131957099724906) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 2621488) (lf 893029) (lf 3490135))) (node (node (node (lf 13355835527) (lf 9664225296) (lf 13355835527) (lf 13355835527)) (lf 90067113590792198824411146) (lf 7315497035) (lf 1657386792259289136)) (node (node (lf 6420178585566483398790) (lf 12215148598) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3288670225) (lf 133605361361107) (lf 139104597409980)) (node (node (lf 48929945346057) (lf 1597541) (lf 48929945346057) (lf 48929945346057)) (lf 101717040758936) (lf 53332555817037) (lf 3359031)) (node (lf 10470228112) (lf 1745091) (lf 15638257831) (lf 3539297))) (node (node (node (lf 5033287691) (lf 95667712540696) (lf 5033287691) (lf 5033287691)) (lf 8633913991695749628042) (lf 43435743043599) (lf 1666395641519685682)) (node (node (lf 3422724115) (lf 16107044899) (lf 3422724115) (lf 3422724115)) (lf 63225878454323) (lf 14832836821) (lf 3482023)) (node (node (lf 50029859659787) (lf 131955220676686) (lf 50029859659787) (lf 50029859659787)) (lf 103366643826858) (lf 121510733389981) (lf 3473729)) (node (lf 1876137) (lf 127007486189767) (lf 132506789159081) (lf 3457387))) (node (node (node (lf 918828891648401546) (lf 95667980976156) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992653) (lf 62127843434573) (lf 8389566549)) (node (node (lf 46732801187861) (lf 128654538260526) (lf 46732801187861) (lf 46732801187861)) (lf 8929061900174174208146) (lf 1777753) (lf 3244315)) (node (node (lf 120407194820747) (lf 16241279072) (lf 120407194820747) (lf 120407194820747)) (lf 8389107765) (lf 53332555800657) (lf 3359055)) (node (lf 100617059377319) (lf 15638012103) (lf 129758144512202) (lf 3342709))))) (node (node (node (node (node (lf 548871) (lf 3449251) (lf 548871) (lf 548871)) (lf 100617059360903) (lf 15638143177) (lf 68727060930667)) (node (node (lf 25840603766799) (lf 119857237147676) (lf 25840603766799) (lf 25840603766799)) (lf 26941189349415) (lf 62127843434513) (lf 139104664576181)) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (lf 7852236853) (lf 6510288921) (lf 3408159)) (node (node (lf 8043492070650799079562) (lf 15705350250) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 139100906021045) (lf 1859683) (lf 3211601))) (node (node (node (lf 2617368583) (lf 3473791) (lf 2617368583) (lf 2617368583)) (lf 12416589993) (lf 129207314800843) (lf 8855504637150434525356)) (node (node (lf 113809185431687) (lf 10603986974) (lf 113809185431687) (lf 113809185431687)) (lf 96768768655502) (lf 1080978823225868432) (lf 68727329366109)) (node (node (lf 87421443301511) (lf 15369453626) (lf 87421443301511) (lf 87421443301511)) (lf 12416639127) (lf 12765570287955624935450) (lf 3359023)) (node (node (lf 1288081172555022350) (lf 138554706460786) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 811075) (lf 2007269) (lf 3473755))) (node (node (node (lf 9740205152083120300038) (lf 9664503824) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129204361732267) (lf 14832738507) (lf 132506990739664)) (node (node (lf 44533509398543) (lf 13825064995) (lf 44533509398543) (lf 44533509398543)) (lf 132503030849709) (lf 1089990970752647314) (lf 3162371)) (node (node (lf 1269787) (lf 16107044931) (lf 1269787) (lf 1269787)) (lf 33539064422427) (lf 68725718605853) (lf 3522871)) (node (lf 811043) (lf 1026937276964864194) (lf 15503777959) (lf 3408231))) (node (node (node (lf 10403045515) (lf 119856968712216) (lf 10403045515) (lf 10403045515)) (lf 4094042157) (lf 12322848423038629232654) (lf 134706483716307)) (node (node (lf 5570256915) (lf 16912769148) (lf 5570256915) (lf 5570256915)) (lf 63225878437907) (lf 5973368855) (lf 3227913)) (node (node (lf 87421711769739) (lf 15369715802) (lf 87421711769739) (lf 87421711769739)) (lf 1548349) (lf 1135028616360984732) (lf 3195205)) (node (lf 1368103) (lf 1035937878814244998) (lf 59930565173323) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 58829174317131) (lf 68726792478765)) (node (node (lf 43432789794827) (lf 128653330300956) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417126) (lf 53331750363153) (lf 1103514964915290292)) (node (node (lf 30238650343447) (lf 12214640694) (lf 30238650343447) (lf 30238650343447)) (lf 12685090997) (lf 53332287332377) (lf 3522847)) (node (node (lf 10478164998020038606860) (lf 16242221170) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139100905971869) (lf 106994141370980030466244642) (lf 3277139))) (node (node (node (lf 4765048839) (lf 85771570872336) (lf 4765048839) (lf 4765048839)) (lf 15637749897) (lf 8043708269824413548682) (lf 62129722695761)) (node (node (lf 96217938911371) (lf 128653464518686) (lf 96217938911371) (lf 96217938911371)) (lf 3288719401) (lf 63228026200147) (lf 1711436585663037500)) (node (node (lf 100615985488007) (lf 133053390143546) (lf 100615985488007) (lf 100615985488007)) (lf 12282290327) (lf 120410684874907) (lf 3506479)) (node (lf 87421510402190) (lf 1859779) (lf 56631493189671) (lf 3318163))) (node (node (node (lf 900812294115631238) (lf 131951059927056) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167055019) (lf 15906513101) (lf 1085497268139327664)) (node (node (lf 10035389090457605750792) (lf 786467) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132503030833297) (lf 7852433491) (lf 3260675)) (node (node (lf 50029859676187) (lf 16913031292) (lf 50029859676187) (lf 50029859676187)) (lf 1414163272302936090) (lf 53332555702301) (lf 3506491)) (node (lf 1859747) (lf 43435608825863) (lf 62129454243913) (lf 3178857))) (node (node (node (lf 13624369291) (lf 128653061865496) (lf 13624369291) (lf 13624369291)) (lf 7315234829) (lf 114363102478534) (lf 16309182643)) (node (node (lf 10403111059) (lf 13087653934) (lf 10403111059) (lf 10403111059)) (lf 102816485367955) (lf 6376022039) (lf 3326221)) (node (node (lf 120407060603027) (lf 133055537627226) (lf 120407060603027) (lf 120407060603027)) (lf 8389107771) (lf 6510338079) (lf 3342661)) (node (lf 30239724199943) (lf 7047028807) (lf 1630362445917470762) (lf 3482023)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (lf 2751782921) (lf 58829174300683) (lf 139104396091627)) (node (node (lf 43433863536647) (lf 10603487262) (lf 43433863536647) (lf 43433863536647)) (lf 97318524510375) (lf 132505178595533) (lf 1892535)) (node (node (lf 2080563219) (lf 131953610063926) (lf 2080563219) (lf 2080563219)) (lf 16443154581) (lf 14564360392) (lf 3260709)) (node (node (lf 14832345243) (lf 131956831289446) (lf 14832345243) (lf 14832345243)) (lf 21475328048) (lf 8929278099347788546210) (lf 3408215))) (node (node (node (lf 13355786375) (lf 95667175669776) (lf 13355786375) (lf 13355786375)) (lf 58827831894059) (lf 1679437) (lf 1657386792527921232)) (node (node (lf 113810124955783) (lf 11677319203) (lf 113810124955783) (lf 113810124955783)) (lf 62125695688721) (lf 7718199315) (lf 139104664395965)) (node (node (lf 819742003801809030) (lf 14631329882) (lf 819742003801809030) (lf 819742003801809030)) (lf 101717040857256) (lf 120410617757850) (lf 3277107)) (node (lf 10537345169) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 3473761))) (node (node (node (lf 2885787659) (lf 86871619387416) (lf 2885787659) (lf 2885787659)) (lf 8633913991695816810658) (lf 44535523139655) (lf 63228563054643)) (node (node (lf 7674638247921714299016) (lf 15436374118) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 7852433429) (lf 3350935)) (node (node (lf 32437673615379) (lf 15369617486) (lf 32437673615379) (lf 32437673615379)) (lf 103916399583387) (lf 139103053766869) (lf 3375425)) (node (lf 1482915) (lf 56630151012359) (lf 108807456308923179341512744) (lf 3359083))) (node (node (node (lf 9887797121270329483274) (lf 86871887822876) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15906218155) (lf 113813011087502) (lf 7852679253)) (node (node (lf 14161240211) (lf 11677769774) (lf 14161240211) (lf 14161240211)) (lf 133603213598867) (lf 1540282755513466902) (lf 3277077)) (node (node (lf 102815008776339) (lf 15435874400) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860077) (lf 778319) (lf 3244363)) (node (lf 88858040197222780681601030) (lf 5973286921) (lf 130307900334251) (lf 3391859)))) (node (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 99740291233316286277107722) (lf 139104127639725)) (node (node (lf 96216999387275) (lf 102265185058846) (lf 96216999387275) (lf 96216999387275)) (lf 792729753094504590) (lf 132505178595473) (lf 25233883240)) (node (node (lf 3691241495) (lf 113262180548666) (lf 3691241495) (lf 3691241495)) (lf 170427993604118) (lf 51133398212635) (lf 3309863)) (node (node (lf 1302559) (lf 133056611369066) (lf 1302559) (lf 1302559)) (lf 21475328048) (lf 958565) (lf 3539287))) (node (node (node (lf 11208417415) (lf 13087408144) (lf 11208417415) (lf 11208417415)) (lf 90068884478223274941366282) (lf 6241787981) (lf 132507057856721)) (node (node (lf 7600770206283894702214) (lf 12482723875) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 7583703081) (lf 120410819158163) (lf 139104597278908)) (node (node (lf 1261056275853262868) (lf 1876163) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 101716906541208) (lf 68725987057755) (lf 3408183)) (node (lf 1335331) (lf 1679561) (lf 128108608413863) (lf 3162467))) (node (node (node (lf 2885902347) (lf 100065759117336) (lf 2885902347) (lf 2885902347)) (lf 1417261) (lf 12322848423588720623686) (lf 1666395090623021106)) (node (node (lf 1812127763) (lf 16107462768) (lf 1812127763) (lf 1812127763)) (lf 63225475784723) (lf 16443449557) (lf 3514795)) (node (node (lf 50031738740763) (lf 133054732320846) (lf 50031738740763) (lf 50031738740763)) (lf 103366643826842) (lf 139103053766813) (lf 3506497)) (node (lf 1482925) (lf 113812943986823) (lf 1080992019110461608) (lf 3178861))) (node (node (node (lf 918828892453707914) (lf 100066027552796) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906349229) (lf 53331750412361) (lf 8389566517)) (node (node (lf 10182981059645284720658) (lf 131953073193006) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1482805) (lf 6510288981) (lf 3375389)) (node (node (lf 120409073901723) (lf 16912449632) (lf 120409073901723) (lf 120409073901723)) (lf 8389107757) (lf 12986944728738600517712) (lf 3440975)) (node (lf 96218610196615) (lf 13490512009) (lf 129758144512170) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3506553) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875364007) (lf 15638012041) (lf 62129722712141)) (node (node (lf 43432789811215) (lf 10469769244) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349391) (lf 62128917192781) (lf 134706483601589)) (node (node (lf 17044108140563) (lf 113261912113206) (lf 17044108140563) (lf 17044108140563)) (lf 12416622771) (lf 729161) (lf 3440927)) (node (node (lf 8043618171440365453450) (lf 16107044965) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 103916399599773) (lf 63229100089443) (lf 3244369))) (node (node (node (lf 4764852231) (lf 3506559) (lf 4764852231) (lf 4764852231)) (lf 11879653513) (lf 120410416439435) (lf 9298226494919463764140)) (node (node (lf 96217938927759) (lf 10604027934) (lf 96217938927759) (lf 96217938927759)) (lf 96218677297294) (lf 1728595) (lf 68727329366077)) (node (node (lf 100615985504407) (lf 126456320278586) (lf 100615985504407) (lf 100615985504407)) (lf 100617327796375) (lf 12765570287405265141786) (lf 3408175)) (node (lf 10551960965571011592206) (lf 1630403) (lf 1892455) (lf 3490139))) (node (node (node (lf 9740205152083657170950) (lf 15369109520) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 102815948431499) (lf 15906480331) (lf 132506990739632)) (node (node (lf 44533509398541) (lf 13825761358) (lf 44533509398541) (lf 44533509398541)) (lf 97318524493969) (lf 1744981) (lf 3187075)) (node (node (lf 17044376608787) (lf 16107724912) (lf 17044376608787) (lf 17044376608787)) (lf 32439015923739) (lf 68725987057749) (lf 3359035)) (node (lf 1368227) (lf 1630279) (lf 1044962122311188646) (lf 3424615))) (node (node (node (lf 11476787339) (lf 10201333784) (lf 11476787339) (lf 11476787339)) (lf 3288702989) (lf 114912858300615) (lf 134706483585203)) (node (node (lf 5570453523) (lf 100067235512366) (lf 5570453523) (lf 5570453523)) (lf 92484965266054652776169490) (lf 6376071191) (lf 3326217)) (node (node (lf 102815008792731) (lf 126458467762266) (lf 102815008792731) (lf 102815008792731)) (lf 4094124085) (lf 6510338139) (lf 3227973)) (node (lf 30239724216359) (lf 1646665) (lf 59930565173291) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (lf 8486322021408760414342) (lf 58829979623499) (lf 110016382146554406048989228)) (node (node (lf 43433863536651) (lf 131951865233436) (lf 43433863536651) (lf 43433863536651)) (lf 1360113478899417102) (lf 62128917192721) (lf 1135041811574325428)) (node (node (lf 2080579607) (lf 15369420854) (lf 2080579607) (lf 2080579607)) (lf 16443187381) (lf 6510288969) (lf 3178789)) (node (node (lf 10478164998020038557708) (lf 16912449637) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 139100905906333) (lf 133606435250403) (lf 3293523))) (node (node (node (lf 9597689991) (lf 86871082516496) (lf 9597689991) (lf 9597689991)) (lf 1400875) (lf 8634004080183119200394) (lf 62129722695729)) (node (node (lf 113810124955787) (lf 131951999451166) (lf 113810124955787) (lf 113810124955787)) (lf 62125695688745) (lf 63227623530515) (lf 1711436585662906428)) (node (node (lf 711652314142883974) (lf 138550948364346) (lf 711652314142883974) (lf 711652314142883974)) (lf 828762948696850582) (lf 120960977617098) (lf 3522863)) (node (lf 10671595673) (lf 598083) (lf 1612345848116297798) (lf 3375457))) (node (node (node (lf 900812294652559497) (lf 133050571571216) (lf 900812294652559497) (lf 900812294652559497)) (lf 129204361715851) (lf 15906611405) (lf 1990771)) (node (node (lf 114908697059465) (lf 1335392) (lf 114908697059465) (lf 114908697059465)) (lf 132503030800529) (lf 6241853525) (lf 3285391)) (node (node (lf 32437539397651) (lf 119860592590926) (lf 32437539397651) (lf 32437539397651)) (lf 1414162721943142426) (lf 68725987057693) (lf 3522875)) (node (lf 10773348927599370633250) (lf 6912811079) (lf 7047274569) (lf 3211625))) (node (node (node (lf 13624500363) (lf 131951596797976) (lf 13624500363) (lf 13624500363)) (lf 11879686315) (lf 936862535504150670) (lf 1099011914909499570)) (node (node (lf 12013723795) (lf 113261375242286) (lf 12013723795) (lf 12013723795)) (lf 133603213615283) (lf 5570617367) (lf 3162383)) (node (node (lf 102814874558603) (lf 138553095848026) (lf 102814874558603) (lf 102814874558603)) (lf 33539064504349) (lf 778331) (lf 3162439)) (node (lf 56628540203047) (lf 5973352521) (lf 1630362445917274154) (lf 3506545)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (lf 3288670217) (lf 58829979607051) (lf 132507057873101)) (node (node (lf 43433863667727) (lf 10940039198) (lf 43433863667727) (lf 43433863667727)) (lf 97318524510351) (lf 114912858316945) (lf 16242229430)) (node (node (lf 3691175955) (lf 133053121708086) (lf 3691175955) (lf 3691175955)) (lf 1499191) (lf 1794139) (lf 3309861)) (node (node (lf 14832607389) (lf 133056342933606) (lf 14832607389) (lf 14832607389)) (lf 2621500) (lf 827491) (lf 3424599))) (node (node (node (lf 10134610055) (lf 100065222246416) (lf 10134610055) (lf 10134610055)) (lf 58827026554891) (lf 5436448843) (lf 1657386792527921200)) (node (node (lf 113811198697607) (lf 11678277678) (lf 113811198697607) (lf 113811198697607)) (lf 3288702993) (lf 63228026183699) (lf 139104127525053)) (node (node (lf 819742003734659206) (lf 786499) (lf 819742003734659206) (lf 819742003734659206)) (lf 101717040857240) (lf 1810525) (lf 3309875)) (node (lf 10604478616) (lf 1646787) (lf 15638257891) (lf 3490145))) (node (node (node (lf 1812062219) (lf 10200834072) (lf 1812062219) (lf 1812062219)) (lf 8633859947400709554314) (lf 44535523139599) (lf 1666395641519816786)) (node (node (lf 1204243) (lf 15704342563) (lf 1204243) (lf 1204243)) (lf 32439284441139) (lf 14832804051) (lf 3416479)) (node (node (lf 50029859659795) (lf 126457662455886) (lf 50029859659795) (lf 50029859659795)) (lf 102816351084699) (lf 121510733455517) (lf 3408193)) (node (lf 1417385) (lf 6912794631) (lf 132506789404873) (lf 3391851))) (node (node (node (lf 9887797121271134789642) (lf 10469269532) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12685025453) (lf 1712209) (lf 7852679221)) (node (node (lf 14161436819) (lf 15369355310) (lf 14161436819) (lf 14161436819)) (lf 6863008549520194945170) (lf 1540282755513368598) (lf 3490073)) (node (node (lf 120407194820755) (lf 15704342624) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860061) (lf 778271) (lf 3293515)) (node (lf 88859811084653856798556166) (lf 7047028745) (lf 130307900137643) (lf 3424627)))) (node (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (lf 12416524455) (lf 120410416455883) (lf 139104396091597)) (node (node (lf 113809185431691) (lf 13087522846) (lf 113809185431691) (lf 113809185431691)) (lf 96768768688294) (lf 132505178579089) (lf 25233883224)) (node (node (lf 3691175943) (lf 119859250413626) (lf 3691175943) (lf 3691175943)) (lf 1396146124410372118) (lf 50033349713947) (lf 3162411)) (node (node (lf 17044242358287) (lf 138554169589866) (lf 17044242358287) (lf 17044242358287)) (lf 581699) (lf 1876195) (lf 3359067))) (node (node (node (lf 13355901063) (lf 113259361976336) (lf 13355901063) (lf 13355901063)) (lf 90068884532266470469812234) (lf 7315529805) (lf 132507057856689)) (node (node (lf 7600842263877932630150) (lf 12483584058) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7583703057) (lf 133605361344659) (lf 139104060407996)) (node (node (lf 1261056275853262856) (lf 15435874371) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 1531963) (lf 53332555816989) (lf 3424567)) (node (lf 319523) (lf 1745097) (lf 15504007367) (lf 3309923))) (node (node (node (lf 5033385995) (lf 102264782405656) (lf 5033385995) (lf 5033385995)) (lf 3288703019) (lf 100948774286038799349235726) (lf 16443662563)) (node (node (lf 3422740499) (lf 16241279011) (lf 3422740499) (lf 3422740499)) (lf 32439284424723) (lf 16443482325) (lf 3547567)) (node (node (lf 85231410240267290920763402) (lf 138552290541646) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 103366643761306) (lf 139103053717661) (lf 3522881)) (node (lf 1876141) (lf 127007083520135) (lf 1049465172316979368) (lf 3244397))) (node (node (node (lf 1171471) (lf 102265050841116) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 62127843434569) (lf 7852433461)) (node (node (lf 10182981059645553156114) (lf 133052584837166) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4094074931) (lf 729173) (lf 3391773)) (node (node (lf 120409073868947) (lf 15435874405) (lf 120409073868947) (lf 120409073868947)) (lf 8389107741) (lf 1585320401457348696) (lf 3457359)) (node (lf 127005338443943) (lf 14564335817) (lf 129758144315562) (lf 3375481))))) (node (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (lf 127005338427527) (lf 1663051) (lf 62129722712109)) (node (node (lf 43433863553039) (lf 10469810204) (lf 43433863553039) (lf 43433863553039)) (lf 26941189316623) (lf 53331750395921) (lf 139104664330421)) (node (node (lf 30238247673875) (lf 119858981978166) (lf 30238247673875) (lf 30238247673875)) (lf 12685058227) (lf 729113) (lf 3473695)) (node (node (lf 1286173) (lf 16108003440) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 106993846205060452603936802) (lf 3260753))) (node (node (node (lf 2617434119) (lf 3539327) (lf 2617434119) (lf 2617434119)) (lf 15637815465) (lf 129206509461643) (lf 9298240007367613317292)) (node (node (lf 113810124972175) (lf 15369224222) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 6107603027) (lf 68727329235005)) (node (node (lf 100615582834823) (lf 128655343566906) (lf 100615582834823) (lf 100615582834823)) (lf 12282388647) (lf 121510733439179) (lf 3440943)) (node (lf 10671579279) (lf 1663171) (lf 57731273482279) (lf 3539291))) (node (node (node (lf 84122371432583) (lf 126453501706256) (lf 84122371432583) (lf 84122371432583)) (lf 129205167038635) (lf 13758980237) (lf 132506990543024)) (node (node (lf 10035244958226898321416) (lf 14630469667) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 132503030849705) (lf 5973385299) (lf 3195139)) (node (node (lf 17044376608779) (lf 16241279043) (lf 17044376608779) (lf 17044376608779)) (lf 1414163272303001642) (lf 53332555767837) (lf 3391803)) (node (lf 1400995) (lf 5302198343) (lf 1908841) (lf 3457383))) (node (node (node (lf 13624270987) (lf 10201374744) (lf 13624270987) (lf 13624270987)) (lf 7315267629) (lf 114912858300559) (lf 16309313747)) (node (node (lf 12013707411) (lf 102266258800686) (lf 12013707411) (lf 12013707411)) (lf 92487031319405306755432466) (lf 5973270551) (lf 3178765)) (node (node (lf 120407194837147) (lf 128657491050586) (lf 120407194837147) (lf 120407194837147)) (lf 4094124077) (lf 794719) (lf 3260741)) (node (lf 56628003282983) (lf 5436416071) (lf 58830516477995) (lf 3441009)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (lf 1384489) (lf 58829979639883) (lf 110016824868412175078228012)) (node (node (lf 25840603750407) (lf 133051376877596) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899384334) (lf 101553310987325458780586000) (lf 1990887)) (node (node (lf 3691192343) (lf 126456051843126) (lf 3691192343) (lf 3691192343)) (lf 12685058197) (lf 53332287234073) (lf 3195173)) (node (node (lf 10537361549) (lf 16913309820) (lf 10537361549) (lf 10537361549)) (lf 851282596235411612) (lf 8634112179769926238370) (lf 3342675))) (node (node (node (lf 10134560903) (lf 9663963152) (lf 10134560903) (lf 10134560903)) (lf 58827026571307) (lf 8634058123378647646346) (lf 62129722499121)) (node (node (lf 113811198697611) (lf 133051511095326) (lf 113811198697611) (lf 113811198697611)) (lf 3288719377) (lf 7718264915) (lf 1711436585126035516)) (node (node (lf 819742003801809042) (lf 13826023502) (lf 819742003801809042) (lf 819742003801809042)) (lf 101717107974297) (lf 120960977617050) (lf 3211569)) (node (lf 10671595665) (lf 630851) (lf 1612345848116297766) (lf 3408225))) (node (node (node (lf 1138699) (lf 138548129792016) (lf 1138699) (lf 1138699)) (lf 129205167022219) (lf 15906480269) (lf 64329148555347)) (node (node (lf 14026940559) (lf 1335397) (lf 14026940559) (lf 14026940559)) (lf 797232803100295312) (lf 7852466261) (lf 3293443)) (node (node (lf 32437539397643) (lf 13825212494) (lf 32437539397643) (lf 32437539397643)) (lf 103916399648939) (lf 105180088500219139439820828) (lf 3277117)) (node (lf 1384611) (lf 6912860231) (lf 7047274537) (lf 3309929))) (node (node (node (lf 7453250302387237781643) (lf 133051108442136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992683) (lf 114363102478478) (lf 2007157)) (node (node (lf 14161207443) (lf 119858445107246) (lf 14161207443) (lf 14161207443)) (lf 102816619585683) (lf 6375923735) (lf 3490065)) (node (node (lf 120407060603019) (lf 827488) (lf 120407060603019) (lf 120407060603019)) (lf 68723570860085) (lf 6376087631) (lf 3342663)) (node (lf 56628003266567) (lf 7047094345) (lf 1630361895557480490) (lf 3539313)))) (node (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (lf 7046832169) (lf 99739700883462732043010058) (lf 132507057873069)) (node (node (lf 81605370723237347941498886) (lf 95668115193886) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524477583) (lf 132505178595529) (lf 7852597337)) (node (node (lf 30238650327047) (lf 138550679928886) (lf 30238650327047) (lf 30238650327047)) (lf 170427993702438) (lf 51133398278219) (lf 3326245)) (node (node (lf 121508719730837) (lf 138553901154406) (lf 121508719730837) (lf 121508719730837)) (lf 21475328048) (lf 860261) (lf 3473751))) (node (node (node (lf 11208351879) (lf 102264245534736) (lf 11208351879) (lf 11208351879)) (lf 58827831861259) (lf 6241755211) (lf 1657386792527724592)) (node (node (lf 113811198828687) (lf 12214255651) (lf 113811198828687) (lf 113811198828687)) (lf 7583703085) (lf 102158438020455122562727954) (lf 139104597410012)) (node (node (lf 1253401) (lf 1597536) (lf 1253401) (lf 1253401)) (lf 833265998702641304) (lf 53332555817045) (lf 3326259)) (node (lf 10604478608) (lf 1679555) (lf 15638257863) (lf 3514795))) (node (node (node (lf 2885804043) (lf 10939990040) (lf 2885804043) (lf 2885804043)) (lf 8633913990596238000266) (lf 44535523106831) (lf 1666395641519816754)) (node (node (lf 1812111379) (lf 15704809578) (lf 1812111379) (lf 1812111379)) (lf 63225610018867) (lf 16443416787) (lf 3449251)) (node (node (lf 32437673615371) (lf 128656685744206) (lf 32437673615371) (lf 32437673615371)) (lf 846779546229620890) (lf 139103053766861) (lf 3440961)) (node (lf 1482921) (lf 98531217785703672605851654) (lf 132506789404841) (lf 3441003))) (node (node (node (lf 918820095555379338) (lf 10940022812) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906250925) (lf 53331750412365) (lf 68727329415221)) (node (node (lf 7748434236364146507923) (lf 126455514972206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8929043885775664726162) (lf 1540282755110715414) (lf 3522841)) (node (node (lf 102815008776331) (lf 16107044960) (lf 102815008776331) (lf 102815008776331)) (lf 4094074909) (lf 6375989279) (lf 3342667)) (node (lf 88859811120682653817520134) (lf 14027399367) (lf 129207851638955) (lf 3539315)))) (node (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (lf 11342766217) (lf 129206509478091) (lf 139104396091565)) (node (node (lf 87420906365063) (lf 113260301500446) (lf 87420906365063) (lf 87420906365063)) (lf 792729753094504590) (lf 132505178546321) (lf 25233784920)) (node (node (lf 87421443301523) (lf 12483035194) (lf 87421443301523) (lf 87421443301523)) (lf 12416639155) (lf 12765570287955625001034) (lf 3309867)) (node (node (lf 1288081172555055126) (lf 133057014022256) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 614467) (lf 1908965) (lf 3391835))) (node (node (node (lf 13356032135) (lf 119856431841296) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 7315628109) (lf 132507057660081)) (node (node (lf 7600842271574514024582) (lf 1597475) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 91882494582086001678942224) (lf 981901281160872082) (lf 1139544861982818492)) (node (node (lf 12416393367) (lf 15436636262) (lf 12416393367) (lf 12416393367)) (lf 33539064487979) (lf 68725718605909) (lf 3473719)) (node (lf 352291) (lf 1745101) (lf 15504007335) (lf 3342691))) (node (node (node (lf 10403029131) (lf 13087473688) (lf 10403029131) (lf 10403029131)) (lf 3020251149) (lf 12322848423588720623630) (lf 16443662547)) (node (node (lf 5570224147) (lf 16241680498) (lf 5570224147) (lf 5570224147)) (lf 63225878470707) (lf 14832803989) (lf 3383707)) (node (node (lf 85232590957988797898440714) (lf 14630518874) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 846779546229620890) (lf 139103053652125) (lf 3547567)) (node (lf 1876149) (lf 127007486173319) (lf 1080992018976014504) (lf 3309933))) (node (node (node (lf 17043571204107) (lf 13087506460) (lf 17043571204107) (lf 17043571204107)) (lf 8707709976289488486540) (lf 62128917192783) (lf 112434676543674628493180980)) (node (node (lf 86321931657363) (lf 138550143057966) (lf 86321931657363) (lf 86321931657363)) (lf 7852171315) (lf 6510288969) (lf 3490077)) (node (node (lf 120409073868939) (lf 15436914790) (lf 120409073868939) (lf 120409073868939)) (lf 95509714816837451367415836) (lf 1585320401457348688) (lf 3490127)) (node (lf 100616656707719) (lf 15638077641) (lf 129207784521898) (lf 3408249))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x269642082b311e1 0x269e15e82b11065 0x26a623f856908b5 0x26ae1ce83a30b59) (w 0x26b60de81c30b5d 0x26be23983f708dd 0xa324d8c3c50b59 0x20743e049b38106)) (q (w 0x1c0640e8700936b 0x200c39349b78ea6 0x26ee2e489729373 0x21b24dec81d0ea5) (w 0x67a4dfc9770a22 0x3ac1ad49c182b6 0x271636e875c9387 0x1b6c3ad49c78732))) (q (q (w 0x20024e4c7090732 0x27363ab89cb9006 0x20044e7c8030fcd 0x274e15e839893a3) (w 0x1c8a4eac15b123d 0x200c3d849d7903a 0x1a742c089d99002 0x27762b5858093b7)) (q (w 0x1a624efc2bd0c71 0x1c043d649e18b92 0x279641286c093c7 0x68c4f3c7090db6) (w 0x1b7c40d86c093d3 0x1ff24f6c7fd13d7 0x278c4ee49ef903a 0x1eb440e881a93e3)))) (q (q (q (w 0x27d62c089f38d82 0x1d124fbc9b50ff9 0x123442349f9903a 0x1eac38a49fb9326) (w 0x27f61d981cd0ed2 0x1f1a4f6c9ed0d39 0x28062d989ff8db2 0x1a6a4f8c9f1033d)) (q (w 0x26f43914a038ffa 0x1ce2502c399137b 0x108c29649ef93de 0xe9c1d585f8940f) (w 0x282e40e87e49413 0x283624a84990785 0x102507c7ad0b01 0x1c2a508c4670802))) (q (q (w 0x1fec3ee4a138dba 0x183e1d9860f0eca 0x1fb4377c7b70ddd 0x285e12582a4942b) (w 0x1f9250cc1ed0515 0xbc41ac4a1b93ae 0x287e1588398943b 0x28864b4853d1119)) (q (w 0x288e39487eb0e0d 0xa2a512c3c508e5 0xda44464a27940a 0xe541b488829453) (w 0x28b624685809457 0x257a517c0b70545 0x682518c5670ada 0x15ac4504a3382b6))))) (q (q (q (q (w 0x15c44514a358aca 0xa3251aca3512be 0x14044fa4a378466 0x14042c04a39923e) (w 0x28f63a983989477 0x28fe0e482f30031 0xe4a398c8090e61 0xdbc3554a4186d6)) (q (w 0x282c3e04a438cf6 0x274431a4a458c66 0x291e30185c90d3e 0x68a524ca230341) (w 0x9cc35c4a4b8216 0x27e43a94a4d84de 0x29461ca8347149f 0x184c3214a5386d6))) (q (q (w 0x2204211888a94ab 0x1ca41474a579106 0x1fec3b24a598db2 0x153c1d987a914b7) (w 0x297630985f88a9f 0x297e1cb89b70345 0x298640788110f5d 0x2dc4824a638afe)) (q (w 0x2ac00c4a6591ca 0x299e471894b11fe 0x1d6c534c7b70f69 0x29b63f5877c94d7) (w 0x1cac3bfc7b70efd 0x29c636b873c94df 0x29ce40788110ea9 0x5bc00c4a75872e)))) (q (q (q (w 0x20743ce4a7782d6 0x1d2a53dc7ad14f3 0x20443a34a7d8db6 0x1e92540c70314ff) (w 0xe244bd4a7d94fa 0x29dc48e4a83923e 0x6253bc919117a 0x5b4464c9331192)) (q (w 0x29de53b817102d2 0x25ea542ca791019 0x252c00c4a878ab6 0x24dc00c4a8991c6) (w 0x22f400c4a8b919a 0x208436048bd9232 0x155c20e8530951b 0x2a465358396951f))) (q (q (w 0x1d62549c6d90e51 0x2b44a7475994b2 0x15cc2b38a599516 0x253c05b88f0952b) (w 0x1ba54cc567152f 0x1be4a78a8b084a 0x60600980170301 0x2a6e0ba81790031)) (q (w 0x2a761d383a90a59 0xc6a54fc81d0e71 0x2a86484869d13de 0x1d4a551c9cd0d39) (w 0x2a9e18d8aa5953e 0x1c2418d86db0e81 0x16842d186b69553 0x2ab640187949557)))))) (q (q (q (q (q (w 0x20743c84aaf8e0a 0x1c12559c7fd1563 0x1b743f74ab594e2 0x1d4a3aec75d0c72) (w 0x2ae61cb8ab793d6 0x22e648188b90031 0x1ca455dc7eb1045 0x2af614787298d82)) (q (w 0xf0a396c6dd0e59 0x14044844abf8aae 0x2b0e55887ac9583 0x203a562c57f09ea) (w 0x1b6c3844ac79022 0x1b7c3a283488db7 0x2dc0d547098ea6 0x2b2e05b82a09593))) (q (q (w 0x1c4c17386cd0e65 0x2b363b083b28d9b 0x2b3e2d085a30d71 0x238e4c788e303c1) (w 0x1b4e0e686d30e2d 0x228a38bc0ef0a5d 0xd624c7c5750ace 0x27cc2bf4ad180d2)) (q (w 0x2b560bd81aa95a7 0x232256bc567123d 0x2b660bd817702e6 0x6aa56dc24b0539) (w 0x6256ec1770156 0x17f256fc17702e6 0x2a9c1cd4ae18496 0xb4c1ad4aa79212)))) (q (q (q (w 0x2b963ac839695c7 0x1eb4573c81d0ef1 0x2bae408879e95d3 0x29b43834aed8f26) (w 0x26e64dc873c95df 0xc3c26f81970201 0x11ac03380b8832f 0xe941f144df88e2)) (q (w 0x2bce10282a495e3 0x265457ac4af12c9 0xdac1b4889095ef 0x2bee1be8ab895f3) (w 0x2bf649283691111 0x68a57fc5c90b61 0x23ac00c4b019392 0x231400c4b03916a))) (q (q (w 0x161445548c5925e 0x25d2583c8af160b 0x52c4af4b098b0a 0x7141054b0b910a) (w 0x19141ff85dc8417 0x5244444b0d8c8e 0x2092587c9251152 0x1b643f448258f6e)) (q (w 0x25ec2a1895e9623 0x9ec2fe4b13910a 0x112c3134b1584de 0x19c434e4b178b42) (w 0x1b5c4bc88011633 0x18dc4b987e70d1e 0x18ca3f3c603148e 0x25e43f2868f1376))))) (q (q (q (q (w 0x2a8439c86710dbe 0xc84484810f0636 0x1f9c15382a303c6 0x253c05b86030a0e) (w 0x2c6e4c785730ace 0x11c24e8c9d10d3d 0x18d423a89bb0b86 0x1ce436f87e50c6e)) (q (w 0x78c19089090636 0x2c762b98567129e 0xa94111826d05a1 0x210415e8b1d0546) (w 0x141c27288650362 0x15cc2b3894f016e 0x11c258ec629131e 0x11d44b98b1f87be))) (q (q (w 0x5e43f38a471516 0x21040d582bd02ea 0x1f9e51881b1027e 0x170c15182230671) (w 0xfc1064b218d26 0xa9c151821d0642 0x2c844668973148e 0x219458d847508e2)) (q (w 0x2dc3018b1d0fce 0x263c2b98567129e 0xc8c0b381aa8fcf 0x88c16483390372) (w 0x18942498648948f 0x1a3c34f8b0d0b8e 0x19c436f89790ffa 0xc6c0ed8aa10e72)))) (q (q (q (w 0xc844848337021e 0x291c15181e3043a 0x25dc4b888650a0e 0x2dc4bd89750fce) (w 0x28c42b38573129e 0x14ac3364337931e 0x11cc2c78695061a 0xc8401f820703c2)) (q (w 0xa8415282230586 0xd2c1a4822d05a6 0xe543a986df0e8a 0x5ec1be8a8b123e) (w 0x22140a1817502f2 0xcdc09f81ad0356 0x263c05b87e712ee 0x15cc4a789371462))) (q (q (w 0x25d44bd8971119a 0x1d141a543218ace 0x247c3a982330dbe 0x50c0bd837d0732) (w 0x21040d58885055e 0x28c40d8813f035a 0xdd4119834a827f 0x5ec0b3891f110a)) (q (w 0xc2c19a43378286 0x25e416f891f06b6 0x7b416989730d1e 0xc8c484831b0632) (w 0x1d1419b81ab0206 0x75c19a43238e72 0x19c44bc86910672 0xc8c36f87fd0d3a))))))) (q (q (q (q (q (q (w 0x263c09f88650a0e 0x23c44ba897b1462 0x2a8209fc5670642 0x163c0f6866d0cde) (w 0x233449b868f12e6 0xe62191c90912e2 0x1b5c3ab8335855e 0x179435543399002)) (q (w 0x1fc4407828d0caa 0x1d5436f86d50e46 0xabc1be83990ea6 0x138443281ad110a) (w 0x19c419c869d0a0e 0xe6219cc567131e 0x1d660f682af0eb2 0xce44bc868f12e6))) (q (q (w 0xce62b389751212 0x200432a84e10d39 0x1d5c36f86d70fe2 0x161415783990ea6) (w 0x1a4c4bc89730ce2 0x29c42083390d22 0xc84478813f00fa 0x159c4a7897b12ea)) (q (w 0x190a09fc573131e 0x200c3fa432188ca 0x112c13986248673 0x23c43248645053a) (w 0x26ec0f181ed12ee 0x1cec34d83170b8e 0x1fcc36f86d50ffa 0x16144b886570fe2)))) (q (q (q (w 0x25ec338897512e6 0x1fd640e87f08fcf 0x112c3124a478ea6 0x76411486490c8a) (w 0x2c7611182ce9637 0x1ab4590ca730729 0x2c963fa87e49647 0x2c9e3f988110e75)) (q (w 0x2a7429981670ac5 0xe9c1d483b70772 0x2cae3fe869e9653 0x1892596c47508e1) (w 0xc2c1ad4b2f8b42 0x2b1c3ff4b31860a 0x2cce15188f08fff 0xe5259ac1e303da))) (q (q (w 0x1c241ca4b378ea6 0x2ce61b5870985be 0x6ac0a1817b15ae 0xc5a59dc98f1462) (w 0xb7c11982911372 0x2cf613782549373 0x2b459fc35b06c2 0x263c518894f02f6)) (q (w 0x2cfa5a0c8cd0ae6 0x2b7e05680b315be 0xd6c1b080651679 0x253c2b7895e967b) (w 0x2cf449b8adf02f6 0x20243614b43919a 0x734002870d168b 0x2d261178235168f))))) (q (q (q (q (w 0x21025a5c5c70d35 0x253c54580a30eb2 0x228c51a857702fa 0x247c59e80631686) (w 0x1f446689791372 0x1a723acc2d30502 0x159c3ac4a358ce6 0x22ac56f89268eb3)) (q (w 0x15a42b582df12ae 0x25d44a088d71336 0x1d6616982810eb2 0xc6a59ec5110d39) (w 0x1cf45a6c69d09ca 0x19bc36f86d70ffa 0xa4433687230e4e 0x247c5458233097a))) (q (q (w 0x2d0c2c780ad0166 0x23344b88975129e 0x28c44c78b290ace 0x1f416987590ae6) (w 0x1f9a3acc2810b4a 0x2cc52c47e78b4a 0x15cc4a78b4305e6 0x1f9c4bc898f1687)) (q (w 0xa044ba8233123e 0x1c9c14782a70522 0x1d6418b873d0dae 0xd8c1ca475980fa) (w 0x1d662b387588fcf 0x1fca5a7c6710cad 0x15cc54b4b519022 0x2a5c2b48a98952f)))) (q (q (q (w 0x1d663ac8a97931e 0x1d663ac81ed152d 0x1cec34e84e50631 0x1fcc36f86d50ffa) (w 0x27bc34e4a978fe2 0x196427584e10632 0x2d0448f44e1952e 0x2dc27082d305be)) (q (w 0x15cc4c7894f0ce2 0x25ec4b9868f12f2 0xe62275c5670eb2 0x8cc1484759854e) (w 0xcb40f185b293df 0x195c32a82d309d2 0xcd23f8c7c10fe2 0x1fc436f8a978ea6))) (q (q (w 0x2cc4208a8b0252 0x16144a780ad014e 0x15cc4c78a990ce2 0x1a44349897912e6) (w 0x159c4bd89751212 0x2b7a275c13f09d6 0x19c44584adf85de 0xa344de839696a7)) (q (w 0x1b14361800496ab 0x1b161fb8af08d87 0x4c4239846f0d26 0x2d5e003800f084a) (w 0x2d6609581290031 0x11c25abcb570355 0x1c5c0d54b5b807a 0x5e45ab471782ea)))))) (q (q (q (q (q (w 0x2d76338865896af 0x2d7e3a48a930515 0x210401d82af1665 0x221407681af1516) (w 0xe541b1837d06b6 0x1ce436f87530732 0x253c09b8b570636 0x5ec0d581030ae6)) (q (w 0x11ba599c98f1462 0x1094362c4730d8a 0x2d8608f81231516 0x5ec0d58b3310ca) (w 0x15cc4a7898f1462 0x2d8e52783969667 0x2cda5b2c2af066e 0xd2c3a28b678dbe))) (q (q (w 0x23c4150822d16d3 0x2d840d5814316ca 0x263c51881b11082 0x247c1b58573129e) (w 0x24242d28b351666 0xc6c5b3873896cb 0xdac5b28865021e 0x242459a8b33123e)) (q (w 0x9b412b4b338b4a 0x19b43378b4c966b 0xd2416982df12f2 0x1b5c39c87451002) (w 0xe5c3a987570dbe 0x78c01f84730a56 0x5d454581431212 0x2044392474582f2)))) (q (q (q (w 0x8cc5af8336969b 0x1d1415288f103da 0x25d44668179166a 0xdac19e82a71212) (w 0x7b415288f0866f 0x2d5c59a8aa703c6 0xcdc0d5810316c2 0x263c518833d06d6)) (q (w 0x24242b9894f119a 0x78219bc2a70b4a 0x180c1c08977058e 0x101c06885ed0372) (w 0x25c4466847308e2 0x2a9e0ca85628e8b 0x2a2c1dd83bd0e2e 0x8b43a2803d15e2))) (q (q (w 0x23c41b0835b047e 0xc6c18c81ed05a6 0x1d4c36f87390fa6 0x40c5b08b570732) (w 0xcdc48f817b0356 0x16942c78b33054e 0x263c5188b2909d6 0x25d44bd8971119a)) (q (w 0xcde4848573129e 0x25dc190c3210b89 0x180430185c70a62 0x1aac34d81e30a6a) (w 0x203c400831b0d5a 0x1b7c36a86d70e72 0xe543a987550eae 0x247c0bd835b06c6))))) (q (q (q (q (w 0x138408182d305be 0x25e42c986711676 0x242419b89730d1e 0x263c5188b2909d6) (w 0x25d44bd8971119a 0x2d6219bc573129e 0xcb23a2c12516ae 0x2c340eb81ff05f2)) (q (w 0xa9c300860312ee 0x20341b583970d56 0x1b7c545891f0ea6 0x1fc40bc817b02ea) (w 0x19c42c287450356 0x1a44349897912e6 0x25ec4ba894f066e 0x13ac09f88cd12e2))) (q (q (w 0x263c5188b290ae6 0xa9459a82a2827f 0x4fe2b3813e866f 0x13ae0e281c70549) (w 0x293c1a54337866e 0x293e1b58b688fe3 0xc6a599c17b0a5d 0x125c1e14b3583da)) (q (w 0x2d6616f834c9677 0x1d325afc1ed0521 0x19c435646dd8dba 0x2d9608181aa8e9b) (w 0x125c23780b31529 0x9cc22686270786 0x12f425c86670bf2 0x108c59485330a62)))) (q (q (q (w 0x7b42d94b29827e 0x72c2ce859096cf 0x2db6157828e96d7 0x1aa25b7c36b0d55) (w 0x1ac2ff4b718a9a 0x15cc4a74b7380d2 0x8b41a54b758846 0x2c5c31f82a296ef)) (q (w 0xfc5bcc27304a2 0x11cc23785ff0bf2 0x15cc4a784230166 0x4fc348869316d6) (w 0x28c42b388cd126e 0x2df6211847296f7 0x2de62ff8b790bf1 0x293e2b38a4f12f5))) (q (q (w 0x1abc0f68a011029 0x17f4152860111e2 0x14b429a8a4f045a 0x2de42c185910cce) (w 0xf1401f83df12e6 0x253c211847308de 0x233449b813f0ae6 0x247c518897b12e2)) (q (w 0x2cc2b38b7b1212 0x2a2c1ba8573129e 0x59c0bc891f110a 0x159c4bd817b02ea) (w 0x20564c781431462 0x191432383ff0941 0x19403385fe949f 0xb7c33884e096f3)))))))) (q (q (q (q (q (q (q (w 0x164448f86931212 0x233449b85ff06c2 0x25e407a897b12e2 0x4fc2118533097a) (w 0x253c0598a95102a 0x159c518898f0ae6 0x17e42de846a96f7 0x6542b1844d0892)) (q (w 0x138416f891f06b6 0x25ec34989090ce2 0x25e425d80f50a62 0x4fc2118533097a) (w 0x253c0598a951462 0x263c40a85670ae6 0x158c0ca835a96ff 0x17e4139844d04a2))) (q (q (w 0x12ec5bd8b7f16d6 0x14cc29884bd01ea 0x2cc21180ad152a 0x15cc4c7894f016e) (w 0x159c4668937027e 0x253a5bdc8151462 0x3bc2b984c11652 0x159c4b889370356)) (q (w 0x14cc29884d516f6 0x1302594ca31102a 0x2ca407785ff0cce 0x4fc299853109aa) (w 0x6ac5188567126e 0x2dd440a8b7b131e 0x4fe09f85671462 0x108c40ac567129d)))) (q (q (q (w 0x1a7a594c5731462 0x184c2fd4b758b92 0x282e505877896f7 0xa8a5bfc66f0d6d) (w 0x13742b04b81807e 0x92c1504b838d7a 0xc5c0f688f0970b 0x2e0e5c186b8970f)) (q (w 0x1ada5c4c3630d75 0x1ad42fc4b8b8c26 0x1a443498590971b 0x18dc592865a8b23) (w 0x25e44bb89a505be 0x11ac23a85671212 0x18043098ad70b7a 0x160c2ce859116d6))) (q (q (w 0x4fc2ff85fd06c2 0x2ca429984a50752 0x28141464b259462 0x26964bb89a5140b) (w 0x26925c7c6970ca9 0x16f423584970ace 0x2a3c2ce8b6b0786 0x14c42a985330752)) (q (w 0x2696518813f1652 0x186c35a835b04a1 0x2c9411689a50bf2 0x2a5400a84bd01ea) (w 0x29c29985311532 0x69c05680b3016e 0x28c4594813f00fa 0x2e0412849a588a2))))) (q (q (q (q (w 0x1c5c5ab817b0032 0x154c0d880d10a62 0x184c30c83c30946 0x17e40e385a10c36) (w 0x11bc1fb83a50bfe 0x154c55f4a9588e6 0x199c592c52d157f 0x16742c885bd0d2a)) (q (w 0xfdc1d28a950396 0x4fc4d2847308de 0x20524d2ca311652 0x263c4d288158ae6) (w 0xf42b38a8a934b 0x76c3458a4c952b 0x2d5e31186b89653 0x2dfa5c8c3090d75))) (q (q (w 0x9525bfc6550c02 0x15ac44b4b299652 0xa9c1c94b9391e2 0x2e5e0be852e972b) (w 0x14bc1ae85531651 0x2e6e3f587d89733 0xc4435b4b9d8e92 0x9dc1504b9f8d7a)) (q (w 0x9d41504ba184e6 0x2e8435e8ba384de 0x2e9e10d82a0974b 0xa9410d803b0419) (w 0x1a41524ba98542 0x1a2a5d6c3371757 0xb7c1a44baf8622 0x642758b029763)))) (q (q (q (w 0x2ed640887d49767 0x2ede2a984b90a59 0x112c296865f0d6d 0x2ee65db83c30aae) (w 0x8cc1a58b9d0bd5 0x2eb44b988f10b0a 0xfc1ef83630c02 0x6456b86bb0d6e)) (q (w 0x50c0bc817b09ae 0x14b438b85310982 0x25d45dc8abf12f2 0xfdc2b388cd12e2) (w 0x4fc239846f074a 0x2054518898f134a 0x1d241b4834a973b 0x17bc5dcc7d90db2))) (q (q (w 0x25cc5ce84070b0a 0x8cc0b388850286 0x26944ba8bad11e2 0x263c0d5817b15ae) (w 0xc1c17a4bad9462 0x1a045ddc6bb0cda 0x2eb44bc8691177b 0x163c1e1817b0a56)) (q (w 0xfc1ef83db0356 0x10744d2813f152a 0x263c38b801912e2 0x28c440a8425119a) (w 0xf0a5d6cb9d074e 0x6ac508852b177a 0x109438b8019083a 0x28463488471074e)))))) (q (q (q (q (q (w 0x1b5430087d50bd9 0xc6c337873b0d6e 0x2d8443285071542 0x8cc0f68a110206) (w 0x263c09f833711e2 0x28c440a8425080e 0x1a444848bad12ea 0x23344d289710b1e)) (q (w 0x1a3c4b98b9d074e 0x2eea508cad70ace 0x13bc2d84bbb8d22 0x1b7c39c87c10636) (w 0x25dc4dd869b0ffa 0x19bc34083c3092e 0xec0d5852b1776 0x107409f8a1103c6))) (q (q (w 0x10944c787170032 0x20545d684711462 0x25c42c786911212 0x2e741d388cd134a) (w 0x13be2b3868f12e6 0x1adc24b8ba50c45 0x19ac32f83c3167e 0x13bc0bd852f0972)) (q (w 0xe9c4c789a5027e 0x28c45ce8425083a 0x2eb42388971119a 0x6e2277c8150ace) (w 0x2a0c1c386230936 0x130426b86bb0d6e 0x5ec0d5852f0246 0x1c5c4b886a1067a)))) (q (q (q (w 0x24243a281aa8f83 0xd1c1a582df0286 0x17b43ec86d90e92 0x18fc15088f10466) (w 0x180413d82570c46 0x4fc35d86b706c6 0x107420383a7131e 0x23345188b9d084a)) (q (w 0x11c44d2897512e2 0x284656b8815175a 0x17b2541c4d70981 0xa8447882331772) (w 0x180430f863f04ae 0x2e742128407027e 0x25d44668a31102a 0x13825dccad7134a))) (q (q (w 0x1a4c4848bbd85be 0xe3c0ea8275161a 0x2b5c4b88bb90d7a 0x59c44281430cde) (w 0x28443438a830a5e 0x645d684710f82 0x107421288cd0e2e 0x28c440a8b9d074e)) (q (w 0x13bc4bc89a5131e 0xd2a5dcc567027e 0x8cc1588b6396c6 0x25d409f8ba511e2) (w 0x2b5c1c78363134a 0x26ec3498908871f 0x1f943a4863316b2 0x1f4c3ec86df0db2))))) (q (q (q (q (w 0x2e8447882330bda 0xe3c35e86010c46 0x101c3438bb912ee 0x2b5c23a897512e2) (w 0x2a0c29781670286 0x2eb423887c11422 0x107421288cd0032 0x25e409f89a5102a)) (q (w 0xe9c38b84ef0ace 0xe3e4c78a31173a 0x107431181db0d15 0x25c440a8a31173a) (w 0x2ebc35e46d9934a 0xe3c1e184970db2 0x13bc4bc87c11422 0x1c5c00c8bad08e2))) (q (q (w 0x10741d3898f027e 0x28c440a8b9d084a 0x26942b38971119a 0x78c19b88f0871f) (w 0x21942838aa10646 0x269434a8b610cc2 0x19bc0818527084a 0xe9c46681ab0e8a)) (q (w 0x2e741c78529102a 0xc8e2b3898f1462 0xc8c3478bbd12f1 0x14a40d587451212) (w 0x2e741d388cd071e 0x159c40a8a31131e 0x2d5a191c66f15ae 0x11c40ed8307092e)))) (q (q (q (w 0x26940768a9505ea 0x25c455f8425083a 0x14a40d58745027e 0xe9c2b388cd071e) (w 0x2054518898f173a 0x163c33644ef8646 0x47c0dc46d98d1e 0xffc2e2803b1516)) (q (w 0x11c424c84250b26 0x13bc36c869507b2 0x1d144d285270646 0x263c46685290356) (w 0x159c4b88abf102a 0xe3c2ad8b9d074e 0x11c2191ca31027e 0x2a5431184ef892e))) (q (q (w 0xd6c1ae80ed04e6 0x109420e89a50d6a 0x159c4b88abf102a 0x14a40d5813f074e) (w 0x263c5188b9d071e 0x12640dc47498646 0x1bc54a812308e2 0x2afc2b9834f01da)) (q (w 0x6ac1d3856712e2 0xe1c03d898f0a52 0x2e74212841d0646 0x4fc1c7855b102a) (w 0x7f42e2406f9462 0xffc24c81b916c2 0xb1406947c188ca 0x2a541fd811f0372))))))) (q (q (q (q (q (q (w 0x1b642c987c108e2 0x1ec0f0806f167e 0x269435c83870706 0x233440a8425083a) (w 0x25c455f855b0a4e 0x6ac09f83a70ace 0x28c45ce838f0a52 0x1be3a48323131e)) (q (w 0x1984076830905ed 0xc8c03786b306b6 0xe3c29481ab0e8a 0x263c09f8567119a) (w 0x2e741d388151462 0xc8e31f862280df 0x190a1c7c5850bdd 0x286c14643fb8baa))) (q (q (w 0x1d260f58b488e8b 0x17bc1468b4d0fa9 0xd741c481b88f83 0x1f6603e8a048fa7) (w 0x17a2508c17b06c1 0xa9c3244a1b8c02 0x2a8626e86bc952b 0x2d361d383a90a65)) (q (w 0x1d843c4c8090f11 0x1b64337869c96af 0xc5c18d82d309ca 0x1b7c36b87fd0e7a) (w 0x8cc5af87230e4e 0x1a545a184bd15ae 0x26944ba897100fa 0x2cc46680190502)))) (q (q (q (w 0x20540568567126e 0x7b418a85a51462 0x263c2b9806f1532 0x1f0c2e385ac8db3) (w 0x1f544bb86d50c92 0x1f042f782a70566 0x13a4299840708ce 0x29c420807d094a)) (q (w 0x25e42c28a3102ea 0x2b7c56b82330d22 0x6414086d91212 0x233440a80ad0166) (w 0x26942b38975126e 0x263c2b9806f1532 0x1f06157828c89d3 0x1f023e1c6d50e4a))) (q (q (w 0x8cc053884100fa 0x1b644848adf15ae 0x2b405980190502 0x25d449b88cd102a) (w 0x1bc54c89a50ace 0x1dc25a1c98f0ae6 0xecc20b87611012 0x22141f2834b029e)) (q (w 0x1ae42ad8abf06c6 0x10e433786730a62 0x17ac32a84070c02 0x1d1c3ea87f30bde) (w 0x13a45a187250daa 0x25e456b85850466 0x1b64484869115be 0x25bc49a856d027e))))) (q (q (q (q (w 0xa044d2897512e2 0x640ba85731532 0x159c49b80b3119a 0x28c40378815015a) (w 0x1f9c5cc44e9931e 0x269409f8b4101ea 0x15cc54c828112e2 0x233400c81750d1e)) (q (w 0x205405689370166 0x13a44b98a3100de 0x171236ac567131e 0x1a7c55f85c707b2) (w 0x19bc1b184e50d76 0x13841a3831903c6 0x1b5456b82df1372 0x1b5c3a987fd0e7a))) (q (q (w 0x4fc39187270dbe 0x25d42b98a9900fa 0x2694347859312f2 0x205449b88cd12e2) (w 0x1a4c4848a3100de 0x159c4c784e912e6 0x15cc54c807d0f82 0x1bc40a80a71082)) (q (w 0x13963a38567131e 0x1ce418b820f0e91 0x138436f81e10cea 0xb4c1758753070e) (w 0x2b5c5a086d506ba 0x232c09f822d0466 0x25d44b8896f126a 0x15cc54c8281134a)))) (q (q (q (w 0x5d4347897901aa 0x24dc05988cd0032 0x28c40378815015a 0x13a44b986931212) (w 0x139209fc567131e 0x29c420813f0f86 0x15cc2b38a99102a 0x1be4c7806f00fa)) (q (w 0x2c0a09fc67112b9 0x14ca270c0b3016e 0x171c2e244e58846 0xd840e38b3e89d3) (w 0x23ec157884a8dab 0x1b6614082b10daf 0x1f1236bc9a70dad 0x18c23747239006))) (q (q (w 0x1c9e26c83c28e4b 0x14ba39cc0b708dd 0x76c168473d8886 0x191c11385dc8e93) (w 0x13541e147718c86 0x1f0e283869c8f83 0x1f923eacb7f0bd1 0x19bc34d47f3953e)) (q (w 0x233612682a4902b 0x18da4c7cb9b0bd9 0x2dc23947458e8a 0x217c42b8018934b) (w 0x1b7c40686ae90af 0x145a287608dbf 0xb745a349b98766 0xc4434642dd85aa)))))) (q (q (q (q (q (w 0x73c00c468d8d66 0x1ace1788360839f 0x23b226dc4db0d6d 0x15b44774a318ae6) (w 0x2b7e0f688689533 0x15f22c7c59d0b1d 0x1edc3f64a919522 0x155c21085308fdb)) (q (w 0x2d06211846a967f 0x23fa5a1c0831069 0x1b340e64b458d76 0x67c4f1857c8d9b) (w 0x14ca5afc53516b3 0xdd41a5473d8e7a 0x17062e08b6a96c3 0x27b25ccc8110e05))) (q (q (w 0x27cc2be4b9d8ce2 0x2ebe575881e975b 0x14ec5dcc6c10a3e 0x10444dc4bbd8aca) (w 0xdf459b44098812 0x14b4035842c977f 0x2ad40d14bc18a5e 0xdf41ca4bc38632)) (q (w 0xc24332868a978b 0x2a8e5518394978f 0xd6a312c44d0c49 0xd1432d4bc982f6) (w 0x1b7c3ce4bcb8bde 0x17dc1b046df8a3e 0x17a23cec17b0a66 0x2e643cf4bcd8c06)))) (q (q (q (w 0xecc52d87849733 0x129c4dc448f891e 0x171c32447858962 0x1a7c5e7c2a714b7) (w 0x52c2914bd18732 0xc441ac4bd3881e 0x5240cf4bd58612 0x2f6629d852297af)) (q (w 0x137a5d3cba70549 0x1c9226fc471006e 0x29ec2be472580d6 0x1dda5eec52117b7) (w 0x1420c86d10ea2 0x2f8630c85f897bf 0x1fb43da4be3883e 0x1604574845a8fdb))) (q (q (w 0x12040d8883297cb 0x2fa61ad88e697cf 0xd725f5c9e7033d 0x2ad418c4bed86c6) (w 0x23ec30988fe956b 0x2fc623f863297df 0x23ea5f9c47b0b01 0x1eb4309858108fe)) (q (w 0x206c29d881d11fe 0x2eb25fac6c1175a 0x86c1054bf78a6a 0x1ef42c585ac97f3) (w 0x2ff60ad8bea97f7 0x209636088250f31 0x1ebc2be4bff89ea 0x14ec354880f1022))))) (q (q (q (q (w 0x300e40f86c09803 0x942602c54d1759 0x239a603ca3f04e6 0x21e2604c89717fa) (w 0x14f447f8c0b8712 0x14ec5a28c0d8a76 0x1a0460088fe968b 0x14ec5d64c018cde)) (q (w 0x2d1629a8b44981f 0x30462be87ed0c65 0x204440f4c1388fe 0x3056360880f901e) (w 0x1dac1d94c178d52 0x14ec23f8bee8ed7 0x20743d6857d0b02 0x30662c185fe97df))) (q (q (w 0x16b43608abb0f8d 0x30623e3c8fb0b92 0x27dc34f4abb84e6 0x23dc47d85c90b5a) (w 0x306605681aa93ef 0x1b02539ca730d5d 0x30763f58c1b9046 0x16b23e3c7c711ed)) (q (w 0x46c4f44a45948a 0x29843544c1f912e 0x1a0447f853b0af6 0x1946034c218cde) (w 0x3022603c6690bfe 0x302605c806306c2 0x69427985190af5 0x1fac38387970f66)))) (q (q (q (w 0x23ec2e486330fd2 0x225c08d8c090936 0x11d403e88f70c02 0xd641b588e68e0f) (w 0x1edc40b86af06c6 0x23fc29d857b0f6a 0x1c1c05384a30c26 0x2394603866d0be6)) (q (w 0x22d42808c210d22 0x11d423983bf0c02 0x1c1e47583e308d6 0x23c23d9c11b0345) (w 0x1c1e4778a990e0e 0x291240bc56f17e9 0x1e625fac5c908fe 0x46c5ff4c078f6e))) (q (q (w 0x1b0440786ae97ff 0x205e2808816901f 0x1b041a686dd104d 0x205e40b88f09813) (w 0x1c1e477870711da 0x2394280811b16bd 0x225c4788b930d22 0x14cc54d852d0286)) (q (w 0x1c1e47588b50e0e 0x23bc47886011801 0x14044784b5f9532 0x2f125afcb5f1727) (w 0x15f443c87b9138a 0x27ac5954c01835a 0x23ec610c5c91657 0x23dc60788ff0c26))))))))) (q (q (q (q (q (q (q (q (w 0x308e54c88ef11e2 0x209c3a1c75f0e85 0x43c612c6c10632 0x308e5c98c22984f) (w 0x22d454d8bff112d 0xdd44074a9b91d6 0x21e43368a3f11ce 0x23ac29a855509ba)) (q (w 0x14bc5c98a9a9853 0x19b254dca311852 0x154c340852f01e2 0x641e78a9b11fe) (w 0x308c211842911da 0x1c1c2f8869111ca 0x23dc30088eb116a 0x11bc01c846a8e0f))) (q (q (w 0x11d44f9857a9537 0x2912614ca9b1847 0x128c0518473078a 0x29162e48a9b08ea) (w 0x291447683cf17e9 0x23b2522c8f111f6 0x2dc443c4bf59536 0x225c40e8167101a)) (q (w 0x14043608bff1036 0x23dc1e788ff0c02 0x108c4768a3111e2 0x13745af852d0a5e) (w 0x1a44472866f0d02 0x11d423f8bf496bf 0x9cc1288b451822 0x29142e485830bfe)))) (q (q (q (w 0x23dc30088b511f6 0x23ba5b8c8f1000e 0x14ec61488ed102e 0x14045b8861311fe) (w 0xefc3838b5f1532 0x23fa40bc8ef11e2 0x14d429d8b451776 0x205c2f88bad116a)) (q (w 0x2d7c00488f10a02 0x205e54c88ef0e0e 0x1fa63198c1d0fd1 0x23d45228abb0c4d) (w 0x942522c8f70c02 0x2aee33485ff06aa 0x239a4f8c11b13e1 0x2dc61b1837506b2))) (q (q (w 0x203a5ddc8111805 0x2aec33685f316e2 0x21e40378a450c2e 0x2edc29a855511fe) (w 0x180445a85330a5a 0x1c1c5af8007077e 0x2f9c22d45f3902e 0x216441187eb0efa)) (q (w 0x2ffc61386c1112e 0x23c4383c8e50a02 0x23b451882d3079e 0x101c2f884230cda) (w 0x1a445af88170be6 0x1d0c18e45f391ee 0x17ce34785f2901f 0x225a40bc47f0afd))))) (q (q (q (q (w 0x2a6c1f148b5814e 0x6bc44b43e388d6 0x50c4f84a4590f2 0x14ec2808c1293e3) (w 0x23bc47685c911e2 0x23dc2968a9907c6 0x112c22684450c02 0x186447f861511f6)) (q (w 0x23d447585f30786 0x298c35745f38d1e 0x13c45f7879094c7 0x67a55dc8ed079e) (w 0x20942784b5f8236 0x1eec404876096e3 0x11f433c858b0766 0x1f2431989e10b5a))) (q (q (w 0x20743db87e50ffa 0x172427887910f32 0x17242d64679879e 0x1e544e786328ec3) (w 0xf3c33c84f108f2 0x2ab427946798b92 0x1d941d947998f62 0x273e5ed851e8ecb)) (q (w 0x1d1a507c475141d 0x2ede1a587479776 0x19e25ddc03708e1 0x23fc4768a311726) (w 0x111430c844b07c6 0x23ac47988b311d2 0x23ec47b86010bc2 0x28c62808c208cf3)))) (q (q (q (w 0x2a6447888f711f6 0x23d433c83c30972 0x17cc252864d11d6 0x101c1f146798d1e) (w 0x1e842bd851f08ea 0x1e5440e88030f5a 0x300444b47a18f22 0x13cc087811b10b2)) (q (w 0x14ec47288eb0f42 0x23c447b85011576 0xf0c25c88ef1532 0x19e4309861511fe) (w 0x17cc252868f0d22 0x303a2f9c8eb11ea 0x2d8447346798aca 0x2a660ad834c8f43))) (q (q (w 0x1b3c2e587ab17f5 0x12c401080050f0a 0x118427884f50822 0x1f243bc87911352) (w 0x1ed43d687b7103a 0x11fc1e785670af6 0x172e0ad85228823 0x183a3b4c7690765)) (q (w 0x276434c460f84ce 0x117c574857e9577 0x239a574c481010a 0x2d860ad814b1816) (w 0x9c25884a70811 0x16cc22d84f10b9a 0x1f243bc87910b5a 0x1ed43d687b7103a)))))) (q (q (q (q (q (w 0x129e1e7857b158a 0x1e4625b8b570765 0x14ca3d2c7b70f49 0x30743be47c982fe) (w 0x2f6e08d831896af 0x2f6444b81590f09 0x20cc20380a7177a 0x123424283e308e2)) (q (w 0x1eb43cf857b08ea 0x206c40f881d1022 0x1b041e283cd07aa 0x22cc47488fb0f8e) (w 0x14ec47b88eb11e6 0x1d1e3a383488f3f 0x15f240fc5530d6d 0xe525ecc53b0f62))) (q (q (w 0x2fbe34f8be7939a 0x37c2e684770f21 0x13d427885ad08b6 0x1fac3ca87c50efa) (w 0xf3c41088231006 0x14ec35b88fe8efb 0x23a425387918a6a 0x2392253c8f31166)) (q (w 0x101c5f247958236 0x14d456947c58bf2 0x1b045d785208fd7 0x23c42808c0e9043) (w 0x1ae41b18bee9047 0x23ec2e4882311fe 0x23c428088f70be6 0x2fbe2e38644975f)))) (q (q (q (w 0x20141cc869f054e 0x15ec3da87b70eb6 0x208c47f86b70a6a 0x23d45d7877108ea) (w 0x208e47885010be6 0x23dc3e3c3cf0f8d 0x101c1698706975f 0x2ebc2c185f90cda)) (q (w 0x1c1e34888f7079e 0x108c29a8c2307c5 0x23ac38388ed140e 0x23bc47885010be6) (w 0x14d42bd47079046 0x207420387ad0a5a 0x160c360881b0efa 0x131432688f311d2))) (q (q (w 0x14043e2850111de 0x1e823bec8f7079e 0x1c2c5af88970f3a 0x1ee43db875f0e96) (w 0x8b433481430f6a 0x17e4299857b10f2 0x108c29a85550bfa 0x23fc3be88ed140e)) (q (w 0x1c1c3b88475103e 0x23c4280882311de 0x1a4447285f311ea 0x1adc3cf88fe8cd3) (w 0xf8c2fc84490b06 0x1e4420888ed083e 0x23ac47988b311d2 0x23dc47d84330bc2))))) (q (q (q (q (w 0xf8c3e388ec8823 0x17e429685830892 0x23ac20888ef0842 0x129c477441191ee) (w 0x23b42fc852d0b06 0x11d424984410892 0x23c428084110ee2 0x23ac47a86690786)) (q (w 0x104647b85f30c9a 0x26a2253c3cf08b5 0x2f6447f4669879e 0x108c1e188ef0d02) (w 0x1dec33488ed083e 0x23d44f088011006 0x1c1e203866f11d6 0x1eb443c854d0af5))) (q (q (w 0x1de444b881d02ce 0xf3c297845b13e2 0x101c47588ed0856 0x200c400869c8e17) (w 0x1c2c21188ef17b2 0xf0c34084dd11fe 0x23ec3b884750882 0x1b447885010e0e)) (q (w 0x19bc32e85fb0bf2 0x17cc47588f50822 0x1bc34888e511ee 0xd3c13782508823) (w 0x104634784108e0f 0x2daa385c0850341 0xe942e0474b8756 0x163e0e5858e8b83)))) (q (q (q (w 0x82217cc1c905f1 0xea425f4209838a 0x1a2e2d1868a897f 0xf822c9c1cb0b25) (w 0x72417b43e1874a 0x9460e3825085ef 0x95a129c1c704a5 0x71c12a4257838e)) (q (w 0x10ae1d3842a84ab 0x130a260c3a90981 0x71410644c38752 0x1a262d18688841b) (w 0x96217ac1c905e9 0xe9c2174259838e 0x188e2d08622885f 0x10c2216c3a70859))) (q (q (w 0x167c2ed4431874e 0x177e2cf85de8bb7 0x1882313c5a10c4d 0x167c2ee46218b42) (w 0x138605684e08bbb 0x16423bcc3a91505 0x168c5e345918396 0x1a3626e868c8ef7)) (q (w 0x8ea383c1c90e0d 0x165c2e9423b837e 0x19fe2cd867e8ba7 0x106220dc39f0835) (w 0xe7c20b4419873e 0x8f60df823c882f 0xb92173c1c105cd 0x6f40f942e58382))))))) (q (q (q (q (q (q (w 0x18462cc861083e7 0x12da306c5990c19 0x6fc11c44b78742 0x7de0de81f68473) (w 0xf5a0fac1bd03e9 0x70c2c443d7873a 0x161e0e185868b13 0x292a2c5c1c30b15)) (q (w 0x1684191477d8ad6 0x1e462b889c08647 0x2ea23cec0ab1199 0x15ac51944eb89d6) (w 0x1e861cf8bde8f3f 0x2d223dac5671475 0xe7c20447c5837e 0x10262b48be4873f))) (q (q (w 0x2b123c2c3a10f09 0x15945ee47c78ace 0x200e0e38b289003 0x12367c6cf0009) (w 0x1b1c00246d18da2 0x1b2636480048d8f 0x732002c6cb0009 0x1c3c0e646cb8e1a)) (q (w 0x1c3e38881cc8e1b 0x732388c7130399 0x1d8c1d941cd8e2a 0xece3b383b28e27) (w 0x1bf2360c8270d81 0x1edc37a46fd9022 0x1bfe3db86fe8deb 0x1bda378c75f0de1)))) (q (q (q (w 0x20243dd46f78ebe 0x1d7e404876c8e2b 0x1c62376c8090dd9 0x202438e47199012) (w 0x1b1e40586c68e3b 0x1c4a386c80b0e19 0x1fec37147139016 0x1b263fd86c88dc7)) (q (w 0x1d92387c7fb0e1d 0x1f8c3c347638ff6 0x163f180048ecb 0xeca388c7e30e21) (w 0x1eac3ba43b38fc6 0x1db63d5878c8ecf 0x1da2367c7ab0d9d 0x1d4437247698f56))) (q (q (w 0x1bae3a886ea8dcb 0x1cda390c7510e41 0x1d4436847378ea2 0x7160e280188da3) (w 0x620e9c1d30031 0x6ec00c41cb8396 0x71e0e380188377 0x620e4c1c90031)) (q (w 0x233c00c41d183a2 0x1dd644a80188ea3 0x623c3c8d30031 0x236c00c478d91be) (w 0x1ede43b80188f57 0x623ddc8d70031 0x2c0f040199062 0x4600881e08017))))) (q (q (q (q (w 0x78200ac01503c1 0xe8c2c441e19182 0x161e1d185868b13 0x16222c5c3a30b15) (w 0x16542c345898b2a 0x162e2ca858a8b0f 0x164a3f1c3ab0b1d 0xeac2c845938b3a)) (q (w 0x1dee26b877a8b23 0x72a346c5a30d19 0x22fc0dd41cb8756 0x1d4649c87508377) (w 0xc8a0f0c93b03c1 0x22743ba43238896 0x1e1e49f87868eeb 0x1eaa3c6c9490f19))) (q (q (w 0x21fc3db47ab928a 0x1eee4a087ba8f6f 0x2d7a00cc83b0031 0x2b5c51c47fb8aea) (w 0x141427e87689013 0x20461e2846a9017 0x149427b819d08c5 0x306c5758aad14da)) (q (w 0x129a40dcc03151a 0x177432444a7881e 0x2076597827703aa 0x722411c9eb1405) (w 0xe52413c0110016 0x103c5dc483186d2 0x17342e789fc90ef 0x2256034825490ff)))) (q (q (q (w 0x230600780f30da9 0x1cd2466c9c5072d 0x2acc27948cf8d9e 0x10741f148d38d3a) (w 0x236e30e877091af 0x237e2318aef0341 0x10ba49dc1a1112d 0x26a6238846b00ce)) (q (w 0x190c3248277165d 0x1aec13d86229383 0x280e08986d093e3 0x1b4a51cc1a30232) (w 0xf1c4dc4a4b86f6 0x2adc1cc4a8387a2 0x2b5e5ab845e958b 0x1a7a577c06504a9))) (q (q (w 0x171c594c399139a 0x2d263238643054e 0x2c0a5abc6d10f1d 0x2d7e00880150016) (w 0x14ba5b5c0090309 0xe7a5d4c143094a 0x14144dc4baf896a 0x2a1654285209773)) (q (w 0xe52469c10f11a5 0x2a143564bc7956e 0x1aa2542c37502a2 0x2b1c28f86550bc6) (w 0x1c57884708bc7 0x2f762178bd980ce 0x1aea5efc6010bf1 0x29d43564be589ae)))))) (q (q (q (q (q (w 0x29d6338854306fa 0x189a5fac3631571 0x17e42ff8bfb84e6 0x300608784f297ff) (w 0x2f1a605c0370389 0xd8c1cd4c0f86c6 0x18343b487de9823 0x174a60ec2691827)) (q (w 0x11ca3e6c70d0f9a 0x2a6c5814c2380fa 0x502614c52b0e4a 0xb5c18b4c2b8096) (w 0x30be1b58394985b 0x2a12618c9eb0ea6 0x5d45814a858a86 0xdac5514c3382f2))) (q (q (w 0x1b443b783d6986b 0x27c64f886b6986f 0x2ffa61cc1430a61 0x50c3fd4bff8846) (w 0x30f61b58ab89877 0x1af23aec75d0731 0xc443454c3f8622 0x2b8e0a18ae28623)) (q (w 0xc4635b83110d79 0x1842620c4430bf1 0x2d7a621c5e904c2 0x303435e4b5f91ea) (w 0x157c1e14c0d8a6a 0x311635e855f8aba 0x136a623c6d30fc1 0x2f2c29244d989b2)))) (q (q (q (w 0x312630186a889b7 0x190a306c7dd0c19 0x1912625c3f907ee 0x1ef2626c64707fe) (w 0x6cc42c476d8eda 0x184c2f688f890b3 0x173434f4c4f8c02 0x10ec21b845a98a3)) (q (w 0x1b044e28bd098a7 0x315623a8a8d1396 0x13c427a80df096d 0x16042808c5498af) (w 0x31564f28a690a02 0x154262cc4450859 0x27d22a8c7630f52 0x315447d87a988fe))) (q (q (w 0x10842fc4c5b8a02 0x11fc2c04c5d8c2a 0x18e421f860e98bf 0x1aea307c5c90c66) (w 0x17a2630c66f0fce 0x15f2631c43f086e 0x3122632c39514d6 0xe1c12a4c498ce2)) (q (w 0x19941ad4c6786c2 0x1e642be4c698d76 0x31ae0b8835a8f33 0x190a636c54d0af9) (w 0xc1c17b4c6f88ea 0x31ce1b08c7186ba 0x15ec3d889cb0d3d 0x100c52a457b8b92))))) (q (q (q (q (w 0x274430743fd87fa 0x100e2e4857b0a6e 0x93c2bdc16d06b9 0x31d607f80f693a3) (w 0x31de29880f30981 0x230263cc3cf09e1 0x31f62608c7b81ea 0x189a62dcc5b11e1)) (q (w 0x31fe2ff85f9048e 0x32061dd85d51381 0x14c2641c61d0621 0x3c0798c85885a) (w 0x27b2643cbc10982 0x120c4ef4c898cde 0x271463089ec93bf 0x184c5a44c8b8d82))) (q (q (w 0x15642aa83c2991b 0x17fc2268bfa8aab 0xdd453145598bf2 0x101c3ea4a638a9a) (w 0x1f562978531094a 0x2fee259811309ed 0x68a63bcc770a59 0x14ba647c0cb0272)) (q (w 0x10845f04c9182d6 0x186c1c386bc97c3 0xd7407882f69927 0xce432a4c9586b2) (w 0xe3435e4c97951a 0x2d7a64dc61b1933 0x1b425afc38b071a 0x239c26d8237096a)))) (q (q (q (w 0x14e429b8c0d0ed6 0x17bc45988e911e6 0x2eba26dc5e90c02 0xdac5484baf8956) (w 0x14f464d8878993b 0xd9c3654c9b8a6a 0x20942578c78993f 0x328623a864698f3)) (q (w 0x14f435d8b5f10f1 0x42c0cf4ca38a6a 0x1134222852c994b 0x32a622483c2994f) (w 0xd6a61cc5351871 0x5ec1ae4cab85e2 0x32be1bc8394995b 0x2912658c61f0d71))) (q (q (w 0x31da522c15b02a2 0x32ce5ff8559077e 0x32d603e84e11275 0xf5a65bc41d18ed) (w 0x1b443d0876f0762 0x1484014805d01b6 0x1dbe27984f10a3e 0x14cc0a18c331275)) (q (w 0xf1403e84f1094a 0x24ee235846f1536 0x1cba65cc27304a1 0x2c0a15fc2bf0e1a) (w 0x281a397c0a3013a 0x300265dc4dd09ae 0xefc65b4c018a06 0x18c63188398996f)))))))) (q (q (q (q (q (q (q (w 0x28e60d081471471 0x14c2659c4231965 0xb5c32b4cbd8aaa 0xa41eb4cbf8cee) (w 0x1dba1ebc4f309e2 0x14045d6476f895e 0x1dee3bd86be9983 0x14c4614c0f31851)) (q (w 0x2892661c423140e 0x50c07984f1196a 0x108c5038531094a 0x33164ec857c944b) (w 0x1b4a663c3bd0ac1 0x16ba664c2b70576 0xc62665c5cf03d2 0x33044784ccd8ca2))) (q (q (w 0x1c9e2218726999f 0x14ca668c42708dd 0x190a669c4bd02fa 0x124c59d4cd5888a) (w 0xff426c83c29677 0xefc28943fd8c26 0x111440e44d98776 0xbd618382f4903b)) (q (w 0x1dc24e0ccd51381 0xbcc1b0481d903a 0x17e422187c099ab 0x17cc32f86670d6e) (w 0x17ce47a88eb0822 0x1aec33683510a5d 0x1dba3e0c6810972 0x15f43d68ab114f2)))) (q (q (q (w 0x335e39982e48edf 0x196a66cc22d0bdd 0x56c5f44cdb85a6 0x2cb25b0c14316c2) (w 0x13d42c0807d078a 0x284c5588a690346 0x1a7440387fd100a 0x11ca596cc5b11da)) (q (w 0x2ac45124be987be 0x16043dc87ad1426 0x14d4661847511e2 0x289662d88ed199e) (w 0x14ec4778cc38a02 0x1a7266ec8f1199e 0x12ec2974cdf8ffa 0x1a4c3ca8b2c99c3))) (q (q (w 0x23f447f88f10ce2 0x1b0c1f78acc8f2b 0x46427680570b5a 0x14bc0a18beb0342) (w 0x195c32a80e5094a 0x101c2f785e90d46 0x1c8c2c084751276 0x1b6c6038bb516a2)) (q (w 0x27946018a8d0f5a 0x1e5447b858513d6 0x14d445988e911e6 0x14ec47785490a8a) (w 0x316c47688f1199e 0x23f447f8cdd11f2 0x17ba3cac8f10a02 0x30d4473493b846e))))) (q (q (q (q (w 0xb4c0d584e11182 0x1fd427986590206 0x12943388cdf1562 0x59c29884230a5e) (w 0x316c47688ef0a6a 0x21e447e8795112e 0x23fc667853b0a9a 0x1e56478850111e2)) (q (w 0x2392460c4bd1921 0x225c08d8b2d8d22 0x13c41e2847109c2 0x1fec5964c3589e6) (w 0x14bc0a18167112e 0x160423a8c35094a 0x27943d686db180e 0x23b43ca88c113d6))) (q (q (w 0x23bc2a6887918b6 0x14d447888ff0a76 0x1e564788501199e 0x239c47282ef16c1) (w 0x21640d08a330efa 0x1df603e80a7112e 0x17e42fd842704a1 0x21663098c9b181a)) (q (w 0xe5c2928a45134d 0x1ee43d689c514f2 0x1d7c41283d69183 0x316c47488f3159a) (w 0x12242c048ff895e 0xd8c47388c111fe 0x14e429a86bb168a 0x12bc4788ccf0a6e)))) (q (q (q (w 0x2aec2c048c18f2a 0x19bc47f84890ba2 0x14e423584071182 0x23f44788ccf0a6e) (w 0x169462d88ed11de 0x1df439748c191f6 0x2b343af83d68e5f 0x1df42e8869e8efb)) (q (w 0x14e429b85a51562 0x23cc4748c5b199e 0x23bc25787ad11f6 0x16043d889cb11fa) (w 0x174647888c108ea 0x1744460c3c516e1 0x174647788fd095e 0x19144e282a71821))) (q (q (w 0x2d7c32a85d70fee 0x2e2c2c186bd0cde 0x14d42e888590c26 0x23c4667853d10f2) (w 0x23b447788fd095e 0x11c22e8c79518b6 0x20cc397c3c50e5e 0x160451684f108ea)) (q (w 0x27943d686db180e 0x1d2c42c88fb13d6 0x1e5462d88ed0ba2 0x23c4667853d10f2) (w 0x174647788fd095e 0x301c2c084890ef9 0x23ec4f589e50f5a 0x239e62d88e911e6)))))) (q (q (q (q (q (w 0x2a5247fc3bf1905 0x1aec6518c110bae 0x2ac44e28cdf0cde 0x26a41e284f10f36) (w 0x1694473853511fe 0x174466785390a6e 0x1e5447e88ef095e 0x239e62d88ed11e2)) (q (w 0x13c43be83eb0d3d 0x1eb43d88ab11396 0x23a447984750b02 0x14e462d88e70b4a) (w 0x12bc4788ccf0a6e 0x1b423bec8ef11fa 0x3743b584db082a 0x13c432d8029079a))) (q (q (w 0x1e945da8b5109e6 0x16144f28c03180e 0x174447c877d11ee 0x1e5445988e911e6) (w 0x23c466785370a72 0x140447788fd095e 0x330c47844db91e2 0x5d444b45d189b6)) (q (w 0x1f40a18cb50342 0x1ec623a89f48efb 0x225c61983df08e2 0x23944f387fb0efa) (w 0x14bc0a188f10d26 0x23b46678535094a 0x22d2473c4db18b6 0x28b427988330236)))) (q (q (q (w 0x27ac4f287ad180e 0x22d662d88ed11f6 0x1714324821b0411 0x2cc25d83c30baa) (w 0x14bc3d9889709c2 0x1f447a88eb0efa 0x2394235841d08e2 0x1a4c47288b513ce)) (q (w 0x333c29a88f108e2 0x164c62d88ed09b6 0x230447385d111d6 0x140447887b111ce) (w 0x190c47d45d191e2 0xf142d685c70c56 0x17a423a84710c02 0x2ed439185810efa))) (q (q (w 0x300c54687ad0db6 0x23e42c289eb13ca 0x14b42978a07080e 0x23b4667853511e2) (w 0x174447b84db18b6 0x11d4614462b91fa 0x2ed45a885810faa 0x16144f58c030f5a)) (q (w 0x289426d477d91f2 0x14d4478862b0efa 0x23b426d8795199e 0x23f42e888f718b6) (w 0x174622583c289b7 0x295226dcb9309b5 0x2d7c20885d9092e 0x184c5c586bd0cc6))))) (q (q (q (q (w 0x14f443c853510b2 0x27dc509872e8823 0x20cc2c5869f100e 0x2b3423a848d0e2a) (w 0x23dc1f285c90806 0x104447d868f0be6 0x23b447488f30bc2 0x136c32686a118b6)) (q (w 0x21e429b85390f2a 0x23c466788ef0a7a 0x104646d83c28807 0x10445ec83bf085d) (w 0x14c06345f387c6 0x313c3c2804500ae 0x43c08e82a70b9e 0x192434f84910a2e))) (q (q (w 0x1b943c184f109ea 0x1c4c1e28c4b07f2 0xeec1f289a90ed6 0x11d45ba88fb0be6) (w 0x29a44e58bb50b02 0x2a3460186ef180e 0x1a3c47288f713ca 0x23d447584030d22)) (q (w 0x23b445988e911e6 0x14e426d879518b6 0x23c466788ef0a6e 0x188a063c8f10a02) (w 0x18c434f43e5877e 0x29a44e587530b02 0x100e4f28a8d13d6 0x10745478c290a59)))) (q (q (q (w 0x18ae34784da8be7 0xbd22f9c44b0be5 0x14bc33680f106a2 0x1f42708c1e86a3) (w 0x109458183db08e2 0x12f461483c30a62 0x1a4447283510972 0x23b42f988f511d6)) (q (w 0x1ec435b86bb18b6 0x163c667853511e2 0x1e5426d8a2511d6 0x31e644862b018e) (w 0x31a1a8c7ed0c71 0x13ca063c8f10a02 0x12bc27844db895e 0x17ce3388aa289c3))) (q (q (w 0xd2a315ca3f06b5 0x3d4260463194fa 0x1b9613b86b88cc7 0x14821a8c3510b01) (w 0x14ec64e471382a2 0x1cbe124835c8e2b 0x2ae23bec1611171 0x92c1b0478386d2)) (q (w 0x1ec61b483968f2b 0x29023bec1630ef9 0x93c1b047d594e6 0x201e0d7887a8fdb) (w 0x216a419c8350a7a 0x2eb242cc11f0a06 0x144463248798a22 0x54c0ab86d0912f))))))) (q (q (q (q (q (w 0xaa415586ca9167 0xdac3f88a40916b 0x236e21e86109183 0x732473c3650729) (w 0x14ca474c2a90556 0x1bc2c048eb82f6 0xd74183836091db 0x5400888b891df)) (q (w 0x120441a48f3921a 0x23de0b8835c91eb 0x23ca400c53d1001 0x16e414e48f38016) (w 0x23ee1c486bc91f3 0xd724d4c0a10545 0x190415149e78496 0x2bc23949f78b72))) (q (q (w 0x2e9c10682a4940f 0x291656189dc944b 0x2422539c0590f41 0xfc1524a958f6a) (w 0x2c0e32685c09577 0x3ce29880f30a59 0x1aea596c2570539 0xdac2f94b458716)) (q (w 0x2d8605b847096bf 0x163e2c7866d0d29 0x11cc5b8c441085d 0x2bb42784b7596c2) (w 0x5cc45c4aed8a4a 0x11142154b9382ee 0x23b2606c5ff0bf6 0x31a42974c1f8f5a)))) (q (q (q (w 0x30a62ad81710712 0xd6a479c90d11e5 0x2a41514c3385e6 0xac42e48b28986b) (w 0x313e2e1820c9653 0x83262dc03d0261 0x7f414e4c658442 0xd74078835898d3)) (q (w 0x322613a86469907 0x239453280a511e9 0x52c2b881a091eb 0x2a3c1ec83c294cb) (w 0x326e55f852e9923 0xbda64ec49708d5 0x1c3c3b94ca38612 0x7541618b0c996b))) (q (q (w 0x333e18383909987 0x32a266ec0ed0391 0x32a6299853109aa 0x2dc42384cdf87ee) (w 0x338e1248c7296e3 0xa92672c203066d 0x2692673c1c7038a 0x2102674c3a5074e)) (q (w 0xabc4bb8ceb8936 0x32e42fc4ced8562 0x337c2374cb98bfe 0x108c2ff4cdf88e6) (w 0x33c64dd869a99df 0x33ce0f781e7168d 0x196267ac71d0d95 0x1cb41454cf796a2))))) (q (q (q (q (w 0x33ee16f831699f3 0x2d1a4dec9bd0515 0x21921d1c3a30b2a 0x19c434d4cfd8362) (w 0x34061578a4099ff 0x340e0ba80ef0355 0x34160b3855b0a61 0x14c2633cc6706b5)) (q (w 0x341e3e484c109aa 0x3426003800f0261 0x342e06081870371 0x13023ffc7ff0d55) (w 0x7b44b94d0d89aa 0x34460d888409a1f 0x326a277c3db09dd 0x326a689c3c30972))) (q (q (w 0x2d341de855317ca 0x345624b8af097cb 0xd1a52dc47514b5 0x232216ac2d506de) (w 0x2c7a68bc11f0246 0x19c44b64d198166 0x34761fc8af09a37 0x17fa68fc5850cad)) (q (w 0x20b2690c5fb088a 0x20f2691c087012a 0x348e691889f0106 0x18e2692c3cf08c1) (w 0x1ca41484d278906 0x34a604a89e88e53 0x242255ec1ed1579 0x46c2794d0f9a1e)))) (q (q (q (w 0x34b61be88849a57 0x246c44f81491101 0x22b40a4888c9a5f 0x5244424d319252) (w 0x185e30b85fa9a67 0x21ca5e1c11b1785 0x1b3c38f4d35978a 0x2c3c642398472)) (q (w 0x22f23c6c98b0022 0x34de49180110016 0x2c0e381c50539 0x302a69cc1e10022) (w 0x302e150829d00c6 0x245a69bc0151a6d 0x34ee29a85430d7a 0x302a69ec17706b9))) (q (q (w 0x5469c4d3f9906 0x34fe69f835c9a73 0x229c00580110ee9 0x1a2a453c8a7002a) (w 0x1af46a0c6b909ba 0xc7e18f83589a87 0x2cba3ffc7ff0d35 0x351632286490896)) (q (w 0x351e08f81730355 0x14ca662ccc50d39 0xc2c1ac4d4981ea 0x88c10e829c9a97) (w 0x43b 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(55,95),(99,11677712430),(121,120960977551507),(159,1135020363647705166),(192,878304192523108507),(203,121508719665298),(221,80273610948643),(226,873790146729820294),(227,873792345753075846),(228,873796743799586950),(229,124804368777350),(230,14905419600110310195234),(231,873791246241448070),(232,873793445264703622),(233,873797843311214726),(240,107214464712872),(249,10846928735012546469894),(250,10847144907794660253702),(251,10847144912192706764806),(260,819750800968704134),(261,1035923583082487942),(262,1035927981128999046),(270,101716571013289),(284,1338782648789837784812605715595270),(285,10994736874783114616842),(286,10994736881380184383498),(296,837765199746654346),(297,1053944579064430763),(298,1053937981860438154),(299,1053944578930204810),(300,1053944579064422538),(351,2271877479334687806636249575604240),(362,11585118260682304167978),(366,16616688732438838669006218255830958086),(370,11289668611578937106450),(371,11289920815357093109778),(378,851282596369686674),(379,1089971177462849682),(380,1089973376486105234),(392,1139543762471190740),(399,846779546699489450),(400,596758434119240261596547211430),(401,1067481768574460076),(410,21475221521),(411,8633913992245169733770),(412,3449203),(424,34155991763781452579864624),(455,13355960682153647882282),(463,2028466290842674116885172300431366),(465,245127845437653925773738852358),(473,14794739153262386675778),(491,846849518089057878094476066888),(496,113263121064070),(497,8486439136441897910466),(498,1080994218402029740),(509,1085497268072218825),(510,76473450479740094625972418),(513,62128917299288),(516,3579064711052628934726),(520,626470506145563411690359947458),(523,12175256455500821782538),(524,12175328513094859710474),(525,12175328519691929477130),(533,981897982156300426),(534,1053955576194228362),(535,1053962173263995018),(536,1053962173398212746),(583,2028478670243140771177216585777168),(595,100949254004975754705240143),(603,12470512453668838203410),(607,119860996235410),(608,133055135768722),(609,133055538421906),(620,1777869),(621,12618090912057635045398),(623,62871780463815627778539664),(624,12618090912057635045446),(626,1058466323049865370),(628,1040455772025438313),(629,8486322025257252348046),(631,1085481323139809415),(679,2028478672963555933725056765018140),(680,2515266406971510306941989988876316),(682,8412710713539151020189),(684,9298240006267967611082),(687,9335079443521531822237),(701,846779545692643467),(707,194620672491619),(708,194621209362531),(709,194621209395299),(711,73753109108662251763974322),(712,15302680759),(713,133056612294850),(736,133056142303399),(741,104575551798932479471476767),(744,8744783628215627874498),(745,13282160193960348811304),(749,131957033582760),(750,128108541313192),(751,131957033337000),(753,567652471836953652352421959925243681923154),(761,68727194976316),(774,14610325769466728251436),(775,500916249433730844048614312445708524388418),(776,13429788193594314162220),(779,1085496717980573866),(784,1135039063399416012),(785,1080994218401956012),(786,9298226494919463903404),(787,1135039063399170220),(789,73449401725068866288173190),(792,1562782060006162458),(817,133055135768755),(820,12322934004627232383050),(828,68725987041368),(831,13724936101522781667380),(836,138554908754100),(837,134706416484532),(838,16443482301),(857,1094477526070542490),(864,3539038),(865,14351864145614343323654),(866,1035941727305842822),(867,14499438098204019736582),(868,14647012050793696149510),(869,14315123789751604543522),(870,2312442300355490579888528234397714),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,8633918497494601515146),(875,131953073455153),(876,131951059410991),(877,3514655),(878,3547451),(879,309517654286876930768894509116),(881,3252489),(882,1139544858761240749),(885,3350797),(886,3186959),(887,3514641),(888,3547409),(890,3514649),(891,3547417),(894,3416349),(895,3514653),(896,3383583),(899,851278747542053002),(900,517946946456313882),(901,10551960991959626235921),(902,14499591230488700059682),(903,14647165183078376472610),(904,14794739135668052885538),(905,104575551798932480008347677),(906,37782510954695860020535344),(907,990912325216264334),(908,3186983),(910,3186987),(912,3350827),(913,3449191),(914,114363102093451),(915,8412710712439840768194),(916,423364206314962958),(918,3547439),(919,846779546028163211),(920,3186995),(923,3350835),(924,936862535503962271),(926,120410617782426),(929,3547447),(930,34156139261147557071765518),(931,423371354281492506),(932,1080963428250878096),(933,16242229475),(934,1711436585595797564),(936,80273610948709),(940,2621617),(942,62129386946608),(943,3187015),(944,1612350795918622790),(945,14647165200672710262850),(946,3285329),(947,3318091),(948,14942313105852063088706),(949,15052993570294320398402),(950,2908499),(951,156547503123621811681711413607410153570338),(952,8892393619499203035336),(954,711649014735487006),(956,134706416476306),(957,9335115471769533120691),(958,6715331001493094449206),(959,3514703),(961,51681006321693),(962,247615513981974117185715519494),(963,1035908187906162790),(964,3187027),(966,8929034874177625145458),(968,1288079525166702614),(970,1058448728716075162),(972,3579091739248066969622),(974,1058442130840871051),(975,10551974509357457203214),(976,262466865186225991416331452422),(978,3514715),(980,508960090515767375),(981,1080944184179867760),(984,175925820260381),(985,1288081174165708814),(986,23623114832),(987,702641815480746012),(989,1053922586415644778),(992,76473524226179594905624763),(993,25233883161),(994,2170465435547780508135207559380998),(995,3579082729849252003862),(996,986403780672577675),(998,2271889873848535090615370251567138),(1001,9334894767896175771792),(1002,4612172457768705810480),(1004,78618302996522),(1009,15705358563),(1011,2621629),(1012,508966138500857936),(1013,121502545199184),(1014,1058448728715903115),(1016,1445688469694529562),(1017,3023159),(1018,3383667),(1021,157233854013466),(1023,563013732344332348),(1024,3579078226249758515226),(1025,626470808524592267935048097930),(1027,819742553087066140),(1028,12482904122),(1029,1824012830639751234),(1031,1950088878576943126),(1032,114363102478407),(1034,25234940008),(1035,12987016787982040137807),(1037,28413114437703805864296479),(1038,623994626214575619725585899720),(1039,1139544861982810325),(1040,423388948615282714),(1041,7785480286),(1042,2809950),(1043,68915929865480813025755282),(1048,21475319837),(1049,55011991293981364339523600),(1067,684627416971264024),(1068,55011991537205431434420278),(1083,3948026620722459328591),(1084,53332622934041),(1087,2129908054257763068531062230843426),(1098,1053937981860438171),(1099,436900847075950617),(1107,810742502202261534),(1113,123615100291544634567647238),(1114,14315123789751940145186),(1116,819735405792378934),(1118,837749804301860922),(1120,562982392235900954),(1122,927821796849270862),(1124,981864992377716826),(1126,29058629680),(1127,11326598117525976858630),(1129,4280068011849603801113),(1131,69521315238607998034706626),(1133,13429788193594314203180),(1135,28412671679812289127727118),(1137,1135006073687965820),(1139,21475319861),(1140,14905419600110645796898),(1141,986403780672577695),(1142,193520556769360),(1143,102816485294234),(1145,819754099772031030),(1146,55011991501149145550733358),(1147,986391685037899933),(1148,1049465718582927530),(1149,1139540462862295197),(1151,1139543762806735053),(1181,13355924648406880313355),(1223,1914089222441615402),(1234,932356186829086879),(1235,95667176218673),(1236,792729752825897095),(1237,196819561537603),(1238,196819561537571),(1239,113813011112078),(1240,1612398074985767010),(1241,11142049619144025038865),(1242,3383655),(1243,2629919),(1244,2028448957264014187361744988487686),(1245,126451421356128),(1246,1445681871819456550),(1247,131951596798041),(1248,9298244509318241714379),(1249,846779546229465235),(1250,3547457),(1251,3547184),(1252,2351152),(1253,3449209),(1254,3088705),(1255,29319919527921814285729866),(1256,1058449279075721355),(1257,21475762193),(1258,837722313356206107),(1259,3383599),(1260,3088737),(1261,522470889397878864),(1262,1585320401054597151),(1263,1657386792259280913),(1264,1693417239149863000),(1265,2892063),(1266,3506270),(1267,1058449279075868826),(1268,51679127060494),(1269,3383390),(1270,7785398360),(1271,11142315338119445266446),(1272,9335151511563212128460),(1273,2891870),(1274,53332622901328),(1275,8892380109248801398926),(1276,3383611),(1277,8855473062466563088465),(1278,2028448957264014187371642338213922),(1279,3481959),(1280,1914086473058533414),(1281,123615100178952994078932998),(1282,26391433527310),(1283,932356186829086859),(1284,15839617219),(1285,3023183),(1286,8412670175645416308881),(1287,1855597951952076888),(1288,986391134678106271),(1289,3547423),(1290,3023121),(1291,1058448728514674830),(1292,11142297321521979711530),(1293,1630433364417462346),(1294,1094478076094898346),(1295,21475762223),(1296,8855419025868775497821),(1297,2482463),(1298,8486322025257252274310),(1299,26391433527334),(1300,1080949679992578107),(1301,1441271737995706427),(1302,12987016787982040104977),(1303,932341891634348191),(1304,62129319977054),(1305,10551960998558575091726),(1306,206715904262229),(1307,11142315338119512449038),(1308,1012721393799828652980055547918),(1309,193520556818512),(1310,3375152),(1311,8965991420966902775942),(1312,175930249535536),(1313,1711436585125765173),(1314,1544788004408262687),(1315,3039553),(1316,1364642366220353550),(1317,123617277192007761833295906),(1318,139104596893867),(1319,8892393606303452627088),(1320,32989308665898),(1321,68723436568618),(1322,1139543212648366288),(1323,7490080713748104462364),(1324,5866722219609308266574),(1325,132502963167313),(1326,1139543212648317130),(1327,3468258128225397555214),(1328,3121505),(1329,37782916796577929243353117),(1330,1288079523287638030),(1331,76168193357941247314985006),(1332,3514721),(1333,2892097),(1334,3481935),(1335,2744623),(1336,3449143),(1337,262466865186225991416331493382),(1338,563013181447208989),(1339,707150362641645626),(1340,3383643),(1341,2892123),(1342,2842939),(1343,3416379),(1344,2580767),(1345,2028448958170856148560897942634506),(1346,37783211930970660580843549),(1347,995415924709228640),(1348,1134987379708313724),(1349,80273610948704),(1350,3440734),(1351,1139531116141191322),(1352,3579091739248066789424),(1353,3481903),(1354,193526260957238),(1355,27649237009),(1356,11584965138294637936671),(1357,114363102478471),(1358,14765744323),(1359,3383607),(1360,1139545411738575036),(1361,7785349180),(1362,2629943),(1363,1135028616360984765),(1364,157783609884694),(1365,16980418780),(1366,3449175),(1367,2810143),(1368,3383639),(1369,3088727),(1370,157783609982998),(1371,2629726),(1372,6308724784),(1373,896312544523829383),(1374,3800452647788931833870),(1375,9335079443522806939842),(1376,12214542390),(1377,2892119),(1378,770096),(1379,3416445),(1380,932341340804694166),(1381,932341891634380959),(1382,14315123807345938333762),(1383,16980418748),(1384,846779546229497995),(1385,53332622934096),(1386,986391133402873998),(1387,423382350740144142),(1388,842260551895662682),(1389,1058448728581857446),(1390,842269348257251467),(1391,8486186851289478258712),(1392,1062978718233223343),(1393,103366642786331),(1394,270242369075724302),(1395,3383631),(1396,29319919527915216276021265),(1397,3416411),(1398,28413114464727052895961114),(1399,1053937981860438159),(1400,126457260597382),(1401,1040432130981970062),(1402,1035947768780996691),(1403,1089997568291422291),(1404,138548934582331),(1405,68725785362461),(1406,1035930179346415677),(1407,1612350795918393382),(1408,423364755332448270),(1409,124807925784691),(1410,8633787858466026315806),(1411,8929278060856559296542),(1412,1053905541636317280),(1413,981870487116439579),(1414,8892393619499202773160),(1415,8486340030308973068315),(1416,3481969),(1417,1135026963334561885),(1418,129206173802669),(1419,1135039063399211180),(1420,206716575572056),(1421,76171219020309195453202601),(1422,833263249520951440),(1423,1040445877024571527),(1424,3121212),(1425,68727262117948),(1426,76472970792326687528386754),(1427,3039543),(1428,62129319903279),(1429,6980091992),(1430,70729023428980979902234762),(1431,1135037413930401964),(1432,102816753819802),(1433,990912328639144095),(1434,1396172513025056790),(1435,3375164),(1436,563013179299782682),(1437,8892357580805304344770),(1438,206715971444761),(1439,1139539913039519898),(1440,1058466322915647686),(1441,6715263390866586460175),(1442,1139544860908757149),(1443,2028404384168011861222355525255174),(1444,132506990542936),(1445,25234841716),(1446,14698438810),(1447,1666400589322141746),(1448,3416435),(1449,1134993975368638494),(1450,270242369075757070),(1451,12507189738243388162054),(1452,29319919527920161192624150),(1453,936862532081139847),(1454,1666400589322010674),(1455,68727194976315),(1456,936862535235526815),(1457,270248416456818714),(1458,87421510336535),(1459,13208332681418425950255),(1460,32989308600346),(1461,8043618171440365387911),(1462,1360112928539418638),(1463,1711436585663037499),(1464,70730204160228680669446282),(1465,129207784136843),(1466,579421832480570821402724253834),(1467,1414224295265525786),(1468,129207784038539),(1469,1139543212648317098),(1470,1058466322848465038),(1471,111834973357709642949214290),(1472,896313094615187591),(1473,9335115470669551730844),(1474,1058448728581857422),(1475,11437765008666376200242),(1476,139104597278781),(1477,1139544862318485724),(1478,9335110971469111836861),(1479,13651108586233153658962),(1480,1139531664621740211),(1481,6899902026121131114550),(1482,21476286524),(1483,990912328639144083),(1484,2842911),(1485,3481963),(1486,68727195025496),(1487,139104060407989),(1488,130303873360014),(1489,103915594293390),(1490,1139531663749259406),(1491,96218677321870),(1492,120960976576539),(1493,788221204657979531),(1494,53332622934104),(1495,2332724719933924086383570313297926),(1496,11585073225236054728730),(1497,7157994304219489812526),(1498,3416427),(1499,423371354281426970),(1500,2028461339082406254346342005555206),(1501,936862535235461255),(1502,563003285842837578),(1503,27649875997),(1504,70730278001252019864174786),(1505,423368604898287630),(1506,21475860509),(1507,770108),(1508,986391685037965471),(1509,7505387856700126030729720984199195),(1510,13356005721448725102666),(1511,132505110650929),(1512,1693529397926690904),(1513,856686849419560108616812060701),(1514,134702725243050),(1515,10551960980964509982742),(1516,8486439136441965019275),(1517,170427993702431),(1518,579425459663903088503338655944),(1519,129207784521837),(1520,1139539913509396685),(1521,1139539913509298381),(1522,9335079442422892560538),(1523,3088444),(1524,1040445326933213319),(1525,51679127093270),(1526,102815746965565),(1527,132506990280809),(1528,13577312604388730871887),(1529,12986944728738332008521),(1530,12684345392),(1531,121502545199192),(1532,1035925232752582790),(1533,12618090912056225292307),(1534,423388396711567382),(1535,76171182131347190535807180),(1536,12618009847263738126361),(1537,3407966),(1538,563003286044213277),(1539,3514711),(1540,423370803921633306),(1541,7158129430352400441490),(1542,8670987648019868237962),(1543,1548382),(1544,21476384816),(1545,2271899778577775247328590166507564),(1546,3121246),(1547,563013732344250460),(1548,932332544376094859),(1549,3473502),(1550,2271899778577775247328590166507581),(1551,226505905602640),(1552,62129319952472),(1553,113813011087375),(1554,51680737902614),(1555,51680737902617),(1556,1139544311085883549),(1557,4381495706021261461097490666356870),(1558,1396179110094872614),(1559,21475860539),(1560,8389378107),(1561,1094478076094660755),(1562,932341891634348177),(1563,2068998919981883390543564107759622),(1564,120410079993883),(1565,157240565096479),(1566,68725785452592),(1567,1139545411738632373),(1568,1062978719844114637),(1569,7383693401798483610300883088785451),(1570,76473265980758765432438941),(1571,13466573562360965169186),(1572,14020088509202183315548),(1573,132506990485703),(1574,132506990485680),(1575,896316392680513670),(1576,206715098955849),(1577,12322848430735546228806),(1578,16174030942),(1579,846853145309238580850943754310),(1580,1067481768373346442),(1581,896316391606640786),(1582,1085496717980950733),(1583,12987016787982040105039),(1584,175938840789109),(1585,1630361895557636173),(1586,1049465169229701254),(1587,76473192009122789901680778),(1588,1040428282691272873),(1589,986391685037965469),(1590,12987070831177568550941),(1591,132506990739537),(1592,73146911988722182323912850),(1593,8929066404872709161106),(1594,63475173277808086433841299),(1595,1089992070801293514),(1596,4243215059397970165839),(1597,1053958323832209555),(1598,8929278090550621724846),(1599,76171182131347189529133243),(1600,9298244509318174605513),(1601,103366643761299),(1602,70730278001249820706291850),(1603,599233709292125306170551926978),(1604,1085497266528559277),(1605,139102985633880),(1606,1139543212648169560),(1607,47525417897482564647499574857294815246),(1608,5132021626938874809760739524886682),(1609,1139539913106481325),(1610,8929070911221921120426),(1611,522480785271013458),(1612,1139540462862180509),(1613,76472970792326687394119834),(1614,1085481323207401670),(1615,117269494126185788209430562),(1616,132506990280785),(1617,1103514961828012178),(1618,10551960978765486702617),(1619,130306826453197),(1620,68916852333301533960061082),(1621,1094478076094898330),(1622,986391685037899935),(1623,21475860533),(1624,1139544862318100653),(1625,76171255940846431783051471),(1626,12212194965348715659298),(1627,1089992070801252557),(1628,8670987639222433071242),(1629,1103511116020621519),(1630,68916852301775236653883546),(1631,13651153627726985224245),(1632,6510329948),(1633,8892393619499202764973),(1634,522470889397911640),(1635,995415378108162204),(1636,15089945614031377539106),(1637,1612345298024587305),(1638,11437508310083813433366),(1639,1135011021960085660),(1640,1058460275534053515),(1641,1094495119531794579),(1642,1094477525197996179),(1643,14757656497436332810258),(1644,1630397080533745738),(1645,1666430276136091730),(1646,873796744135131270),(1647,68916852324294334302339214),(1648,990912328840200339),(1649,73146911988719982226849931),(1650,70729023460506175280332935),(1651,7158124910807975280774),(1652,113812541137055),(1653,1085482423053713424),(1654,941366128016760879),(1655,1058470171944542378),(1656,1693479911514054752),(1657,17115838850114959986196219847254360074),(1658,11031603344631304355874),(1659,1878064824006098994),(1660,1950085030084952102),(1661,1396179110363324454),(1662,87420905979928),(1663,206716575572072),(1664,1441220604195102737),(1665,986404327542382734),(1666,1139531115805270173),(1667,73148092670419289255329931),(1668,100065759912075),(1669,10200784913),(1670,133055739748498),(1671,1035927976296177703),(1672,87421442850832),(1673,626471110534645705914879328410),(1674,8892366586355157360774),(1675,8043496572600890507354),(1676,1040445877024710791),(1677,1135026960717471834),(1678,128108541304966),(1679,13651113095330943262770),(1680,129207784546474),(1681,927828394320977935),(1682,12322888963682015502350),(1683,13577312602188029493265),(1684,423381798836494358),(1685,12617996333166321131551),(1686,85770296361021),(1687,7600896314770914394139),(1688,8855274911783164182555),(1689,702614322387607579),(1690,1441238752647159838),(1691,8412553066109837049914),(1692,8412526042313250930856),(1693,71333560152741101678542877),(1694,846779545692659851),(1695,7158183480145401471146),(1696,9335142502164061454516),(1697,1139543762470928564),(1698,9298244509318241452204),(1699,842260551761551502),(1700,986399381082292371),(1701,842274847292014762)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577855,get4 s2577855 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577855 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1c30d8d411925 0x35061c38c949927 0x1a2a6a6c4d5097d 0x90c19b4aa19542) (w 0x187c6614d4f854a 0x90c30d85fa9aa3 0x354e05881aa8c37 0x355611f8ba306b9)) (q (w 0x1a22182c3051a95 0x12344ac46899542 0x14f44484aa18902 0x5cc5454d4b8a76) (w 0x21426abc91f02ee 0x144443148518a22 0x247c29e887c9ab3 0x357630986449ab7))) (q (q (w 0x357e36987bf0b11 0x6222dc40f08b5 0x358605880a50156 0x260c42482c1104d) (w 0x359614c83609ac7 0x359e299873d0859 0x33746b4c0bd0355 0x220c2a6896c9ad7)) (q (w 0xf3c4824d4b9a96 0x35be2c2890e9adb 0xd626b8c44d0c45 0x92c6064d738706) (w 0x35d612585fe981b 0x2c4a2c7c68f0b1d 0x35c435d4b139a96 0x35de1868d718d72)))) (q (q (q (w 0x26a26bcc2070545 0xec1514d7b83f6 0xb0c4534d7d806a 0x2afc2b04d7f858e) (w 0x360626e855f0892 0x14c26c1c2430c2d 0x1126c2c42902de 0x128200fc3f3003e)) (q (w 0x172431a4d87877e 0x229a6c5c2b11b13 0x23da453c2cb059a 0x30fc5c548f78712) (w 0x360435e4c3f8c26 0x103c56b4d818d72 0x1bc5d64ad78ade 0x363e30986b89b1b))) (q (q (w 0x148a6c8c40f1141 0x127c1e14d93881e 0x365e0b8852e9b2b 0x1c523f4c6030fd1) (w 0x8cc2f5471580de 0x366e29d88a09b33 0x11ba469c50711a5 0x280460d4d9d8846)) (q (w 0x141c42d4a018b0a 0x36861ff85de9b3f 0x1026d1c50710ad 0x3696058812b0406) (w 0x369e280850710c9 0x7126d4c51110a5 0x21826d5c17502f2 0x19414e4dad8a06))))) (q (q (q (q (w 0x1a3c4574daf8546 0x89c11082a29b63 0xeec21789ae9b67 0xbbc6b281aa9b6b) (w 0xbac1ad4d658252 0x71467488c49b6f 0xd741248cdc9b73 0x1c843bb4dbb86b6)) (q (w 0x244c23f89048e43 0x186030807a8eef 0x1b426dec0951209 0xf0a6dfc76b0112) (w 0x48c45c4dc18d0e 0xeac2c94dc3823e 0x16462ce85908b27 0x1892191c2770645))) (q (q (w 0xfc62746258b42 0x37163498ac0989f 0x7a393c3a70e4d 0x4946e1401f8426) (w 0x207e340881e8427 0x21622e5c5710b95 0x5441348598252 0x34ae2ba8d2a904f)) (q (w 0x354226dc56d09b5 0x15bc5e94d5183ba 0x129e2b784a697a7 0x28ca385c5770e15) (w 0x15d45fd4a338ae2 0x1ece2ba87b297f7 0xe8a6e1c56b13c9 0x76c64943a38386)))) (q (q (q (w 0x2f0654e8bc09927 0x32a263cc56f18f1 0x6fc11c4ca9969a 0x32461d28c908473) (w 0x235a1e0c3c117c9 0x15b457648d78776 0x154e2a987c095db 0x21fa3e0c1bd19e5)) (q (w 0x25046b1487f8b2e 0x321e54e8c8697cb 0x317a40dc5771035 0x15943b74c5f8ad2) (w 0x4bc00481328edf 0x17ec036842a825f 0x78441341338bf2 0x30062b38c00904f))) (q (q (w 0x205a270c56d09c1 0x77466148178ad2 0x338e0078ce29987 0x2dd243bc56f10ed) (w 0x9cc3114b75816e 0x1ac294842e99e7 0x248e4918d369ac7 0x14ba69bc07d16c9)) (q (w 0x16142d74dc78a6a 0x2dae0038b6a9b93 0x31926e5c42319bd 0x213a2ddc03f0b76) (w 0x22026e6c95d0902 0x95a6e7c82b0902 0x17d40368dd184e6 0x37564da85b09ba7)))))) (q (q (q (q (q (w 0x374614e8daf1ba1 0x6aa6ebc3bb165d 0xf3c2d84dd98656 0x1f40f182a29bb7) (w 0x1ce468a89a49bbb 0x37562e38dd49a2b 0x377e2cf85a10c89 0x37860eb86930415)) (q (w 0x378e10281f91619 0x2bc26ebcdd70bb9 0x379e5ba8de59b6a 0x2bb26f4c06d0d89) (w 0x37ae23783c5080e 0x265a6f6c0691815 0x1b41284def8b92 0x13ba128c5fb0bf2))) (q (q (w 0x4ac6734df18166 0x120c4a74df38252 0x2bc3ba4df59082 0x2d45ad4df7816a) (w 0x37ee21189ae9bf3 0x34843134dfd8946 0x17244ca46278bf6 0x380600a8ce69bff)) (q (w 0x380e101812b0659 0x381600384270d89 0x381e4bc84db12bd 0x17e2704c40f0bdd) (w 0x90c14e4e0b8c7e 0x113e227807a9c1b 0x17e2707c0630175 0x384e3238e1188ce)))) (q (q (q (w 0x1af244ac89506b5 0x12bc32a4e158c3e 0x187c3448cb09c2f 0x1de03b827e9c33) (w 0x17ea50aca150195 0x540e54e1b8496 0x16762ce800b0022 0x71270ec2e9104d)) (q (w 0x19c44cf4e1f802a 0x150c4b54e219342 0x1c443a74e23911e 0x2d45c084728e9f) (w 0xd7403581829703 0x172434d4e259906 0x5f46a4835a9c4f 0x2fa605a8be89a93))) (q (q (w 0xeac1d383b718fd 0x51c0a286d098ff 0x38a60b88530828b 0xd72715c4290f91) (w 0xa82716ce1d070a 0x38b41b04e2f8592 0x38c605082a49c5b 0xd82039c0730319)) (q (w 0x33243b54e3381d6 0x35de0ed8d769c6b 0x1a2a71bc50709b5 0xf966b88d4307ca) (w 0x350a71cc0350659 0x17ea71dc3e504ee 0x351271ec62704ee 0x101c2994dd79bae))))) (q (q (q (q (w 0x371e2528dc69c7f 0x3906032806d08dd 0x1d32721c2e907c9 0x29843a64c15982a) (w 0x5f46054a618afa 0x391e1e7889e9c8b 0xd6a724c2df0631 0x1dfc2314e4b8706)) (q (w 0x4ac42b4e4d93ca 0x2c3dd4e4f8252 0x260e4c180150022 0x394600a800b038d) (w 0x54008800b1189 0x7b4482495392a6 0x5244414e5392aa 0x395e0d08a331cab))) (q (q (w 0x39664a7840f12bd 0x1da72ac15b1ca9 0x8cc488407784b2 0x21e442e4e5b9202) (w 0x232243cc06f123e 0x39763db8a8b0a7a 0x4400a800b1515 0xdc12b82a09cbf)) (q (w 0x56c4394e61800e 0x52c43e4e6382a2 0x46c086885a9ccb 0x7b408588689ccf) (w 0xa345118a329cd3 0x39ae00880189447 0x1e1a72fc9711cbd 0x25fc00880150016)))) (q (q (q (w 0x1e3600a878c92ff 0x29be1468a6f08bd 0x39b630084070bd9 0x1b02511c0831445) (w 0x20c5194cf999f2 0x288e1198a229cdf 0x237a738c49b0c91 0x25423148df8aee)) (q (w 0x46c18d4e73879e 0x26f64de83929ceb 0xe5a46fc3cf11bd 0x2544a74e778562) (w 0x39ee04a81a29cf3 0x2c0273ecc071c0d 0x12a73fc2af0106 0x2642066c401019a))) (q (q (w 0x118422f83cf081e 0x3a060528e2e8803 0xa8a318c6310a45 0x15143b44e8383f6) (w 0x292e1bc8a4a9d0b 0x1daa743c0570479 0x17fa744c5490a8a 0x3a1c1474e8b8852)) (q (w 0x14345f94e878516 0x3a162a48e8497e7 0x19ee338867b1abd 0x7d26afc1691b6d) (w 0x2a46ce41f5804e 0x3a3625e8b969b6f 0xa82590cb210d55 0x2e6c2f54e8f849a))))))) (q (q (q (q (q (q (w 0x3a4e21180f29d23 0xa8a74ac0b5066d 0x3a6605a8e978406 0x30c274dc4231535) (w 0x55c3614c318ad6 0x1836387860c9d3b 0x1c3e3018e911835 0xa8a74fc56b178d)) (q (w 0x78c14e4ea180fa 0xa6e0f1829a9d47 0x3a960378da71759 0x1b0a753c1e3062d) (w 0x8b414f4ea9822e 0x3aae2eb8d5c853f 0x2afa71ac4851c69 0xdc6324ead989a))) (q (q (w 0x2cde3808b369d5f 0x1b2a758c53d0e25 0xc1c5c84eb38e32 0x3ad63378b8a9723) (w 0x2ec275bc9c50729 0x1b2a75cc75313f2 0x14f4569437186e2 0x3af60f283169d77)) (q (w 0x3afe148819d0639 0x1b2c74ec1531d39 0x3afc1b981eb03ca 0x1cb4604834705aa) (w 0xdce36086dd0e86 0xc5a754c1111d51 0x1fce0f68d8b0fe6 0x7342c386750cad)))) (q (q (q (w 0x2243674ebf8f7a 0x1a0435d4ec1811e 0x3b0e30986468d03 0x337a528c23314a1) (w 0x3b162ff8b7900d2 0x3652763c2c90c8d 0x8cc1a3449d893a 0x3b262c2865a9b2b)) (q (w 0x7e4596cdaf1659 0x2ade55b8a1e9d97 0xfea766c08708bd 0x133c33f43fb893e) (w 0x184224fc69b0d3e 0x101c236467f988e 0x10e43f08610988f 0x1f866cc85ef0da6))) (q (q (w 0x17ba622c3fb1889 0x3b3e2c28c03176a 0x1a625a5cb4b0c89 0x28ca1f4c5ad07d2) (w 0x3b044744ed1812a 0x3b564e287e69da7 0x2d7276bc0870519 0x19e44834ed9895e)) (q (w 0x233e46782e69db7 0x15f22bdc2490af5 0x9bc1c84edd8a02 0x57a76fc35b06c2) (w 0x23a20afc6c90df2 0x11d40694ee18d9e 0x3b9605a82a29dc7 0x78c14382a3018d))))) (q (q (q (q (w 0x233a773c2a700fa 0x35e2467c1c101c2 0xf142364d79816a 0x3ba615c839888db) (w 0x46c775cab50ff5 0xdfe3a7837e9ddb 0xdf4440474f85fa 0x3bc61e78b669ddf)) (q (w 0x3bce045809102bd 0x92c1ae8ccf06c1 0x38c61258e309deb 0x2e9a77bc0b50549) (w 0x373c51d4ef9816a 0x15346e68a3a9df7 0x12a51dcedd1df6 0x11fc425404b880a))) (q (q (w 0x211a202caa1107a 0x52c5ac4aa18902 0x3b764f58a9696b3 0x14ec77dc4811299) (w 0xa8277ec57d0b02 0x2262160c23f0582 0x3b6c48b4dbd9b7a 0x399c08788529db7)) (q (w 0x185e12386169dff 0x2ae2780c481107d 0x447284f038562 0xe0c72f4e5183c2) (w 0x23c6df4f05870e 0x299425a84c7086a 0xfb450985210a46 0x2b4c3608bad15d6)))) (q (q (q (w 0x36fe0a5853d1806 0x2d62783c3c509c1 0x14642794b598a7a 0x27945d68beb180e) (w 0x225644a83589e13 0x31623c6c98b0f19 0x17f262cc06d0bea 0x14ec41f4f0b8852)) (q (w 0x366c4584f0d909e 0x22341be89a09b37 0x3c4603181829e1f 0x1daa789c6c30fb5) (w 0x1a622a5c54b0a8e 0x1ba278ac59b0b2e 0x46c48346e38dc6 0x3c5e0aa89b88dd3))) (q (q (w 0x307278cc6db14c9 0x307635486ad087a 0x3c6e1cc8aa51ce9 0x2b4c57584350a45) (w 0x60a78ec5391806 0x3c3a78fc0070012 0x392a787c395143e 0x3a22790c0111c3a)) (q (w 0x547354f239496 0xc244134e6b8016 0x3c9e0ad89009e4b 0x3b82511c2af1445) (w 0x3b8615889851286 0x39c2794c3691055 0x2a2a2ecc2cd0bb2 0x572738c16d02d2)))))) (q (q (q (q (q (w 0x57607186c90df2 0x148237cc1210ee9 0x376a5d7c523175e 0x140434f4ddb83da) (w 0x3cb61e785b29e57 0x1af2797c1b10dad 0x8cc7044f318ab6 0x2c00a87aa9e67)) (q (w 0x24c44fe4f358022 0x27f2498c961118e 0x27f646c89851286 0x3cde322827b1a89) (w 0x3ce64ce853b12cd 0x7bc79dc4a91371 0x13c4209840b08f6 0x39cc6928bfb1402))) (q (q (w 0x306c53683cf0a02 0x1daa5fdca8d155a 0x23c0ce86d11e3a 0x8cc54c4f3d8112) (w 0x2f4e29e8bd29533 0x3cfe0ac84150a49 0x89c7a0c26d1ca1 0x249c5e9887c9e87)) (q (w 0x3d160f68dc897a7 0x389e4928e271251 0x3d1e49482331331 0x3d264968a331161) (w 0x3d2e48d80951135 0x1d1611686010e89 0x3d361d38429039d 0x3c26281810d1e11)))) (q (q (q (w 0x54008800b1191 0x3cd64c38f349e9f 0x25a27a8c3cf1325 0x3d3a7a9c9291da2) (w 0x14444144f4f92c6 0x15fc6d68f558902 0x1bc46474f578afa 0x21147354c8f9426)) (q (w 0x39ae2888870908b 0x37327acc51110b9 0x16062c0857d0a76 0x16047ab853b1cd5) (w 0x36b423f89be8b03 0x27ce4f9857d0afe 0x9426d6c4231971 0x2abc3c842518c26))) (q (q (w 0xf043314f5b89b6 0x5c42ad8d9706b6 0x25b46ac8efc8783 0x16067ab85811e1a) (w 0x25b2331cf4912d9 0x267a77ec92d02b6 0x26727a4c9a1173a 0x17fa7aec92d0466)) (q (w 0x2c70f4f5f849e 0x253270fc01103c2 0x67c04a8f4b02b6 0x14f44404f4b8346) (w 0x1b946b84f61929a 0x3d8e18482f88dcb 0x35126adcd5b1239 0x52c48e4f658bae))))) (q (q (q (q (w 0xfc1054f6790fa 0x26647108d1e9ed3 0x1f0467c4f6b933e 0x2f5c3c8888299f3) (w 0x22346df89689edb 0x250c46c8985133e 0x31262a68c489b7f 0xa327b7c1c70bfd)) (q (w 0x156463b4a499492 0x373a7b8c3bf0842 0x22327b9cdcd0a9a 0x10127bac82b091a) (w 0x358a7bbc47508e2 0x9f42274d638886 0x33601680cc84fb 0x393a227c0b71bed))) (q (q (w 0xe046af4df7824a 0x393e18a8efe9abf 0x35da692c5731a49 0x15bc22d4d778616) (w 0x3ac62b28eb088b7 0x3cfa2b5c56b17ad 0xedc46b45718ae2 0x3b607689c291af)) (q (w 0x2fca2b9c5731ce5 0x377c58645698ad2 0x2c360ed8e189387 0x304a5f9c1731ac9) (w 0x70c33d4c138b32 0x2f0e2ba8bc28cf7 0x19fa306c5990c19 0x2d3465e467f8b32)))) (q (q (q (w 0x10062b68400997b 0x2d6216ec1c105b9 0x15dc69445658aca 0xf061c483c08adb) (w 0x28e22bbc56f1c99 0x159c51d45758aea 0x28e62b78d928acf 0x1f5233dc59b0cf5)) (q (w 0x31747b847d586d6 0x15be2b78bae9477 0x341a5acc48108bd 0xef46c34baf80ce) (w 0x4ac09481c698bb 0x35967b589929a53 0x130426a83bf1909 0x54440044c19ace))) (q (q (w 0x1aec47f8dc09003 0x952642c1df157e 0x180c4ba4d8784da 0x2ebe0078bae9b27) (w 0x178e5758b510bc5 0x282e31c8a0b1a49 0x22a270cc1031c0d 0x194c2f74e479c8e)) (q (w 0xc1c6f0832c8ca7 0x2cac5ce8dee860f 0x25ec5898c149bc3 0xf3c4b24c1592f2) (w 0x39ce13d86269c9b 0x247a77fc2ef0391 0x31fc69f4f3f8a02 0x1466b4c7f8496)))))))) (q (q (q (q (q (q (q (w 0x2cac6f08dfe99af 0x375e6eb89c29bc3 0x3d226ffc0af1c09 0x14044bd4de19bc2) (w 0x3dc642888849ed7 0x11ba5bbcb770541 0x5241a44f79852a 0x2e42394f7b86ea)) (q (w 0x341d28013074e 0x3dfe11683469efb 0x25da7c0c5011cbd 0x19d443f4f838a02) (w 0x3e1e0f183369f0b 0x3e267318e551141 0x33fa04dc09b1d1d 0x71c3134cff8b92))) (q (q (w 0x87e10f820a9d1f 0xd82145c2b10515 0x2fcc1964f8b8652 0x11b25f9c2ef0252) (w 0x9dc58b446d88ea 0x2bc15085fd08de 0x1eda58bc24d084e 0x2b743d54f8d835a)) (q (w 0x14046f04bf397e6 0xe1c7904de18d22 0x33a46734f8f86ba 0x3e4e5c680f29f23) (w 0x3c820cbc1970281 0x2552790cf8f048a 0x2adc0634f8f884a 0x26403287d29f2b)))) (q (q (q (w 0xd8c5aa47d38356 0x390a7ccc22d1f2f 0xd741ad824f048a 0xd6c17781c6848b) (w 0x49437c4e4386ba 0x5cc0b287b68df3 0x20964128e369f37 0x1b47cecc0f06b9)) (q (w 0x267c41289691a0e 0xe3a412c00f0d22 0x2fac4cf8bb50a36 0x8b41788c03175a) (w 0x27441ae835b1332 0x25a42b2888d0712 0xe3e081882485e3 0x14e429b85cd0ed5))) (q (q (w 0x4245d68b2b0da2 0x23644b482f1020a 0x42602789851286 0xbc60368bf70a61) (w 0xd74412c3631d3d 0x1f4c456810905e2 0x37844df886d071e 0x912084cf951326)) (q (w 0x1a446f08f2f17ea 0x36fc1c4824485e3 0x256404a8bfa848b 0x341c21484251332) (w 0x3c4c2894311b2 0xbc44568245133e 0x378406381090d22 0x1ada084cf951326))))) (q (q (q (q (w 0x288433785310bea 0x91644b8aa30a6a 0x6c403e86d915c9 0x3b8c20442f18356) (w 0x108c4ac80bf079e 0x26f436c8f93080e 0x22b46df8b3f00f6 0x78c5fc821f05e2)) (q (w 0x48419686910b22 0x3944122886d0662 0xd8c1c48387045a 0x319c1b08e4b1f06) (w 0x1eac00b82ef1c86 0x261c6f080c70212 0x36fa05fcf951326 0x5fc084c8ad0d22))) (q (q (w 0x486063817702da 0x5f40b481730211 0x31c05f81210f56 0x2ff44b240bf9f2a) (w 0x1e62084c9251152 0x14cc29884a50a6a 0x87e04e8cd08243 0x9160d783351095)) (q (w 0x27ac3a98bad1442 0x6b43c1888c85e3 0x13ca1c7c9bf1e5e 0x19c25281ab0206) (w 0xbc429a85310a5e 0x24a4063838f175a 0x33e2178c9e5180e 0xbf406e83671dc2)))) (q (q (q (w 0x26647a38a990696 0x1b744c2894311b2 0xe3e494815b0d82 0x2b4c4df81b31441) (w 0xe3c10f847513ba 0x39bc4ac808f1096 0x25a47a98bfd0f3e 0x1eb40278929018e)) (q (w 0x10264f286db13d6 0x25414885ab08c5 0x26647a389590bde 0x16ae2038429084a) (w 0xda43c18285176d 0x34c43ccc88d0342 0x10242d585310ab6 0x1cb45da82f1115a))) (q (q (w 0x1b0460186db0efe 0x378449480c713ca 0xbc67ca8993017e 0x58c204c8311119) (w 0x27722d5c9eb0ea6 0xe3c10f84750a02 0x39bc04789591096 0x22b45f581a11ea6)) (q (w 0x24a406389690b56 0x27ac3d68143009e 0x87e4c989e50db6 0x5e40b787991159) (w 0x31c4f286db043e 0x3e5417881431252 0x2884660421f817e 0x27ac3a9824505e3)))))) (q (q (q (q (q (w 0x3cf42808c508b57 0x17843d085cb0a6e 0x23c0448f1d071e 0x3d4c5fe879f02b6) (w 0x23644b485ab115a 0x35449489851286 0x1e9436d89eb0ffa 0x914204438f93ca)) (q (w 0x3b3a122c9eb0ea6 0x25645a089991e8e 0x267c2788573078a 0x14bc20384a5097a) (w 0x2eb423a85350a62 0x2794603877f13ea 0xe3c12288ad0a02 0x2882122c7ab1252))) (q (q (w 0x2caa1c7c17502c2 0x1b0c3c084910b9a 0x20c04a808f0112 0x10ec1c788ad0342) (w 0x27944fa8bad0db6 0x50c06a894311b2 0x87c3d582450a02 0x3e544c980bf018e)) (q (w 0x30845b08954817f 0x301c23a84f5078a 0x369c4f289f50f52 0x2ac0d58103024a) (w 0x3d845d6421f817e 0x9247ce42458f52 0x14dc3768acc8ae7 0x2eb451680970912)))) (q (q (q (w 0x27ac3d687a913ea 0x2bfc3c18888812f 0xa9415081e3054e 0x11bc238806d078a) (w 0x1c8c1228d5b015e 0x27d423a8bad151a 0x25c0108108848b 0x249445489651466)) (q (w 0x3c542428c21127a 0x1b6c4f587fd13ea 0x25e027850113ca 0x14d46108f8f0a61) (w 0x25c28087a9175a 0x3a2a084c5730502 0x87c0844573849a 0x14041224109817e))) (q (q (w 0x87e0bb816302f2 0x11d423f872512a9 0x22244b2853d15a6 0x9160b6817f1462) (w 0x25c0b78afd1d3d 0x87c1228a311152 0x25e08480bf0502 0x1e1c00b8c0f1c85)) (q (w 0x31d457e41099462 0x15c604834b05a6 0x21a474e86d10342 0x1dac454810d0232) (w 0x12942648ac9159a 0xf1427a84f10206 0x27ec4aa80a908e2 0x1b7423a84850912))))) (q (q (q (q (w 0x2eb43d486db180e 0x23444f286c113ea 0x354492897d127a 0x42451887870a02) (w 0xd8202bc097017e 0x11c2084c24b05de 0x14941e28a79141e 0x436362840715da)) (q (w 0x330210fca310f0d 0x28c44b288890a7a 0x25c10f817d02d2 0x1a4457b424580ae) (w 0x27ec4aa80a9021a 0x50c4b289f50f52 0x2fc51880570a02 0x5ac57e8bc6821b))) (q (q (w 0x28c402b821f021a 0x14ba02bc245012e 0xe2472140978ab6 0x11d45b08958821b) (w 0x13d44fa83c5079e 0x6ac60381031f06 0x87e4c980ab13ca 0x2942028f8313e9)) (q (w 0x1eac09481ab1592 0x87e02b80bf043e 0x3aec37d80c50315 0x212c1b489eb0f06) (w 0xda444b886d0362 0x24a444689691442 0x50c0bb816302f2 0x91636e8b76818b)))) (q (q (q (w 0x3143d5838f1981 0x36ba062c057043e 0xd8c0fc8ab9054e 0x87e124835d1e42) (w 0x239c595836710fd 0xe3e4f58753072a 0xe3a061c0c30731 0x16ae5d6838f8a6e)) (q (w 0x3c74280894311b2 0x24a44b4815b0ddb 0x1b0a37dc987043e 0x1d1c566802101ba) (w 0xda42b585470342 0x250c46c888d1a62 0x279436d88ad130a 0x13444f645479252))) (q (q (w 0x15a42a381870aa2 0x10ec298842512b2 0x250c5d689f50a6a 0x27ac3d6804f130a) (w 0x87c37d8f830a2a 0x22b44c989870d42 0x22b44128e42809f 0x87e02b87ab002e)) (q (w 0x250c46c838f12d1 0xe3e5d689f50876 0x1f42c28bcb0341 0x256421184711332) (w 0x267c27883c5079e 0x14bc20384a5097a 0x14d423a838f01e6 0x301c36d8bad13ea))))))) (q (q (q (q (q (q (w 0x300c5a88bb513ca 0x87c49487ab0a02 0x264c05f8de1009e 0x13e02b80c5115a) (w 0x15c0b6817f05e1 0x1bb449440bf809e 0x3a7a10fc14312d2 0x5bc178c88d06d2)) (q (w 0x264c05f8929043e 0x13c02b80c5115a 0x5f45108bac817f 0x3c742d5421f82d2) (w 0x50c4a188d912d2 0x1eac7c1821f1252 0x15c4c9804f017e 0xe3c0b582f0871f))) (q (q (w 0x1eac7c1821f1252 0x15c06288ad017e 0x271419a404f809e 0x2fe62a804e80af) (w 0x3160e081c30cb5 0xc1a10fc6010bd9 0x12bc76442f19662 0x17fc1d381c8860f)) (q (w 0x426084824b06c2 0x2c321c7c75317a1 0x151e1288b7b04de 0x10421c7c7fd071d) (w 0xa722b5c3bf0926 0x20fa2d5c2c703f2 0x9bc12846ed8366 0x3c68346fb96f6)))) (q (q (q (w 0x2d346568e4300da 0x1cbe3978e428e8f 0x319a3c0c1a91be5 0x1ad475647998392) (w 0x11aa3d0cddf0f3f 0x19e454447d39676 0x26f654e8f6e927b 0x1b124e8cefb107d)) (q (w 0x10aa4fdc06b00c6 0x16147044a0f88ce 0x12ce2598f3a9463 0x1ec2572c2d90f81) (w 0xf7c3a547b18fe2 0x1c2118b7d1972 0x2bb61018e948fe3 0xd825bbc0b71f21))) (q (q (w 0x17243ae4bad8492 0x2f461778c66976f 0x11aa5fac77913e1 0x33825fbc3a5074e) (w 0x111463b4bf982ea 0x167c4e04bfb877e 0x92c167481d903a 0x167c2d08642981f)) (q (w 0x1d7615e875c98a3 0x218262ace250bfd 0x7447474c758a0e 0x334668481aa9983) (w 0xdf4670c6711645 0x33060e58cc099f3 0x17b2683ccdd0355 0x9b46074daf8c06))))) (q (q (q (q (w 0x191c2fd8643044e 0x95c0ea8c4e981f 0x5dc3d54c4f866e 0x9245124dbf82e6) (w 0x39be05981aa9bc3 0x4ca745cce91971 0x112c2fc4e8f8c26 0x2f1e0378bc68897)) (q (w 0x210274ac085109d 0xdd43184ead835e 0x20da764c06f02a2 0x1bc61e4ee1835e) (w 0x3734766884e987b 0x1ca2766c06f12ba 0xc6a394c06f03da 0x1bc3f54ee383d2))) (q (q (w 0x2b4e0378ad28fd7 0x626c9cd9312ed 0x11fc4b44efb810e 0x3b444514f21929a) (w 0x1bc4f54ed192be 0x3cbe16482a293d7 0x219279dc6131899 0xeec6634f3d835a)) (q (w 0x227c23f88ac998f 0x15f6037857c9ea7 0x257255cc06f1571 0x1bc7814eef9dde) (w 0xbb411f88269e07 0x3d960ea8f649ec3 0x572315c57b0c55 0x147c51c80550102)))) (q (q (q (w 0x1eb45738a7908be 0x1bc20784810afe 0x5760378ae88103 0x29e61ae8f6106b5) (w 0x302a4d4c2071351 0x2ba60b68169038e 0xb2e16582cd1245 0x177a7b0c2c71d05)) (q (w 0x71c1ac4f6f9b66 0x15ec3158a3f02d2 0x18ae6c9897a8af7 0x32e27c7c249038d) (w 0xd8c69f4f918b06 0x22a27c9c395054e 0x2ada734c1ed1cd2 0x7b44894ab780de))) (q (q (w 0x1bc5464f959326 0x1bc5548e7a951b 0x2b160378ac49553 0x27ca7c9cf930731) (w 0x27ac3d649f380de 0x208603788209f3b 0x1dc26c8cd911155 0x3e7e56786131b02)) (q (w 0x28720aec40f02b9 0x3312655ccab00d2 0x1bc0cf4cc580de 0x68e03781a2833f) (w 0x682278c06f09e1 0x1bc0d241a180de 0x28b60378a2c834b 0x1482291c06f0a45)))))) (q (q (q (q (q (w 0x1bc28f452180de 0x15fe037857e8a3f 0x13da27ac06f09e9 0x1bc27944f780de) (w 0x1496037852489e7 0x118222fc06f08bd 0x1bc22e446180de 0x118e037846288bb)) (q (w 0x27a252fc06f14bd 0x1bc58049e980de 0x2bee0378afa9603 0x2a4236fc06f0dbd) (w 0x1bc5ce4a9180de 0x2f5e0378bd6973b 0x309a612c06f1849 0x1bc5424c2780de))) (q (q (w 0x27b603789ec950b 0x1b02411c06f1045 0x1bc60146c180de 0x279603789e49807) (w 0x234a60dc06f1835 0x1bc60448d380de 0x315e0378c569813 0x314a5f5c06f17d5)) (q (w 0x1bc5314c5380de 0x225e037889694c7 0xf5a063c06f018d 0x1bc4fa43d780de) (w 0x1c4e037871293eb 0x28023f4c06f0fd1 0x1bc64b4a0180de 0x276e03789da992f)))) (q (q (q (w 0x32923c1c06f0f05 0x1bc5374ca580de 0x305e0378c1694df 0x18c272bc06f1cad) (w 0x1bc387463180de 0xdce03783728e1f 0x3b3a75dc06f1d75 0x1bc55e4ecf80de)) (q (w 0x3b9e0378ee6957b 0x39fa78ec06f1e39 0x1bc7ab4e7f80de 0x323e0378c8e9eaf) (w 0x3082784c06f1e11 0x1bc5244c2180de 0x3d260378f489493 0x2d6260ac06f1829))) (q (q (w 0x1bc7b64b5980de 0x31b60378c6c9edb 0x2caa2c0c06f0b01 0x1bc7a54b2b80de) (w 0x30160378c049e97 0xd422f1c06f0bc5 0x1bc530435180de 0x2fe03780be94c3)) (q (w 0x13a76ec06f1db9 0x1bc3d4404f80de 0x100e03784028f53 0x39ea5fec06f17f9) (w 0x1bc0904e7b80de 0x322e0378c8a8243 0xa92037c06f139d 0xbbc19281c9006a))))) (q (q (q (q (w 0x3c6678c89e4939f 0x31a7d0c7a513c9 0x301c27a4fa38542 0x399c72788989f4b) (w 0x399e2a18ec89c9f 0x13da318c1510c61 0x6045a64aaf955e 0xa8401b820c8303)) (q (w 0x1c0c57585209d93 0xa7475782a08e07 0x67c3c88e649d5f 0x31561258c549ccb) (w 0x142e285850f0ed5 0x15fa287ca6b11d9 0xb427d3c4770a72 0x3a40cc4fa981a2))) (q (q (w 0x3eae0a481a08333 0x4b2716c1711c59 0x307a096c007001e 0x38c4dc4fad8e02) (w 0x292c1ca4faf8992 0x322630f8c889f63 0x67a287c50f0669 0x35e082813b01ae)) (q (w 0x694082ca130d81 0x1fb60bb87ec9f67 0x37b27dacac71805 0x27143604ded801e) (w 0x3ee61538ab89f6f 0x2ae27ddc2331811 0x11045074fbd86c6 0x29ee53d8522941f)))) (q (q (q (w 0x1fb24d9c2b31365 0x16446068add0652 0x3f061018a169f7f 0x3bda19dcb310675) (w 0x1fd432d4fc38406 0x3bdc05781c89f8b 0x38ce1778e329f8f 0x359a5b8cb7108e5)) (q (w 0x1eb27e4c17d01de 0x12bc4104fc59f8a 0x3f2e0a48eec9043 0x14927e6cc0709c1) (w 0xc2c35d4fcf895e 0x3f4e16380c69fa3 0x18425cccb990a49 0x110c2154f139e26))) (q (q (w 0x440058e009fab 0x10bc7bc82548023 0x37a2700c26d1c82 0x94c12b8007015e) (w 0x2bbc0038de884a7 0x3b2414e4aef84aa 0x3b261ac89289bd3 0x25e27bcc2df1251)) (q (w 0x6642974fd78b0a 0x302c063419982d6 0x3f6e15280c69fb3 0x3c4a7eec7db0c21) (w 0x163a789c2370462 0x244a7efc66d0b22 0x285c0634fe18d26 0x18743098bc09fc7))))))))) (q (q (q (q (q (q (q (q (w 0x38402e8ae49fcb 0x3f9e15a86d295cb 0x3fa600980170031 0x28ca64cc61f1931) (w 0x6825ccc15b1732 0x12bc2904feb8106 0x3fb61538ac48a43 0x27a27f7c4af09ed)) (q (w 0x11d45694ff180fa 0x3fd641888849fe7 0xd8c5e34ff7923e 0x3db4732891c9ff3) (w 0x184c5048d809ccb 0x3fee28189f49edb 0x4ce2fc84410265 0x3e4a7fecfe50d6d))) (q (q (w 0xf342d64fff8496 0x400e11385daa003 0x8ea802c2bd1589 0x13da20cc4190e42) (w 0x46c5f54721980e 0x279436d81a0a00f 0x300a805c0952013 0x40362578cf799ee)) (q (w 0x14fc29285711e2d 0xf441e38aeb0a82 0x103c40d8c0310ee 0x166c2ca8c96878f) (w 0x6fc0e185eea01f 0x403c1ce83c6a023 0x2ed480884af1036 0x6921e3c40f1806)))) (q (q (q (w 0x116427b500f812a 0x306a0d2c525034a 0x126c323501194da 0x40567ff80c6a027) (w 0x15f24c7c98f1835 0x26dc0cf50178a76 0x406e2eb8648a033 0x306a1f0c03907c1)) (q (w 0x180c590501d9736 0x407e4ff8c1a9643 0xbda810c53b102d 0x12342bf502381ea) (w 0x409e06e86cca04b 0xe5418b831b05fa 0xaec15b89c50e86 0x1b32814cac50d82))) (q (q (w 0x14f429146cd85fa 0x40b61038ef6a057 0xa8c32484690b89 0xe0c5ea86b888d3) (w 0x40be1258b7a97ab 0x296e4fa8a5b1655 0x1f32818c5c308e5 0xfdc1f047cd842e)) (q (w 0x7f480d82a30b8a 0xabc55c43e18bae 0x29c238503386c6 0x40de207898ea06b) (w 0x289a81ccfb71789 0x5cc05d503b83da 0x2ee1508ded1816 0x40f61c283811a71))))) (q (q (q (q (w 0x12bc81fc40f0a49 0x241c48289112083 0x22ac82088aea087 0xe3a820c89f1142) (w 0x3ed4357504593d6 0x411e1b18fb89f6b 0x2f761f1844317b9 0x37c26380591371)) (q (w 0x1e9478e87130b96 0x279436d81a10042 0x36341f6814917d6 0x13fc3b5471395a6) (w 0x4044253504989f6 0x11f423c876a894f 0x14d46c68908a097 0xec66e504d9b8a))) (q (q (w 0x13aa827ca170f2a 0x41461248ce30d1e 0x3f7c6f3868d1665 0x1a546f3c0b70d1e) (w 0x36ec66e88b901de 0x2b2405b9051209e 0x2e52829c9031726 0x170c3cd82a3138a)) (q (w 0x2ccc4838b7509b6 0x24548298d9f209a 0x33741b180ef1bce 0x36ec82782131172) (w 0x2e4c564810320a2 0x1712109c0b71206 0x2a525c9c68f0b26 0x11d41cc875b14d2)))) (q (q (q (w 0x2b246be8df9054e 0x19046d98da0952b 0x128c39c4b958b8a 0x18642fa8613135e) (w 0x144438a89170d7a 0x6440d6890910b6 0x241c0c28193035e 0x3bdc54a8009000e)) (q (w 0x285c48082a3054e 0xda43d84619816e 0x240430c816710f6 0xa8c50b822d054e) (w 0x2dc54a81431dee 0x14f453d857e8c33 0x11d420381431212 0x21ec5be8473120e))) (q (q (w 0xfc5b08a9502ca 0x216a38ac0b70c32 0x6140d689091ff6 0x2d845be84750e2a) (w 0x240038619007e 0x2b4a30cc0b7152a 0xc8c5cf47158a9a 0x7ec5d288f31cc2)) (q (w 0x24223d8c007066e 0x1ec453dc9170e2a 0x14a423a816710f6 0xfc2398b6116e2) (w 0x2dc54a8007066e 0x360453d47b18c32 0x240c48684750646 0xa8c0b2887b1b6a)))))) (q (q (q (q (q (w 0xfc77b8353016e 0x1864003817b16ea 0x244a191ca950f62 0x2e6c2f68603103a) (w 0x34ec29189170f46 0x2f7422284070d7a 0xd4c1918e0108de 0xfc77b82a3045a)) (q (w 0x2dd46da887b07be 0x1ec40bd8165120e 0x2a540a186191222 0xc8e05b8903000e) (w 0x2dc51285c30549 0x18640368c4e8c33 0x1e8e05b847108de 0x24246e2853d0f8d))) (q (q (w 0x94c48381ad10f6 0x904654810318b6 0x313c00780691832 0xf141fb861908ca) (w 0x1e8c23a80b7121a 0x832120c3230426 0x10bc0ea8717209a 0x1b412b88b9066e)) (q (w 0x2dc12084730882 0x83619182130f46 0x22e4217904d0e2d 0x24246e2880084a7) (w 0x241c0d684af10f6 0x1ac60c84251a12 0x2894347891504a6 0x9042398441041a)))) (q (q (q (w 0x84c48080b70f46 0x2e9c7d4420d8646 0x16fc2fd863f1742 0x2b2c5b082a5144a) (w 0xc8c10680b70c32 0x5d475d89068483 0x93445c877d10f6 0x2424191820d0482)) (q (w 0x21644fa425388ea 0x11d41298ac91212 0x834120824d1172 0x54481542538646) (w 0x29542db8d1c87ef 0x123480b8913122e 0xfdc43d81af106a 0x1e4c5588aeb0f5a))) (q (q (w 0x40c42c84f513ea 0x241c1e288b91202 0x245c1b18b8287ef 0x21ec29e8e670c62) (w 0x2b22318c909120e 0x2424318816107ee 0x22e411682131202 0x36742388323049a)) (q (w 0x11bc2fa841f080e 0x83412080b704a6 0x84e1b48b68841b 0xaf455c415182a2) (w 0x94e3388a848483 0xf3c191cfa513c9 0x107e326869487ef 0x359a318cfb71061))))) (q (q (q (q (w 0x12044194695897a 0x1df67ce88ed0afa 0x21ec41a84811d75 0x144442d81ad0362) (w 0x242410689050efa 0x120456089f48efb 0x1e4e10689051212 0x13023d1c63110f5)) (q (w 0x2b54671904f1f92 0x1e8c48047b182f6 0x20d405281af0f62 0x240c3be89070f26) (w 0x28e23bec64d041a 0x12044fa47939f42 0xe3c0f18dd48f63 0x244c16482a30c92))) (q (q (w 0x23d4240847f106a 0x2b04484828108ea 0x2454347890f079e 0x27d43be820d120a) (w 0x2d1a106c9091582 0x85400e82630602 0x4f41cc80d70276 0xdac7da401d8346)) (q (w 0x8563388c1681af 0x264a180c61315c1 0x1b9469f477d8b0a 0x161419c86570cde) (w 0x1ac2ff8999151a 0x1eac169899f0e96 0x264c6418359143a 0x80c4a2872f040a)))) (q (q (q (w 0x12bc2c28c968dcb 0x19bc0be899f12d2 0x26646b887ab0d22 0x1b94125823f0492) (w 0x251439782051326 0xe1c79a46e58406 0x1b960fc86e50706 0x161407b84a5192d)) (q (w 0x1e5412489990f56 0x325a3e3c99306c2 0x16145008beb09da 0x50c1a986271332) (w 0x38845f988ad0f8e 0xc3c3488591133e 0x261c70e8f350616 0x1b9410181f903c6))) (q (q (w 0x25a2187c2051326 0x2e8c722807d1e32 0x22341378275128a 0x80c6df88ad070a) (w 0xc9c1b04627861e 0xc3c13786270f8f 0x80c4a2872e861f 0x5b43d54627861e)) (q (w 0xc9c1ac480182d2 0x267a193c30f047e 0x25a42a186911042 0x387456887ab02fa) (w 0x26840fc8987064e 0x22340a1830f0dca 0xc3e10186271002 0x18c1538fbd0e5d))))))) (q (q (q (q (q (q (w 0xc3c4a282a5053a 0x3cd2193c249000e 0xc2c14e821d04ea 0xc2e18f832c843b) (w 0xf9418fc3391ac9 0x2b6c14e834f151a 0xc7c546462785a6 0x237c4ac431f9c76)) (q (w 0x2d40a18407115a 0x279c2ff807d0162 0x264c18f8a170496 0x189c1538fbd0e96) (w 0xc7a313c2d303aa 0xa7413a82770bf6 0x1d2c3138f35047e 0xb4c18786910d26))) (q (q (w 0xc9c17787ab05d2 0xcb410e830a863f 0x3cd210ec30f063e 0xf92185c32f0662) (w 0x141c7a483279aee 0x8fc7fc830b10da 0xc7c196821d0496 0xe5210ec30f0d22)) (q (w 0x1bd436d8753003a 0x27944f58beb00aa 0x23644a188ad13d2 0x36fc5d6401d930a) (w 0x874094812b0f56 0xa9c80c83968617 0x22b41b189451816 0x40c18583610286)))) (q (q (q (w 0x22b2185c21d1c66 0x1f415380ab14be 0xc94152829d139e 0x40c4a283630616) (w 0xca41ac430b843a 0xa8a185c21d0616 0x8741b1832b1f72 0x34a445681031fe2)) (q (w 0xc2c10e89450492 0x21b4283801c861f 0xd6c07587ab024e 0x92469481030652) (w 0xc2c187821d128a 0x26742a1888a803b 0xc2e80e85ee843b 0x138427a86e91141))) (q (q (w 0xc7e515891c861f 0xc964b4815b1251 0x2422194c43f0c19 0x93c638432b8632) (w 0x30a41e046278fda 0x364c62685548783 0x19ac2f6852f0c02 0xd8c1ae835b045a)) (q (w 0x24dc5628395054e 0x1b044e2817112e2 0x101c4ba8c1b1736 0xe4c77383168dcb) (w 0xd741b0836305a6 0x10c41e7806d08c6 0x2e1a218c407129e 0x19c1b08a2505a6))))) (q (q (q (q (w 0x1a3c4b9800700da 0x123a37ac6911212 0x18cc27e8505057a 0x364c4dd8c211b12) (w 0x10cc220881d12ee 0x114437a842f0776 0x1a844b789350862 0x27144f2877f1212)) (q (w 0x27ac3f286c10e86 0x10ce34789730d22 0x594247c7fb1145 0x279436d84330286) (w 0x1b9637286911212 0x1adc4bb866f19e1 0xeec22184450ad6 0x10c44bd86f5085e))) (q (q (w 0x24244b889370866 0x1d0c4e289e50efe 0x1a444f587fd0d82 0x163a218c68f12e6) (w 0x138c3378c2505a6 0x25dc4dd8c210d36 0xeec22084450ee2 0x1ac292842f094a)) (q (w 0x1e943fe84310286 0x24dc4af89e513d6 0x1a44484840712e2 0x228a218c68f12e6) (w 0x10ce0a1817b200e 0x163e34884311212 0x197c1ad868d0a5d 0x1ad4312465f8cc2)))) (q (q (q (w 0x1b94667462584f6 0x3be40e4468d92f6 0x19c5d346e5885a 0x1e7c4bb46e58dca) (w 0x1d4c1c982a70562 0x23c40f68317153e 0x24dc72f868d0dca 0x2424347897312e2)) (q (w 0xbb417982d30d22 0x163c335873d0a5e 0xe4e1a783630862 0x23c44bb862b0fe5) (w 0x9d41c38de91386 0xd3c312839303aa 0x1a44484868f12e6 0x10c4335852f05a6))) (q (q (w 0x18ac4c743938b1e 0x9b41398a4d1386 0x25d434781d5045a 0x1a3640786c08c4b) (w 0x1984312858f06b9 0x163c1ad4625880e 0x205435c46258c4a 0x2e6c2f686618c56)) (q (w 0x26ec4f58c1b0ffa 0x9b413989c312ee 0x1a3c0ea822d04de 0x19846c446e592ea) (w 0x1a3c4b989771376 0x23c4119903a8cc3 0xa9c13b86611986 0x1ff43f286911212)))))) (q (q (q (q (q (w 0x25d4347897313d6 0x63c0d880768cc3 0x6ac432805f088e 0x228c081810f04fe) (w 0x39d418d807d0c02 0x8cc0f687290bda 0x2e6c3308de911e2 0x7543608c1b0e86)) (q (w 0x247c20386e51212 0x1a444ba868f12e6 0xab402a82dc80bf 0x2bfc5138b6907aa) (w 0x8cc0f6872914a2 0x37a44e188f112ee 0x1c8c1b1827504f6 0x247c3728a8d00be))) (q (q (w 0x25bc49a825b03aa 0x25cc3488909080e 0x3b7a02fc9750d1e 0xe4c1c283870b1e) (w 0x17e0ed805f0c4a 0x8cc2d78ea3018d 0x26ec546830b0e46 0x25cc2c289c312ee)) (q (w 0x31c753829c80ef 0xb7c3608a510e86 0x9fe3498909031f 0x325448f818f12e9) (w 0x1a4c48481db1ff2 0x350a156c05f12f2 0x23c411985ed0c02 0x2e6c67d81e3053a)))) (q (q (q (w 0x25ec3608c1b0e86 0x325448f82ad06d6 0x25d44bc840703b6 0x17c34989091ff2) (w 0x17b45a58d92855b 0x27ac60d87fd1736 0x19c41c9c22d12ea 0x9cc3448a4d12f6)) (q (w 0x25e420381db055a 0x25ea156cff900be 0x1a244bb8a4d19fe 0x3fe40ea81db1386) (w 0x17bc3eb89cb04e6 0xab44b98585045a 0x25d402f8979080e 0x1a2435c862a8b1f))) (q (q (w 0x37a414e86011bc6 0x8cc5da80c70bd2 0x7540ed830b1806 0x163c4b9858503ba) (w 0x101c4bc8ff9055a 0x25ea312c05f12ea 0x195c30086711a86 0x300c5da8b510bd2)) (q (w 0x189448f835905a6 0xab44b985850b1e 0x17c4bc840703b6 0x300a156cff912ea) (w 0x189632b858f96a2 0x1a4c16989730b0a 0x19864bc8c9506b2 0x18ac37ac2c3018d))))) (q (q (q (q (w 0x25d418585e90466 0x2d723ebcc03176a 0x1fb65ce8c2509c6 0x25cc349890905be) (w 0x300c5a887d70b0a 0x19c4330891f080e 0x9dc34486b912f6 0x3fe4156826d12f2)) (q (w 0x17e0ed897500be 0x300c4bd8b51169d 0x76c1ac82d31a86 0x3f5c4b942ad8c9a) (w 0x25ea330c6930d22 0xb7c34486b90fda 0x76c3268c95123e 0x300c5a886611212))) (q (q (w 0x1fb616983168faf 0xdac59047f386b2 0x1a2435c897b0ce2 0x8b4529480192f2) (w 0x20566cc88f0901f 0x293435c829d0c02 0x195c337867112f6 0x3022419cb51176a)) (q (w 0x3af41d185ed00ba 0x63c47883650466 0x96c30082731ba2 0x300c5da833d1fda) (w 0x1d0c16f831703c6 0x25ea0c7c9750d82 0x1a2435c87d7101e 0x9c4198115031e)))) (q (q (q (w 0xb7c18b832b03c6 0x1d0c60181db062a 0x19344ba8fed0d82 0x2c342e48976831f) (w 0x19c40f1897b0b5e 0x300c5a886571066 0xcae3268c1b13fe 0x1b0c30082370bd5)) (q (w 0x173c4bb86cb1386 0x28042d783d50b92 0x232c49a825b03aa 0x27fc6018bb512de) (w 0x2dba1eac9731836 0x25ec30087d78ce2 0x19340ea8b0d1386 0x18046e88814901f))) (q (q (w 0x78c40789771002 0xcac16c82e307aa 0x2424349866112e6 0x203419e81db031e) (w 0x3fb46018bb513d6 0x25d20c7c64d12ea 0x2b941a5427f84fe 0xa74478823314a2)) (q (w 0x29fc4ff85af03c6 0x25dc6018c1b1376 0x25cc4e180770b0a 0x24d412d81d504fe) (w 0xd8c7f6897512de 0x1de0c7826f04f6 0x270c4bb862b1b15 0x3fb40ea827b070e)))))))) (q (q (q (q (q (q (q (w 0x2c344bd418f92e6 0x195c6c5867112ee 0xd6415682d30c02 0x306c5a88b11031e) (w 0x1dc48f88f11806 0x25d44b985850c9a 0x1f1c7228c14831f 0x37a41b18385070e)) (q (w 0x7540c78d3f053a 0x1dc48f864d126e 0x3fe464a418f9fda 0x19340ed818f0d26) (w 0x34aa0c7c077123e 0x39c4451801b1772 0xb4c170835b02ca 0x178c5ae8b130a7e))) (q (q (w 0x257c257840d082a 0x19c44b788cb126a 0xd6a13fcb5112f6 0x9fc6a482f70866) (w 0x25d434989090726 0x350c4bd86711806 0x9fe4f28c070c9a 0x270c2c2862b0bd5)) (q (w 0x300c5da827f12e6 0x8b413782731a86 0x193403b891f031e 0x17c4ba81d503b6) (w 0xac451340779fda 0x9fe47881ed031f 0x7a477184e715fd 0x1d0c40582d5039a)))) (q (q (q (w 0x10d44ff8c2114fe 0x306c60186c10fd2 0x9fc11f891f0dca 0x232c49a825b045a) (w 0x25cc348890912de 0x25e434789bb12ea 0x20444a7427f80ee 0x27fc23a8ddb15fe)) (q (w 0x23c40f68c1b0fd2 0x17c0ea827f1bd2 0x25cc34889091fda 0x25e434789bb12ea) (w 0x1794148427f80ee 0x11cc23a807d0c66 0x2bfc4a783c508d6 0x2a4c4ff8ddb0b5e))) (q (q (w 0x23c40f68c1b1622 0x29343378822855b 0x9fc4bd82ad1bd2 0x3fb402f81d51376) (w 0x1a3c4b986911212 0x9fe4ba807712f2 0x126c03e8b6d1081 0x253c1e2846b08e6)) (q (w 0xab60f68ddb0b62 0x37408e80590d85 0xc5c39485ed0d96 0x247c1198a430636) (w 0x1d0c15685cf0fe6 0x20345da8a9313fe 0x27ac6018c1b0d82 0x25ec6f488f103da))))) (q (q (q (q (w 0x187c300827b04e6 0x242413f89771386 0x25e4347869112e6 0x24d412d81d500ee) (w 0x17c4ba896f1196 0x187c4e1405f9fda 0xb7c604407783aa 0x96e1ee85c4823b)) (q (w 0x3f7a13fc2c718d1 0x5f425e865f0f2a 0x2a9461742ad802e 0x3edc61742d59c92) (w 0xe4e75489148657 0x28ca1eac3650399 0x239c45a43dd820a 0xa440d080271d3a))) (q (q (w 0x1d4c1198a3713d2 0x1b04509872d13d6 0xd241b286ca882b 0xb74612819d1d52) (w 0x17fa16ec6c10dba 0x2e2a1a4c427049a 0x125c59d8abf1976 0x139e2118ec48867)) (q (w 0x3c0be8c7b1acd 0x16c62ad8e288a7f 0x1796761822714a9 0x285a330c3891e61) (w 0x1b9612582a10436 0x1fce1c4816506b9 0x283a078c0f11e21 0x93c69e480180ce)))) (q (q (q (w 0x203e04a84629017 0x1eca408c4071871 0x209a40ac11b155e 0x16ac14e88338586) (w 0x349c416485985d2 0xc1c4aa48df915a 0x23c64a6895b12ae 0x13ca47acb0912e5)) (q (w 0x2a345568d8d1b8e 0x24561e78fee921b 0x952030c44700c1 0x259a223c0d304e2) (w 0x12bc4b5898f9a3e 0x1b5c55c49c38cb2 0x273e6cd88a28daf 0x10162028df512ed))) (q (q (w 0x22bc4548b070c49 0x283e36c8ac48c4b 0x3eaa50ec37d1055 0x2fdc4974105820a) (w 0x287c0cf88ac9457 0x118251cc9c51426 0x43c27a4a438906 0x2dc253dc50314bf)) (q (w 0x9345794a85807e 0x2dc6748df31bfe 0x2a9600389fa952b 0x27ee0348af313f5) (w 0x11ca568cecb1a71 0x11c2570c3a5074e 0x2eea220c4730882 0x13c2105c20b1ed2)))))) (q (q (q (q (q (w 0x3b744204ae5894a 0x2c1e2ab8cb695e7 0x3502584c3531c89 0x155c47f4b4783b6) (w 0x2d2e0a081b88aaf 0x188e6798b470c45 0x6aa5b6c5010af9 0x2dbe0bd80b10256)) (q (w 0x49c0ff83310659 0x34c02381b48663 0x2e0e05184ee836b 0x31a5c3c0ed0355) (w 0xe246354ba1943e 0x1be609386f89747 0x37b25d2c1771f35 0x11345fd4bad8026))) (q (q (w 0x2eee0078fc89773 0x1a525e8c00f17a1 0x31443b84695801e 0x2f765fb83e28ee3) (w 0x2b3c6c04bd997b2 0x2fce0cd8f4a959f 0x4251dcbe11475 0x165c3e6401183c2)) (q (w 0x27ee03189fa8f9b 0x1d1a310c6230c41 0xe847d7462382ee 0xf8616383e08e8f) (w 0x189a259c3a10965 0x6fc7894627801e 0xab617982ac97f7 0x27ea273c01309cd)))) (q (q (q (w 0x5fc5d749fb800e 0x15ae1db856a975f 0x31a040c15d0101 0x9ec597415d812a) (w 0x302632f866c84f7 0x302e1e780851029 0x354a614c0b51d05 0x29a462f4c398246)) (q (w 0x316e0d88836989f 0x331262fcacb018d 0xe0c2ce4c6b8a02 0x31ac4514c71870e) (w 0xe545358b6c9953 0x233a661c8a3196f 0x2f6c1bb80550046 0xe543d987fb1cea))) (q (q (w 0x233e4e28a130e86 0x11ba667c2a71d41 0x11822e8c9af0ba2 0x2282200c4011c9a) (w 0x3a5445844619db2 0x39ac38a885099ff 0x3fec414485193ea 0x347655c82af1082)) (q (w 0x247a68fc2af1081 0x3dcc6c64d2793ea 0x270c57b4d3b93ea 0x218a69eccf716a2) (w 0x15fc2818e6b0a76 0x2de43724d4191da 0x35de5c888269aa7 0x190a6a9cd531819))))) (q (q (q (q (w 0x185409986471e86 0x2cf443841339a42 0x56c48d461592f6 0x40fa59ec89f129a) (w 0x3d9c0d04d8182b6 0x18ac81b4d939cae 0x36ee4af894f12ea 0x25da6e2c48115a5)) (q (w 0x14f43894cf199e2 0x4ce0998e8e8e27 0x371e45682bd1059 0x228a6e8cfad0341) (w 0x14ec4ae4dd59cf2 0x22b404a89589bcf 0x21f41be892c9bdb 0x1a0c5a24af995f2))) (q (q (w 0x379e6f3894c968b 0x20ca6fac87f0f99 0xf3c2784833858e 0x37fe7e382a49bf3) (w 0x14ca700c2af107d 0xd32686c5311a1a 0x12bc16f852514fa 0xdac16f89a294fb)) (q (w 0x1912714c34b069a 0x2dc5c28acb1ba6 0x17dc1498b949597 0xa942df85fa970b) (w 0x2694565863f170a 0x2b2e05b8b6113ee 0x268a5c2c4651c15 0x3d444ac4b959c46)))) (q (q (q (w 0x243c08d88a89ba7 0x243c08788689c17 0x382a711cdf909e6 0x13cc2788d2b1ada) (w 0x3a226b6c4f11c8e 0x382e2be88ed08f6 0x1b4c07d82650319 0x3ee1d9876b0de6)) (q (w 0x153a0c6c67b0bd5 0x12bc4694265887e 0x19ee2e48a0a8a9f 0x2dc2505c0851e51) (w 0x103c22f4e33800e 0xf3c2c287609c77 0xd7407883589c9b 0x395e0338fd481e3))) (q (q (w 0x24740a58e6310f9 0x1c0c0cf4e559caa 0x397e1b488808e07 0x1b6c482870b1069) (w 0x398e5f589e50236 0xe3a733c2af0f05 0x8cc5b4438f8a0e 0x3a0e79389069cf3)) (q (w 0x18da74ac2c71d55 0x39344b24ea18562 0x141c4294ea392ce 0xc361868fd09d4f) (w 0x15fc4ee84ff0a95 0x373c29e89d093bb 0x17fa4e8cd8d13ea 0x3aee12583ab074e))))))) (q (q (q (q (q (q (w 0x33342794ebd9ffe 0x17a2762cab1153e 0x18e2765c435087a 0xfce1f883f3142a) (w 0x24922aec55d0d01 0x2442340c9270b0a 0x14044fa4a159ade 0x242477688a29adf)) (q (w 0x289401f8e329df3 0xff2719c0b7054a 0x1dfc23143fd8aae 0x3b0c2f282ce9e23) (w 0x3c9e38f823c9e27 0x2052794ca3f0f29 0x31047474f3180fa 0x11ec5694c418c26))) (q (q (w 0x184c7088f129d1f 0x17e43a285fe9c23 0x12e115804a8e8b 0x26c27a1cde30545) (w 0x56c29249b18b8e 0x4ac7374f49895e 0x3d4605a8fc09e97 0x265a7b3cfed0545)) (q (w 0x3da62f68ecf0c06 0x3dce10180b51ecd 0x105a7cdc2031ecd 0x166421c8269196a) (w 0x6840448a0284d3 0x20ac41689dd17d6 0x5c40bd884108ea 0x6c6868a9b0286)))) (q (q (q (w 0x105e41788391086 0xa0c3008bef0b5d 0x105c2038ecf0bd2 0xabc42688470b0a) (w 0x1b6c56282a70db2 0x2e6c4ff89e514d2 0x3dcc06386931836 0x5ec7a548398d22)) (q (w 0x20e402b884893bb 0x20e67b980c70d82 0x29a40d08083082d 0x50c06389e50db6) (w 0x37f220bc4231a1a 0x10cc456874500fa 0x21cc1578afb1162 0x17e42d08417105a))) (q (q (w 0x11d4349874b1476 0x108c6868a9b02e2 0x1a447b980c71072 0x1aea20bc9dd001a) (w 0x17441a98abf1976 0x17e42ff8cb30b42 0x37ec686874b0936 0x1a4421186931b3a)) (q (w 0x2c922e8c0a3001a 0x3455f869117ea 0x25dc7c189f48e8b 0x126c24a89f09073) (w 0x27d44f089729407 0x2e824f0c9eb0ffa 0x49c02380410406 0x19bc41c89e11b4e))))) (q (q (q (q (w 0x271423a80a31406 0x126c55f86930d82 0x278600684990ba2 0x17444f084650e89) (w 0x119624a84990936 0x25c456985351555 0x35ba232c47508ca 0x8b47e1449588ea)) (q (w 0x23d475085eb018e 0x18ac4bc897712ea 0x306c5cd84950d26 0x11d424d89eb0fca) (w 0x11962e884650d22 0x3c0a223cd87088d 0x18ae063844717da 0x8b45f28f690f19))) (q (q (w 0x3bdc15182c1058a 0xb4c1748d650c56 0x306c5cd80a30182 0xb063498c0316a2) (w 0xcb415182c50675 0xcc01e82c10daa 0x28c0d98471007e 0x2e0c40e40338d22)) (q (w 0x5c468684070066 0x119434885d10d26 0x20742374033882e 0xb0634980a31706) (w 0x31a174caab1aed 0x27141538f0f1d2e 0xcc16086c1158a 0x1c2e884650146)))) (q (q (q (w 0xddc76940338012 0x22b444681130342 0x28e44a1898511b2 0xd740638143143e) (w 0x6d403d82711dee 0x2b145e382a706c6 0x1c23280a313ba 0x279436d8033160e)) (q (w 0x1a4400486c1138a 0x23dc67986608583 0x2c1c00485d10582 0x6d2160c6910066) (w 0x1dc41e0827d1fda 0x28c4ee82c11706 0x24003869308ca 0x7fc10540338066))) (q (q (w 0x1a4c23280330406 0xce00484170012 0x196c32b84af1a35 0x2c2fa8304836b) (w 0x32742178617181e 0x1c1dd83db092e 0x1a443a580330bba 0x176c34982290b3e)) (q (w 0x31a0ffc6930452 0x400c614820b941e 0x15c423427d8bb6 0x258470b89888583) (w 0x335a19dc59b0b2a 0x195427982ff01ba 0xc1c28085850ae2 0x20fc4208849095e)))))) (q (q (q (q (q (w 0x26ac4d68057109a 0x20b2160c3150582 0x1e9460382c1066a 0x27fc36089c513ca) (w 0xb066018b511836 0x16b44ca8af70cb5 0x259428084e085ff 0x193c28084f08783)) (q (w 0xf0647a83c11386 0x25e4447853d16d9 0xb4c17f83c112d6 0x1041968165078a) (w 0x2d44160812b1e96 0x300c6038a6913fe 0x36cc06389e51836 0x36d42ee82210456))) (q (q (w 0x171c348833d0036 0xcc0ff80070d26 0x2d416080c685ff 0xcf400d82ff0166) (w 0xcc34985c70d22 0x20fc76c884e8583 0x22c21e0c84d05ff 0x15c1e0441788c2)) (q (w 0x11863608c0316a2 0xd8c38383311a39 0x13bc23a8f6d0bba 0x1c5bd8e111e26) (w 0x3862232c0c70b3e 0xcc40208da71a82 0x384c2ee82210456 0x11d431d83ff0c82)))) (q (q (q (w 0x38e2198c74b0066 0xb4c198847109be 0x301c534846508c2 0x7fc13e861713ca) (w 0x1a44349874b0066 0xcc61608f51018e 0x1774110822b0081 0xcc4059812b1be2)) (q (w 0x220a110c69304fa 0x3f3c198c96d15f6 0x25ac5ca852288cb 0x2d441e082af08ca) (w 0x101c4f28c030f4a 0x5941aa8b7b0bfe 0x1d2c0198f4b0286 0x3d4406386910d26))) (q (q (w 0x1c1c7cf446585a6 0x1184006800716f6 0xfc01e832d05a6 0x3d44063822107b6) (w 0x1d2c019827d0582 0x7fe0ff86910d26 0x2a6a110cd3d1805 0x3dcc105427d88ea)) (q (w 0x212c04188ac8417 0x27944fa8e7c8583 0xf423884751b4e 0xcc0818035024e) (w 0x1ed44b944618d22 0x11d44fa8af289bf 0x167c2808af28b3f 0x3fac20b88ae8b3f))))) (q (q (q (q (w 0xd8c1ae81430782 0x300c55c86db16a2 0xb4c232869113ca 0x86c2f285f5065a) (w 0x111458e82cf085e 0x192432182a704ee 0x31c230859f1536 0x82c0ff8033000e)) (q (w 0x2ca44bb41ff9ee6 0x20e459489728417 0x11d424d8da713ea 0x3e1210dc0c703fe) (w 0x250c46c826309a2 0xe54562869d133e 0x1b044e2869f1652 0x363421d89eb0ffa))) (q (q (w 0x82e6d3820b13ea 0x82c4c9840312e5 0x82e34880c71b4e 0x98c15586751261) (w 0x2cac26883ef0876 0x27d45e38ac513da 0x9de4b5895f1b1a 0x86c1058da72089)) (q (w 0x3f3c0d98b0a8417 0x10ba10dc9791146 0x223c2b583891f3e 0x2db480b853d1346) (w 0x86c28084e11316 0x279460387a514d2 0x126c23883c5080e 0x126c54d84ef001a)))) (q (q (q (w 0xcc0ff81b10146 0x140413b421b800e 0x86e019821b12be 0x31a13bc53b0429) (w 0x86e10586910436 0xd72030c0611535 0x34c030827904e2 0xcc0d98f1f1fda)) (q (w 0x7fc05180470362 0xac45db40338416 0x279453484df1072 0x31c10d803308ea) (w 0x7fc0518f9b0d26 0x3874197832c8067 0x301c27940479e82 0x7fe01a8b5a80c3))) (q (q (w 0x82e196869105f1 0xd4210dc00715d9 0x75c08042718562 0x369c55141018282) (w 0x3bc07584e484f3 0x1c0578de081d7 0x1124226864a85f3 0x8fc161829c865f)) (w 0x3518406 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,8412526041763293757582),(10,1026919682631073939),(12,657604719695413264),(14,1080966727188471920),(15,1188999232510689289),(25,113812004331655),(35,37886791143605540932545076570524688534),(37,128102769434758),(39,1080990366688133217),(43,29058523153),(47,15704891488),(48,235851150409750),(55,3579082731499056414794),(57,47193029763942231168648880212066566154),(59,1139543212312363181),(64,17780392065163277217908578819422519313),(75,1139531116342124698),(77,1058442681200550027),(93,4178656755611262944001057986052230),(95,126456119214177),(97,175927296401423),(98,203417369329699),(99,1425454),(102,114910240563337),(107,68726725247035),(117,1058466322848080019),(118,103366643605651),(120,65893393987035604224016527),(121,120960977551507),(125,1740989771712052234733328252064278093857697229139720994834),(128,4381525416582241217224683948228744),(130,32437673631758),(132,581900129672843494267743715462),(134,626456299680560257235109888134),(142,517946396431958042),(144,8080583716078418067478),(150,86871620378763),(151,100066162573463),(153,626470506330030860124707995828),(159,1135020363647705166),(162,123615100178952994481725446),(168,50031738830877),(174,95662813470735),(175,1825580289944514897476308764278790),(192,986395533261389980),(198,7342541796896791240926692544692264),(199,62125561430054),(203,547234786332095277797200773256),(204,8117553784115227156620),(207,157232243359766),(208,157232243359758),(209,157232243326990),(210,7018560560291902945999783310082070),(218,13651725641505651310642),(221,80273610948643),(226,873790146729820294),(227,873792345753075846),(228,873796743799586950),(229,124804368777350),(230,14905419600110310195234),(231,873791246241448070),(232,873793445264703622),(233,873797843311214726),(240,107214464712872),(249,10846928735012546469894),(250,10847144907794660253719),(251,10847144912192706764806),(255,114363102060679),(260,819750800968704134),(261,56221839838157080735432850),(262,100067303481398),(265,32438411829274),(266,68727195140188),(269,8634008573885799587975),(270,9298212941231439978587),(271,1630433364417265706),(272,73148646198859329988091954),(284,163425616307353245215308726278),(285,10994736874783114616842),(286,10994736881380184383498),(288,7583793169),(290,130872714015405558066536474),(296,76473450479738993033724076),(297,4612203982417817985053),(298,1053937981860438154),(299,1053944578930204810),(300,1053944579064422538),(301,8560329705973458714759),(306,2211030263823540322784191168659484),(308,2211005499581924213504224828604426),(312,4169432588351825379375),(315,563013182588461147),(316,10201497660),(317,1135037413930401981),(318,113813010571345),(319,1085494515534741673),(325,1360149213027319846),(333,792729753094307879),(335,792729752825872427),(342,1094495118525063315),(351,2271877479334687806636249575604240),(352,8855148803294063091727),(357,8892168412026620747834),(362,563013179299782678),(366,136123914096138964260731154650329780404230),(370,11289668611578937106450),(371,11289920815357093109778),(372,1139531664017686696),(376,467997858884264306003884032134),(378,851282596369686674),(379,1089971177462849682),(380,8486434621845811880075),(383,111834936455230239596232720),(384,9335137998013403193519),(386,102816753819818),(387,13651108587333000847410),(389,58830449360938),(390,139102986379445),(391,103371201177208933120147526),(392,1139543762471190740),(399,1441271740009513050),(400,596758434119240261596547211430),(401,5906153494),(402,8855419042361449373723),(403,76473487395749536770498732),(404,277331515939638287204440408098),(405,1024059),(407,1085495068377850032),(408,1135026963334512688),(410,21475221521),(411,8633913992245169733770),(412,3449203),(413,203425893269605),(420,1058470171138973835),(424,8892172917275381571719),(440,960671695881713977011655163933),(441,20771215838525594552040946039781605407),(447,2515266397298923014271456770277404),(455,226515570262041),(457,7890456553809844866339234337972234),(463,2028466290842674116885172300431366),(465,29922832695026112912244742),(473,14794739153262386675778),(483,4612203991214515150879),(490,122105197404644304371384354),(491,103375185313602399072010312),(494,50031738740750),(496,8892371099300566261929),(497,8486439136441897910466),(498,76473487395749536770457772),(500,113652235435006656753975369),(505,34155438284886500071055374),(507,56630755057686),(509,1085497268072161425),(510,626470808782878218963486712002),(512,100953940049995798590119950),(513,7584096344),(514,131955220938833),(516,1441283832623792187),(520,626470506145563411690359947458),(522,264949393987797700506261118990),(524,262466865186225998015146319882),(525,12175328519691929477130),(527,15436529779),(533,981897982156300426),(534,1053955576194228362),(535,1053962173263995018),(536,8966171581996038840416),(537,626470506330030856275813327042),(544,113813212414094),(547,579418808948415062281202778248),(549,1058470171273437386),(551,932341339932188702),(557,12322906976431257542726),(558,12322785372643846045710),(559,1504246261309063182),(561,1504245711217672206),(564,596757225156504630374375481510),(566,932356183070220359),(583,1288116361289457690),(586,1712225),(590,8892357580805304238225),(591,13873626950668336824372),(595,481941791085035599),(601,284756435243629658348332335110),(603,12470512453668838203410),(607,119860996235410),(608,73148646149313139567640714),(609,133055538421906),(620,1777869),(621,1540294300586934294),(623,193529482362960),(624,1540294300586934342),(626,1058466323049865370),(627,8670996659618042208395),(628,1040455772025438313),(629,8486322025257252348046),(631,1085481323139809415),(632,188022394601542),(633,188022394601494),(634,188022394503190),(635,188021991850006),(645,123314123386405014953541657),(647,436897547735654417),(655,1558296054712647754),(656,1558308699163549722),(657,1558296054712582170),(658,1558295504352788506),(671,8634062628076712738963),(675,76473487400253688703828142),(677,123314123386407213708361757),(679,522480784800931865),(680,2515266406971510306941989988876316),(681,9335147000265996673211),(682,8412710713539151020189),(683,1139543762806726861),(684,9298240006267967611082),(686,1139544310683238557),(687,9335079443521531822237),(690,3579078226246335963158),(691,12987642848257789526113),(692,193520556695625),(693,76473450457222095818039496),(694,43433863667734),(695,57491443542417847953778846112267059206),(696,12765628834200420605963),(697,1058470171944280203),(698,123623216890462264161968142),(699,409871001766641678),(701,73449401725068867697614982),(702,193520556802136),(703,193520556802128),(704,106394770266998495654314081),(707,194620672491619),(708,194621209362531),(709,194621209395299),(711,371),(712,1859767),(713,16242262243),(718,124806650757288),(719,14026932271),(725,1085468127255675049),(728,1139531115805499549),(733,128106460790951),(736,133056142303399),(741,12765561280205473407007),(745,13282160193960348811304),(748,1085481323140030609),(750,128108541313192),(751,131957033337000),(753,1032479775976032704315389599826),(754,1139543212648169641),(761,68727194976316),(774,277331515939561726010775109666),(775,500916249433730844048614312445708524388418),(776,13429788193594314162220),(778,1693492008557969524),(779,1085496717980688557),(780,62569253788949747051257990),(781,1139539913509036205),(784,73148867591322213893497014),(785,599229174639565999459586367622),(786,73148646198826344638726174),(787,73148682898672905106964619),(792,483357),(809,109412029908191688335450154),(815,1103515514066919578),(817,86447494243346119557873678),(820,12322934004627232383050),(828,68725987041368),(829,4169428075405744930830),(831,307042983687456028022492430370),(832,8634112156672665083962),(836,1103514965451964596),(837,134706416484532),(838,30239925518358),(842,8966171582545995710611),(857,1094477526070542490),(864,432),(865,14351864145614343323654),(866,1035941727305842822),(867,14499438098204019736582),(868,14647012050793696149510),(869,14315123789751604543522),(870,2312442301262406305528384630046738),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,8633918497494601515146),(875,131953073455164),(876,131951059410991),(877,3514655),(878,3547451),(879,37782916774058281973399612),(881,2203913),(882,1058448728514699406),(884,981884780364947479),(885,3350797),(886,981871040697942032),(887,3514641),(888,3547409),(890,132503030833198),(891,3547417),(892,824242854582894622),(893,76473450479738993235148974),(894,3416349),(895,3514653),(896,3383583),(897,3394610782210705539094),(900,517946946456313882),(901,1288072926217846801),(902,14499591230488700059682),(903,563012083009732650),(904,14794739135668052885538),(905,247617327665806401165731291165),(906,68725986951197),(907,990912325216264334),(908,3186983),(910,3186987),(912,235850747658262),(913,3449191),(914,114363102093451),(915,1026942225639629000),(916,463901001343385614),(918,3547439),(919,58639839069354977142194310),(920,3186995),(923,3350835),(924,936862535503962271),(926,120410617782426),(929,3547447),(931,2028471242300489109506482273075206),(932,1080963428250878096),(933,16242229475),(934,1711436585595797564),(935,2515266397298923009767857142906908),(936,80273610948709),(940,2621617),(942,62129386946577),(943,3187015),(944,1612350795918622790),(945,14647165200672710262850),(946,3285329),(947,3318091),(948,14942313105852063088706),(949,15052993570294320398402),(950,2908499),(951,19109802627395240610011181249469104162),(952,1085497268005109960),(954,711649014735487006),(955,8855364996965891448886),(956,134706416476306),(957,9335115471769533120691),(958,8855473046524315656291),(959,3514703),(960,7158160955549053804682),(961,3959816221),(962,247615513981974117185715519494),(963,1035908187906162790),(964,3187027),(968,1288079525166702614),(969,481935743771074586),(970,1058448728716075162),(972,5132029044302060292531397067882630),(974,1058442130840871051),(975,626470506071744914045481230512),(976,76473450416684750496833712),(977,100066027593782),(978,3514715),(980,62128917250127),(981,1080944184179867760),(984,53332220174353),(985,157233854013454),(986,23623114832),(987,702641815480746012),(989,1053922586415644778),(992,2089335797133173826439968242941962),(993,25233883161),(994,2170465435547780508135207559380998),(995,842273747042099354),(996,986403780672577675),(998,277330306866150144393750085666),(1001,72846193301955953345216706),(1002,563009333223710768),(1003,1711436585595928635),(1004,78618302996522),(1008,33067857343278268256500813882572209388418291269666),(1009,15705358563),(1011,2621629),(1012,563012083009781840),(1013,14831853648),(1014,170436315242534),(1016,599234011486632664189098901639),(1017,1139513521471742109),(1018,3383667),(1021,157233854013466),(1023,563013732344332348),(1024,119860794843279),(1025,626470808524592267935048097930),(1027,819742553087066140),(1028,12482904122),(1029,1058449279075737739),(1031,12322780866295170981919),(1032,120402764980251),(1034,369333656042594318),(1035,1585329197751697487),(1037,3357676760020258701343),(1038,76171219020333936612565192),(1039,1139544312226996437),(1040,63228093358106),(1041,950376),(1042,12684369951),(1043,1026919683100868776),(1048,21475319837),(1049,8892357563211104788655),(1058,810742502202146832),(1064,1134992878205673552),(1067,684627416971264024),(1068,596756014607177867081553363110),(1083,481935743771099215),(1084,102264782684218),(1087,259998541189180248672323338274),(1098,8633923006042299809964),(1099,53332488454169),(1107,8892141388778314014750),(1113,123615100291544634567647238),(1114,14315123789751940145186),(1116,819735405792378934),(1118,837749804301860922),(1120,562982392235900954),(1122,927821796849270862),(1124,981864992377716826),(1126,29058629680),(1127,130870426128201878874611741),(1129,63777177788441),(1131,1035948324778795213),(1133,13429788193594314203180),(1135,911196410293036462894704099358),(1137,1135006073687965820),(1139,21475319861),(1140,14905419600110645796898),(1141,986403780672577695),(1142,193520556769360),(1143,102816485294234),(1144,916148777717380262761379512370),(1145,819754099772031030),(1146,1053968764360220768),(1147,1139531114798727325),(1148,1049465718582927530),(1149,1139540462862295197),(1151,1139543762806735053),(1158,986372987299758102),(1162,12618090917005437296662),(1169,837768498281513018),(1181,13355924648406880313355),(1182,76167713706561583562055768),(1193,927840490828922958),(1215,1035926881885814886),(1217,1053941280395296874),(1223,916146359274931756155043266610),(1234,932356186829086879),(1235,95667176218673),(1236,1040428282691068039),(1239,113813011112078),(1240,1612416773058781282),(1241,11142342353119804121105),(1242,3383655),(1243,2629919),(1244,2028448957264014187361744988487686),(1245,126451421356128),(1246,581900130890490747562029564038),(1247,131951596798041),(1248,9298244509318241714379),(1250,3547457),(1251,3547184),(1252,2351152),(1253,3449209),(1254,3088705),(1255,1135026963468754974),(1256,8043708243432174264408),(1257,21475762193),(1258,837722313356206107),(1259,3383599),(1260,3088737),(1261,63778184691792),(1263,1657386792259280913),(1265,2892063),(1266,428),(1267,1058449279075868826),(1268,2080555022),(1269,413),(1270,950360),(1271,11142315338119445266446),(1272,9335151511563212128460),(1273,1080977170467922012),(1274,6510280784),(1275,8892380109248801398926),(1276,3383611),(1277,932345739924955275),(1278,594245071879327059109264850984),(1279,3481959),(1280,517972787932479526),(1282,26391433527310),(1283,932356186829086859),(1284,15839617219),(1285,47153419983081675790999567),(1286,8412670175645416308881),(1287,16107307055),(1288,986391134678106271),(1289,3547423),(1290,8634112154473641828406),(1291,1058448728514674830),(1292,11142297321521979711530),(1293,1630433364417462346),(1294,702640715096104976),(1295,21475762223),(1296,8855419025868775497821),(1297,3948013091778682150929),(1298,8486322025257252274310),(1299,26391433527334),(1300,1080949679992578107),(1301,13960241230),(1302,1585329197751664657),(1303,932341891634348191),(1304,109412029908202684592807978),(1305,1288079525166702606),(1306,206715904262229),(1307,11142315338119512449038),(1310,3375152),(1311,8965991420966902775942),(1312,175930249535536),(1313,12322933991431280402446),(1314,1544788004408262687),(1315,3039553),(1316,1771099123350428139534),(1317,15089999657227509891106),(1318,139104596893867),(1319,8892393606303452627088),(1320,481918149437308975),(1321,68723436568618),(1322,1139543212648366288),(1323,7490080713748104462364),(1324,5866722219609308266574),(1325,132502963101784),(1326,1139543212648317130),(1327,1540279455770402841),(1328,4612203985717024194620),(1329,4612172460518827057181),(1330,1288079523287638030),(1331,76168193357941247314985006),(1332,3514721),(1333,2892097),(1334,3481935),(1335,24181431311148993462222862),(1336,3449143),(1337,262466865186225991416331493382),(1338,563013181447208989),(1339,707150362641645626),(1340,73450656103665879947215002),(1341,1540284403572727833),(1342,34759974954640815620964378),(1343,3416379),(1344,2580767),(1345,2028448958170856148560897942634506),(1346,70730204160208885702017159),(1347,995415924709228640),(1348,1134987379708313724),(1349,80273610948704),(1350,420),(1351,1139531116141191322),(1352,436899747295887408),(1353,3481903),(1354,8670902060383414247575),(1355,27649237009),(1356,94904624852840169098043423),(1357,114363102478471),(1358,14765744323),(1359,3383607),(1360,8486150848334338334799),(1361,7785349180),(1362,126457729998987),(1363,1135028616360984765),(1364,2914833287466688176150),(1366,3449175),(1367,157785422086166),(1368,3383639),(1369,3088727),(1370,157783609982998),(1371,925743),(1372,491568),(1373,896312544523829383),(1374,463901001410535438),(1375,9335079443522806939842),(1376,12214542390),(1377,2892119),(1378,48),(1379,3416445),(1380,932341340804694166),(1381,72846451641941377930354847),(1382,14315123807345938333762),(1383,9335115465721481019580),(1384,579424854020289055635369484460),(1385,6510313552),(1386,986391133402873998),(1387,481935193277063182),(1388,842260551895662682),(1389,1058448728581857446),(1390,842269348257251467),(1391,8486186851289478258712),(1392,13893132430),(1393,103366642786331),(1394,188030649040966),(1395,3383631),(1396,58639802126322834567553158),(1397,3416411),(1399,8634112168221497196715),(1400,126457260597382),(1401,9664462895),(1402,1035947768780996691),(1404,138550948626493),(1405,8389001245),(1406,1035930179346415677),(1407,1612350795918393382),(1408,26390359621646),(1409,124807925784691),(1410,8633787858466026315806),(1412,66195846811884692344004763),(1413,981870487116439579),(1414,1139543762806472877),(1415,8486340030308973068315),(1416,3481969),(1417,138553096110173),(1418,129206173802669),(1419,9298240006266692165771),(1420,206716575572056),(1421,76171219020309195453202601),(1422,833263249520951440),(1423,1040445877024571527),(1424,563013732679901244),(1425,68727262117948),(1426,76472970792326687528386754),(1427,3039543),(1428,62129319903279),(1429,852056),(1430,8633913992795529773222),(1431,1135037413930401964),(1432,102816753819802),(1433,990912328639144095),(1434,1396172513025056790),(1435,2351164),(1436,563013179299782682),(1437,8892357580805304344770),(1438,8043708259925788049435),(1439,1139539913039519898),(1440,1058466322915647686),(1441,6715263390866586460175),(1442,1139544311152943261),(1443,9335142475223409205418),(1444,132506990542936),(1445,65288783363653115724300424),(1446,14698438810),(1447,1666400589322141746),(1448,3416435),(1449,1134993975368638494),(1450,270242369075757070),(1451,12507189738243388162054),(1452,12322861933837510909966),(1454,1666400589322010674),(1455,68727194976315),(1456,936862535235526815),(1457,270248416456818714),(1458,87421510336535),(1459,13208332681418425950255),(1460,32989308600346),(1461,981886983818403975),(1462,23623114844),(1463,8080516178032161185927),(1464,8634058125027579117706),(1465,129207784136843),(1466,70730204160225930347012234),(1467,7637740263871517638790),(1468,129207784038539),(1469,1139543212648317098),(1470,1058466322848465038),(1471,111834973357709642949214290),(1472,932356185352691847),(1473,1085481323139833991),(1474,72846451619424479909306545),(1475,6936818032266620067982),(1476,139104597278781),(1477,1139544862318485724),(1478,9335110971469111836861),(1479,13651108586233153658962),(1480,139102986346675),(1481,1053969871657287846),(1483,990912328639144083),(1484,3357676757270472679438),(1485,3481963),(1486,8389550168),(1487,139104060407989),(1489,1139531114798792861),(1490,842260551895662620),(1491,96218677321870),(1492,120960976576539),(1493,788221204657979531),(1494,96768768565387),(1495,1089991518897430667),(1496,11585073225236054728730),(1497,7157994304219489812526),(1498,3416427),(1499,62129319837744),(1500,133056813555917),(1501,8634062628076712550547),(1502,563003285842837578),(1503,27649875997),(1504,8634067138824709456076),(1505,30239925461006),(1506,21475860509),(1507,60),(1508,986391685037965471),(1509,7505387856700126030729720984199195),(1510,13356005721448725102666),(1511,132505110650929),(1512,76473192009125538680750227),(1513,7018293135022669957784852675117087),(1514,1139540460647653546),(1515,1288061931101593622),(1516,1035942277397676171),(1517,170427993702431),(1518,1035942277397692616),(1519,129207784521837),(1520,1139539913509396685),(1521,1139539913509298381),(1523,3088444),(1524,1040445326933483655),(1525,2080587798),(1528,13577312604388730871887),(1529,86446239810705904330072086),(1531,13960339651),(1532,990912328840241299),(1533,20605305834445075151186452002658992134),(1534,50031738740758),(1535,76171182131347190535807180),(1536,1540284404378034201),(1537,416),(1538,68725987016733),(1539,3514711),(1540,73450582456313818746601626),(1541,3800398617788012552209),(1542,71032730812578761746538634),(1544,21476384816),(1545,277331515939597768003812868140),(1546,9298249004116674871356),(1547,68727262249052),(1548,932332544376094859),(1549,424),(1550,517249969260297448407461202620828797698114),(1551,226505905602640),(1552,7584145496),(1553,113813011087375),(1554,3691397142),(1555,3691397145),(1556,932341891634372743),(1557,4381495706021261461097490666356870),(1558,1396179110094872614),(1559,21475860539),(1560,68725986779167),(1561,1094478076094660755),(1562,932341891634348177),(1563,2068998919981883390543564107759622),(1564,788217356300263559),(1565,157240565096479),(1566,8389091376),(1567,1139543212648267957),(1568,76473450479738995382894798),(1569,7383693401798483610300883088785451),(1570,5132046388157954950503711359869073),(1571,936862535235256395),(1572,114852565067384285721010205),(1573,132506990485703),(1574,132506990485680),(1575,1932106369059192911),(1576,16175112400),(1577,1504253408134668358),(1578,581900130816564151434351984796),(1579,103375628089504463544025158),(1580,130305953980587),(1581,837756952133451792),(1582,117112015798416),(1583,932341891298746414),(1584,175938840789109),(1585,1630361895557636173),(1586,1049465169229701254),(1587,76473192009122789901680778),(1588,1040428282691272873),(1589,7785422940),(1590,1585335794821431325),(1591,132506990739537),(1592,1139535512979595432),(1593,8929066404872709161106),(1594,113259898937422),(1595,1089992070801293514),(1596,517970588104065103),(1597,1053958323832209555),(1598,8929278090550621724846),(1599,76171182131326297667141807),(1600,9298244509318174605513),(1601,103366643761299),(1602,626470808782806145974608036021),(1603,73148646153823889913397452),(1604,1139543210836074669),(1605,16980344920),(1606,1139543212648169560),(1607,1072082975572320985181528924174),(1608,626467483757186866425871523994),(1609,1139543762403811501),(1610,8929070911221921120426),(1611,63779392733266),(1612,1139543211641249949),(1613,76472970792326687394119834),(1614,1085481323207401670),(1615,117269494126185788209430562),(1616,132506990280785),(1617,1103514961828012178),(1618,1288059732078313497),(1619,130306826453197),(1620,86869203976222),(1621,1094478076094898315),(1622,986391685037899935),(1623,21475860533),(1624,1139544862318100653),(1625,76171255940846431783051471),(1627,6510313532),(1628,8670987639222433071242),(1630,8412701696994047139994),(1631,13651153627726985224245),(1632,76171182131329593450250374),(1633,86867593101342),(1634,63778184724568),(1635,121510666248348),(1636,15089945614031377539106),(1637,1612345298024587305),(1638,11437508310083813433366),(1639,96218407903247),(1640,6715330999843625746571),(1641,1094495119531794579),(1642,1094477525197996179),(1643,1338782651207984607975840436797446),(1644,1630397080533745738),(1645,1666430276136091730),(1646,873796744135131270),(1647,68916852324294334302339214),(1648,68727195009084),(1649,8929066404873044705419),(1650,70729023460506175280332935),(1651,7158124910807975280774),(1652,113812541137055),(1653,1085482423053713424),(1654,941366128016760879),(1655,1058470171944542378),(1656,1693485416722628704),(1657,1080994218401956011),(1658,11031603344631304355874),(1659,63779392602162),(1660,68727195009053),(1661,1396179110363324454),(1662,87420905979928),(1663,9297870661063897899023),(1664,1441220604195102737),(1665,986404327542382734),(1666,1139531115805270173),(1667,58639506901844915670564998),(1668,100065759912075),(1669,10200784913),(1670,1089991519904153746),(1671,1035927976296177703),(1672,87421442850832),(1673,626471110534645705914879328410),(1674,72846267066411499455242374),(1675,8043496572600890507354),(1676,1040445877024710791),(1679,79171280052271),(1680,129207784546474),(1681,927828394320977935),(1682,1504258905759932430),(1683,102260487618618),(1684,7158160953350030549130),(1685,1540279456575709215),(1686,85770296361021),(1687,7600896314770914394139),(1688,8855274911783164182555),(1689,702614322387607579),(1690,1441238752647159838),(1691,87421509361679),(1692,8412526042313250930856),(1693,9298086840444423774296),(1695,7158183480145401471146),(1697,1139543762470928564),(1698,9298244509318241452204),(1699,842260551761551502),(1700,986399381686542483),(1701,1135026963334570077),(1702,121510666330258),(1703,6862977020473640075402),(1704,1139543212312354989),(1705,71032730812578761746538665),(1706,842269349196808334),(1707,716157561896435770),(1708,981868288160776281),(1709,981886983817895994),(1710,1139543212648366256),(1711,102816485187731),(1712,788217355763310608),(1713,128657693171867),(1715,8634062630277010899082),(1716,510083890325488161882828259462),(1717,4178656753193337445729113929236614),(1718,103371644007166290231492690),(1719,794704),(1720,9335151511563211866284),(1721,1139513522210095274),(1722,1058470170803527855),(1724,1040445325188653191),(1725,792729753027223687),(1726,96768768532615),(1727,8892141388779454971934),(1728,104576031409769848825667615),(1729,1085496717980590253),(1730,1058466873409249419),(1731,1053939631262097546),(1732,1657386792527913008),(1733,1657386792527913007),(1734,6510313560),(1735,1139544862318485692),(1736,8634058098081557733406),(1737,10552519497145680912398),(1738,11585037196439035723823),(1739,990912328639144093),(1740,13355929156955920621615),(1741,9298140884736309698590),(1742,1058466322915647630),(1743,100065759404086),(1744,131957033410728),(1745,684627416971264089),(1746,7305734908138730094727),(1747,1245273),(1748,711652310518538270),(1749,8080547694432385982598),(1750,71032730817082911062605962),(1751,13356005721448724906026),(1752,127004197142558),(1753,128104850071694),(1754,8634058125027780444298),(1755,8670956117324985655441),(1756,52896666536813259746492494),(1757,76171182126839191988600874),(1758,7600878300365559554063),(1759,8855279415932480438384),(1760,76473598022154291630325941),(1761,28723388447),(1762,53332488609809),(1763,1080950781651591198),(1764,13208386729564038815782),(1765,71032804604059206437519502),(1766,9298086833846011830353),(1767,7600761199081552486428),(1768,3579064711049407315982),(1769,1080990368231456839),(1770,927828391099752463),(1771,76171219020333934464827560),(1772,824250551701291150),(1773,13208337187767436369967),(1774,96768767614991),(1775,16175112368),(1777,72846488521905530851418279),(1778,579425459663898580501503492230),(1779,9298140911124588765262),(1780,8486322025807343861928),(1781,515045625596326953935000191002),(1782,8855364983772758269967),(1783,1135033558256984169),(1784,1085481323139948679),(1785,58639654547857848767987850),(1786,18611321801994104493192790222855045154),(1787,824246153117777944),(1788,1540287703315791951),(1789,1058466322848489614),(1790,594282251329500161835642519694),(1791,62569069307998211073687698),(1792,981863889644167215),(1793,6789226075725204021383),(1794,1058472370161959051),(1795,12618662937380367564822),(1796,13355924648408021327914),(1797,1010265462141132823407404638274),(1798,1058442681200779430),(1799,7600770212331275804806),(1802,1139543211641372845),(1805,1062978719843836079),(1806,8412557571359201657000),(1807,1026919682631073959),(1808,1135040163111411824),(1809,103371643899063401802514511),(1810,65893947393870761792094364),(1811,13873032533796472127546),(1812,94909975088665088936460314),(1813,1058466323049701515),(1814,68916852234211894783967389),(1815,1085463728873414798),(1816,8670811983992216232071),(1817,579425459663898571157869510815),(1818,18777373921608059924081185396179214370),(1819,1540294300586418198),(1821,12322906976431257542670),(1822,9298240006267967250602),(1823,120410617364555),(1824,114363102224523),(1825,58639839069354975732777094),(1826,66195846802871445708161179),(1827,1035941174596657182),(1828,1396179110363324438),(1829,1139513522210095258),(1830,13208386732862775025743),(1831,100066162573335),(1832,1026919682631098536),(1833,8486430115490425069607),(1834,8043618172539943247899),(1835,995415378242396303),(1836,981897975645864011),(1837,8633913996085943459883),(1838,8043483057952845250653),(1839,927827290380279867),(1840,70729023428980979902242951),(1841,927841588460380186),(1842,10552519497145680912406),(1843,32438747373585),(1844,69519064483545852848431127),(1845,1134990677303369817),(1846,1630433370859986986),(1847,932332544376094855),(1848,842259452384034912),(1849,76171182140359338062487722),(1850,170427993604127),(1851,175929444237359),(1852,481918149437284378),(1853,1288072927291629590),(1855,25840603807761),(1856,1085463728873529489),(1857,8043618185727237677083),(1858,122408351372412926619615298),(1859,747805852612901954708832616486),(1860,123315045737123898500644930),(1861,581900130410798836606309752970),(1862,1094495670428459155),(1863,53332488609865),(1864,1914089222441812010),(1865,1058466873409659027),(1866,9335137998015349252265),(1868,932345739992227975),(1869,1058466322915647623),(1870,117570471193471488694116358),(1871,6510051359),(1873,886435798775263854489156403279),(1874,10201342044),(1875,86871619870750),(1876,117570471175457090184601610),(1877,9335137998015349260457),(1878,87421711286288),(1879,8597218666330316988586),(1880,12765583798204147130397),(1881,10884029392041627942946),(1882,1139543212648267893),(1883,3547196),(1884,11843327642267988451354),(1885,129205704024239),(1886,175937632559279),(1887,67133518563449852033142546417290903586),(1888,122406174417886809864421391),(1889,1139543212648169648),(1890,15237537589268316610582),(1891,1085497266528444561),(1892,8855283929978474725434),(1893,1630361895557537869),(1894,827020116169976890161529176111),(1895,517972787932512298),(1896,86446239594483646340751407),(1898,3547325),(1899,11142189231282564972561),(1901,9298140897930449190966),(1902,385041),(1903,9298001285247925452954),(1904,837756952401887248),(1905,1396172513025007638),(1906,932341891634348167),(1907,3288653839),(1908,21475172369),(1909,247725469376659478),(1910,30239925461018),(1911,1135020366264647741),(1912,13208332681419029930031),(1913,14955417426364607916704153666395979791),(1914,76170997447705630625464474),(1915,932341341542989959),(1916,819742000042885146),(1917,44131105699797614385815567),(1918,9298140900131283918875),(1919,7158178974346951868550),(1920,8043428987816060264527),(1921,7583793199),(1922,1139514622124294240),(1923,1540340481685938264),(1924,53332421107737),(1925,1062978719373934731),(1926,9298140877039728304144),(1928,1932087675817869326),(1929,76473450479729096623751312),(1930,25233760344),(1931,136128068440738034159215693611858126782470),(1932,50029859676174),(1933,30239791300639),(1934,53332421484570),(1935,981871590655615111),(1936,8855419053355559501905),(1937,2535548817784198423396314847182882),(1938,1103507265045233832),(1939,14905446625006609326090),(1940,601709890642776143012215996550),(1941,25233784929),(1942,1612345298024783910),(1943,1085463728604979342),(1944,644059831388790815),(1945,109411734719758510718410799),(1946,1080962878159519856),(1947,9298244509318241558704),(1948,9298212975316300472413),(1949,1139543212648112304),(1950,87421711286296),(1951,12482977850),(1953,72846488521905530851418254),(1954,108203104088588605979025455),(1955,8855491099955487432747),(1956,12765664862996902928415),(1957,932345738851205255),(1958,8670956114573656211590),(1959,981883686357368922),(1961,8855364983771751915550),(1962,5608458770086332342351),(1963,12987435652987310841948),(1964,837753100084912186),(1965,4243161012901758885910),(1966,9298212957725321977899),(1967,1058470170803527819),(1968,1085463728806281351),(1969,1103514962096447634),(1970,9298244509318174343337),(1971,11745411214),(1973,16912449625),(1974,76473450479740094089068732),(1975,1080992017096761486),(1976,85772108242972),(1978,8855139796093801996316),(1979,8855328947281171587153),(1980,8855274888140710928435),(1981,11585118260681968443421),(1982,932352336927637648),(1983,1414224295265525810),(1984,98967590600793),(1985,16107044953),(1987,8633913992243559088167),(1988,981871590654828571),(1989,842273747041992855),(1990,5866753746456236048412),(1991,7158178969948368552070),(1992,8670879544034477555811),(1993,1441258545937244330),(1994,8855473083357954695207),(1995,851206721006551054),(1996,851274341038809102),(1998,353),(1999,76473450479741192996667580),(2000,347),(2001,96768432914478),(2003,1585320401255915597),(2005,1288061931101593614),(2008,15090877872901359730722),(2009,17044175241230),(2012,1450044),(2013,481917599077490714),(2014,1548336),(2015,71032435610619941236367519),(2018,1589833896957722674),(2021,265742617940320285),(2022,1932107468168167494),(2023,1558308699096301594),(2025,132503030800430),(2026,995415378242396298),(2028,7158129427602614665262),(2029,93469629595694),(2030,14315231909132372639788),(2032,131956898398262),(2033,1058448727910498350),(2034,76473450488742895968469198),(2035,123616354638624696366809105),(2036,107212048482320),(2037,1288055334031802385),(2038,177),(2040,9596821526),(2041,14026547292),(2042,175932330213435),(2043,175934343970912),(2044,189),(2046,76473561187221736735260878),(2048,1612345848116297801),(2050,925713),(2051,3691241498),(2052,2080587790),(2053,43433863667738),(2054,63779392675890),(2055,10551893420373029634070),(2056,335),(2057,1085497266461343889),(2058,1441281086395473966),(2059,1585335794821455960),(2061,1085494517749383337),(2063,359),(2064,12987070839973862924367),(2065,1089987120515678387),(2066,1585329197751697425),(2067,2312442300355490579888528234397719),(2068,34458555273569442103345186),(2070,1040445325121503367),(2071,9335137998015013806255),(2072,1040445326933418126),(2073,12683960337),(2074,936862535235395729),(2075,486447589735653418),(2076,1024029),(2077,463901001410535466),(2078,68915745429563624255717533),(2080,856727655831627959770401718298),(2081,856725237389638863760793190426),(2083,1548465),(2084,15052993577442018426946),(2085,123314603015258981840576578)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577855 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30f4569862f01ad 0xf060eb874881af 0x100a20bc3c51e61 0x140461044458a02) (w 0x118624d81fe889b 0x119644285011739 0x22b22e8ce730bf5 0x23522edc8b10fd2)) (q (w 0x18ae0df81c31c12 0x18be4ba8793129d 0x31fa327c7e50c1d 0x198612585d11c7a) (w 0x3292383c50118d9 0x1b823a2c10b156a 0x139c6d646c78d8e 0x1e3655b88fc8e93))) (q (q (w 0x98c26883ef1be9 0x2b144f68b2b0606 0x15f4476843b178e 0x14444a388dd1f3a) (w 0x385241cc86f0f1a 0x11ec3b5486f870e 0x142c6c689f50a6e 0x24c64f28a691f4e)) (q (w 0x143a4a1c2ab1589 0x20e44bc450f8a22 0x14924d5c1b31073 0x1e940aa8beb01be) (w 0x365c49549ad93ca 0x2242ba8415111e 0x1e2c3c7899b000a 0x23744b584b71b3a)))) (q (q (q (w 0x129447e8989128e 0xa1410f899a882b 0x268c0d08ec30c8e 0x132420a853b0a32) (w 0x13d427881130232 0x2e6c60386db11fa 0xf1423784071836 0x15f429a82a708e2)) (q (w 0x126c4f28a6912f2 0x87e562878d133e 0x87e10f850112f1 0xddc72183931169) (w 0x26244a388dd06c6 0x24ac74f88fd1292 0x6cc44781471f56 0x274051883912f2))) (q (q (w 0x50c4f486c1138e 0x1b6c10f807d0342 0xddc039421f93ca 0x152c47486e701f2) (w 0x51436786c30ed6 0x117c1f3802908ee 0x36c1548095101e 0x133c07d4073828e)) (q (w 0x3e6657837d0d5a 0x268c55f8f3b18f9 0x2b4c747847701f2 0x14cc29a84d51b1a) (w 0x24ac03984070a62 0x223c0a58fab12d6 0xaac0a180db1356 0x15b44e381a1054e))))) (q (q (q (q (w 0x1d4c10f895b012a 0x1bfc36d877f158e 0x279460189eb0d82 0x262c4c4894711ba) (w 0x25e409b88fd1292 0x1e344cf80c11072 0x3e676e884c80e7 0x1af2039c8fd00e6)) (q (w 0x184c7618f1304ea 0x3c4c6448b0c81f7 0x22bc0d88838826f 0x1ce47e80f900e6) (w 0x11a207cc5010f51 0x5162eb81fd058e 0x51e01d8035142d 0x3eaa10fc5bf1b05))) (q (q (w 0x10621c9cf7b1502 0x148c12f805300e2 0x29fc575818b0696 0x180476340538dfa) (w 0x62e23f871480e3 0x2e2a12fc50714bd 0x3cec7b644158f3e 0x313456786468833)) (q (w 0x12c408981a488d3 0x11cc0368b70834b 0x146657f89948963 0x2bc4362806d1b69) (w 0x1b9e5258bc68aeb 0x1f3237ec693017d 0x170c28c46ff87de 0x30d423881e3078a)))) (q (q (q (w 0x12344ad884d0152 0x1ce23a807308fe 0x19242e389cb1e55 0x2a343918073133e) (w 0x2b141538d6f08ea 0x1da42848d8c80e7 0x122c24381cd1d0a 0x1d4c6578ee9056a)) (q (w 0x81405f448b93d6 0x16ec23842058406 0x106476145198546 0x26942e085fe8833) (w 0x146628c86488b77 0x38c22e0c3d91939 0x87c14e478b840e 0x25e210fc2430586))) (q (q (w 0xd04612407380e6 0x322a121cbeb178e 0x18743b8478d8a0e 0x101c5e5478f8776) (w 0x25c2ad84a50a62 0x196a41cc1430f3f 0x1b0c3b182db095a 0x184433f87db0fba)) (q (w 0x9413382170c5a 0xa4451383eb00b2 0x27fc360872d1b92 0x10e46018b511836) (w 0x21c216dc5850616 0x19c459043eb973a 0x1d8e7f68c4c895b 0x116a3eec51b08bd)))))) (q (q (q (q (q (w 0x1a3c039445ba022 0x58c0b081c68d1f 0x14dc29c8acc82c7 0xdce11983728a73) (w 0xb7c08e8ba919ed 0x20d40428904909b 0x22be4fa88a2911f 0x244a46ec4e51ad5)) (q (w 0x218a47ec86d021e 0x13d427b84af0a0e 0x21940878e069257 0x252669b831c928f) (w 0x311a4adc5a31e49 0x19346a1496b878a 0x197632e807292f3 0x6aa4c4c7430d81))) (q (q (w 0x2ebc260498b814a 0x266e66a8072932b 0x2b124cfc11b13d1 0x28a455c49a39b8e) (w 0x19c464b49ab9252 0x5540d249c3895e 0x27761618e0c834b 0x30924f0cefb1189)) (q (w 0x2544974a038206 0x1a440394a39913a 0xbb617680728d23 0x1ca342c68500e5) (w 0x19b403946838d06 0x16362c680728cdb 0x1ca345c64d0d15 0x19342c94a3b947e)))) (q (q (q (w 0x199e33380728b27 0x1ca17bc64d05ed 0x193426144b98972 0x12f625e80728987) (w 0x1ca335c66b00e5 0xbcc03946658cca 0x200e326880285e7 0x1d2a3bcc64d0ef1)) (q (w 0x1934188474b8c9a 0x207e40f80728623 0x31da51fc64d190d 0x334c0394a5f8c9a) (w 0x23fe32688fe9503 0x1ca555c64d1965 0x344c03945538aa6 0x2bb63268ce2956b))) (q (q (w 0x1ca344c64d0d11 0x19346494af19866 0x2c1e3268b0c95ef 0xf92586c64d1c41) (w 0x3a3403943e58c9a 0x2d6e3268c949643 0x32125cac64d1829 0x19345d74ba18c9a)) (q (w 0x151e32685469753 0x155a5d7c64d1771 0x19343f845578c9a 0x188e32686228fe3) (w 0x1ca2bdc57b00e5 0x29e40394bb99956 0x1ace359807294f3 0x328a260c64d0981))))) (q (q (q (q (w 0x197c0394be58c9a 0x1a5634a80728cbf 0x1ca156c2ad00e5 0x193482044318862) (w 0x189e326862697db 0x23c2310c64d0c41 0x193463948f18c9a 0x1896326862497df)) (q (w 0x2d1a5facc0900e5 0x19346864b478c9a 0x2d165a280729813 0x1ca607c64d1c51) (w 0x193409b455d8aba 0x8863268220826f 0x1ca19dc64d0675 0x19347b140739e52))) (q (q (w 0x30ce3269022982b 0x16ea1fec64d07f9 0x193419345bb8c9a 0x251e3268946864f) (w 0x24a2326c64d1329 0x26ec4ef49959452 0x15be2b4856e93bf 0xd72514c1d51635)) (q (w 0x1e4a578caf11f1e 0x3fe41ad47938a86 0x2892626c0f51637 0x31b600380ab049a) (w 0x15f415382450f71 0x262418d42459522 0x31de16f8c2498e7 0x76c12b8b9106b5)))) (q (q (q (w 0x1aec30e8dc098fb 0x241230ec1df0d7a 0x16147484c7fa06e 0x14044af4c859836) (w 0x246c81b891c990f 0x31fe63f89109913 0x33da649c6930dd1 0x1b7416c8d950606)) (q (w 0x17246e44c958d82 0x32965498c1a9947 0x249c4928f451201 0x32ce2448e349957) (w 0x363265ac5351b19 0x246a65dc91f1ab6 0x334e494891f0f52 0x15ba66ac2df1f75))) (q (q (w 0x15be4f287a514d2 0x1aaa671c7a91225 0x996338874d04ca 0x136c686caad1519) (w 0x346e02c8fce9a27 0x14e436181590342 0x4644fa8d8d07ce 0x1e9436d8d130226)) (q (w 0x27c45c4d1d93ca 0xcac48b4d378132 0x83444c4d3d9202 0x14ec56948e591ca) (w 0x1a8e3518ad29a83 0x1d8a6a1c5011b19 0x1d8e0ee8abf0c3e 0x32c4336838705e9))))))) (q (q (q (q (q (q (w 0xbd600b83a90756 0x24dc17a866f18d5 0xbd618a85350ec6 0x9d41c3c68f00ed) (w 0xbd630f82f50d7a 0xbd43b1cff9160d 0x2afc2bf893685eb 0xe345834c6b8a6a)) (q (w 0xe347f68386871b 0x75411f8de8871b 0x2f9e5f3869a83ab 0xe1e7dc8763070d) (w 0x15842248fed0c8d 0xd8c35e86b909ba 0x187c17a838d070e 0xe364748ac4870f))) (q (q (w 0x7d618c81f5062d 0x240448383dd1131 0xa040d889a68893 0x1ad635a8b968ac3) (w 0x12a625484d1192d 0xf5a3b1c3ef2001 0x2b4c6dd43d7895e 0x21da4d3cb13080a)) (q (w 0x338c4844cb1895e 0x2e744b64ce3920a 0x2bb26b2c10f1a26 0x2b0c4764d6b82ee) (w 0x2c410382a49587 0x309455b88fc9aef 0x242465a878c9b2b 0xc5c5718fce8f1b)))) (q (q (q (w 0x23245388aeb081e 0x23ac1c18a8d1806 0x1eec1d483a703c2 0x2b8e0f181c51b72) (w 0x5cc6418299170d 0x35ac5718ff9196b 0x5cc4778e1e95c7 0x3aec70d81c50b42)) (q (w 0x81c2df8ae30496 0x1a4c1068d6b03fa 0xb446388b7a95c7 0x354c35a8e1a85a3) (w 0x25a4521883e8d6b 0x196c25784ed129a 0x2a7c57387f50632 0x1f4475839b0ea6))) (q (q (w 0x395c1df83108737 0x117c4a744ed8856 0x1d6c5738a690afa 0x50427c83970ea6) (w 0x2e5c29a81b9080a 0xe6c20385f109da 0xb1c11286b50b06 0x39c07a82d10446)) (q (w 0x1e541b182d319ba 0x3aec6b581731906 0x1f412587f3054e 0x3032112c0a5016e) (w 0x8940e481cb1422 0x3aec50b8d77016e 0x8346b58adb0496 0xd6a112cae30d26))))) (q (q (q (q (w 0x35c41f28309034e 0x23120d3cbc706c6 0x2b647e787bb081e 0x2322168c14302e6) (w 0x14d43dd88c51962 0xe0c1ad8c7d05d6 0xb467d082d08613 0x180423a86470809)) (q (w 0x69a1cdd03715ae 0x164c7a781a787c2 0x69c4c144ed816e 0x254a2f8c0b70b26) (w 0x13b42f8839b034e 0x3fb414e822d0612 0xb44052807d0b26 0x1a4c6b580b1016e))) (q (q (w 0x359c626864c834f 0x2c405b82d1034e 0x8947b386931ad6 0x89c6d041a795c6) (w 0x34641ef85c50c82 0x69e0d380c6844b 0xf144958eb70f35 0x3b143e1422796ea)) (q (w 0x272c3a688710a0e 0x1d4c3aa8757158e 0x89c38b8535072a 0x2e1c0d583630206) (w 0x83405b81731a8e 0x81c11242279ad6 0x164c1138b771af2 0x1982112c6931ad6)))) (q (q (q (w 0x35dc30c85bf1596 0x1a4c05b824b142e 0x1c844f24225844a 0xe6e16881aa844f) (w 0x21b2276c1ad134d 0x271417f84ed13a6 0x2a343608c270672 0x75c1f08c331ace)) (q (w 0x2ac05882d1014a 0x13b616985930d26 0x261c4b1848315ad 0x21144c18d671bbe) (w 0x17c66198e5112a6 0x193446486712019 0x17c230cc2d114ce 0xb4c30c82eb09da))) (q (q (w 0x1a4c10682d106b6 0x89414e822d0496 0x2ac058807d034e 0x29d453344ed814a) (w 0xd746418ad9174a 0x13b415382950162 0x3bd2276cff9034e 0x198405d8ddf207a)) (q (w 0x12b447140bb9d76 0x35144778f351306 0x2ee1b180bb05a2 0x32b41ae8c0d05a1) (w 0x2c42df85b90176 0xa640fe80a50156 0x69c11284ed052e 0x32d46bb81c48157)))))) (q (q (q (q (q (w 0x92c75d8a171016 0x78c63988b88177 0x2ec1cd8103196a 0x159c48440bb840e) (w 0x27ac53887ad063a 0x6b40d882d3151a 0x5dc68483570206 0x78c05d824915ba)) (q (w 0x2ac1128ff91ece 0x31c34980ab834e 0x168c3f386b88177 0x69e36089c50b42) (w 0x25fa112c6031909 0x77c0ee81d9089a 0x25c423a8c51130e 0xb466b78970852f))) (q (q (w 0xd5e37385cf0d35 0x3e040d38b9d11c5 0x69e0ec81dd03be 0xb440d3868f052d) (w 0x7665358398834f 0x2b4a0eec21b017d 0x101c5de41df9966 0xb4637c8ea6852f)) (q (w 0x49c1cdc0bf1145 0x168668684f289db 0x40c276812d05a2 0x14042d0412d894a) (w 0x4b6349812c85a3 0x13b62798ab30d3d 0x25da2d1cab71251 0x369c27945f1956e)))) (q (q (q (w 0x12940818a8d155a 0x2ab47c084f28c33 0x7440e784a5151a 0x186409383a903a6) (w 0x1a4230cc0ef0206 0x1ad6077864d8986 0x4b40818ff108e5 0x4b630c86b5084a)) (q (w 0x40c1e284a5044d 0xbda096c12d0c33 0x2fbc36a825503b6 0x1be680288408d6b) (w 0x301c2798f830a02 0x40c25c8b3b13ca 0x4d40ff84a50752 0x107c0d3812d01de))) (q (q (w 0x2b0c2794717825a 0x1f0e4ba87218a02 0x196c16f8bef1011 0x137c7678585045a) (w 0xce42798ac10f86 0x279454687ad180e 0x1c5c50684b913d6 0x2df425283a90206)) (q (w 0x14ac20381ff08ea 0x4d401a803d08e6 0x1c5e0d3812d01de 0x2fac57c8f031a61) (w 0x176c0d980c70d6a 0x126c6d089f11b66 0xd1a2edc5c708ea 0xb7c2f6884d0d4a))))) (q (q (q (q (w 0x2b047b58f3f0466 0x301c36e8bb509e6 0x1adc4f286c11806 0x27dc31d80c70d6a) (w 0x11d43e185db0946 0x1a3c3bc868f07fe 0x14ac29387171726 0x7fc2398441080e)) (q (w 0x1c09784a50206 0xd401e8b7d0076 0x176e09680ef026a 0x4b409a84a303fd) (w 0x176c25f83bf077a 0x56c46044a381de 0x1c844af897b123e 0xa9c11681ff08ea))) (q (q (w 0xec0818d7d1dee 0x3c342bf403b828e 0x20c3d6863b9082 0x7fc23a89e913d6) (w 0x1294081803b018e 0x12fc26b84a31716 0x3bc09a85db1a9a 0x10bc239403b825a)) (q (w 0xd401e80070d6b 0x22c414b84728e2f 0x2e2c01d88a31142 0xf425284a30e2e) (w 0x35340968135006a 0x176c25f84d7077e 0xb44451403b81de 0x291427942978206)))) (q (q (q (w 0x40c16844a38a02 0x128c4af42d1894a 0x27ac327851e8947 0x13b428289e50f4a) (w 0x24d44b789771376 0x1a8425182d112e6 0xa5c2f084c50206 0x12fc1df842f0d1e)) (q (w 0xf42398407000e 0x11840ff8475006a 0x4d42ed84c30076 0xb46252812d01de) (w 0x14142a081591e2d 0x1e94279851f0a4a 0x25bc4bd89e5180e 0x11864af88cb126a))) (q (q (w 0x3dac2b281b31121 0x118408184a3177a 0x101c14b82d10206 0x12940ff847308ea) (w 0x131401a803d0036 0x4bc2ed803b097e 0xd609680ef026a 0x2dc201dc4b10549)) (q (w 0x2adc456412d80fa 0xd409586fc825f 0x11cc212864c852f 0xa5c52c8a8b0c32) (w 0xd407784510256 0x3f46858042852f 0x1c4438686f30dc2 0xc0c1fa84d301b2)))))))) (q (q (q (q (q (q (q (w 0x4ec18c821704c6 0x1d0c1cc8395027a 0x13b43cd89c50dee 0x40c6d384f311a6) (w 0x21944b788cb094a 0x3bc098801b1212 0x11d45614043852e 0x4c46d381ff09e6)) (q (w 0xa5c07784a50206 0x107425f40438086 0x15846c440d9877e 0x1e5c5bd8b110f56) (w 0x3e045de84f31512 0x17ec34786010f0e 0x73c0e981cb018e 0x2a2c5bb81c703a2))) (q (q (w 0x108c2138d170986 0x3bc25283a90206 0xd40218123080e 0x2f642cf80c681fb) (w 0x130c14b868f09d6 0x1b405684bf077a 0x3f407780d9085e 0x36601a80430362)) (q (w 0x22f40d88e670031 0x2ddc06381c71422 0x36421283a919ba 0xd402180ef0246) (w 0x48c06c84251f1a 0x10e01a80ef0086 0x11ca06cc2330e51 0xd402186190352)))) (q (q (q (w 0x1a7c3388f6a806b 0x3b6c48440438d36 0xf0a07ec3eb1aca 0x69c401413b834e) (w 0x6a60d38abe827b 0x2a00ac1a70029 0x69c2aa400b834e 0xb460d3855e854b)) (q (w 0x209a1dfc1a719bd 0x69c55a43c3834e 0xfd60d38b2487d7 0x3242230c1a71935) (w 0x69c59d44a3834e 0x130e0d38726897f 0x3872269c1a71a71 0x69c6f144eb834e))) (q (q (w 0x157e0d38c448aab 0x32f22b0c1a71ca1 0x69c2084565834e 0x167e0d387d28823) (w 0x29e22b5c1a70ad5 0x69c24e45db834e 0x460d38010893b 0x38b230cc1a71ed9)) (q (w 0x69c506464d834e 0x10ce0d384328c9f 0x2b42273c1a709cd 0x69c42c46e1834e) (w 0x1bde0d388328de7 0x4ca386c1a71b95 0x69c7a14133834e 0x11e0d380468e23))))) (q (q (q (q (w 0x105238bc1a70e91 0x69c1fe4415834e 0x10660d3841887fb 0xdc20d3c1a718d5) (w 0x53452886c306da 0x7ac66a82df029e 0x43c18d414d83ca 0xdb65148dd6829f)) (q (w 0x131c0718b57096d 0x2441e783f7044e 0xdc64f48beb00aa 0x2cac2d4868f1151) (w 0x393c0a7825f1c6e 0x1b043a1831510a6 0x131e75389e5180e 0x3240d0818900e9))) (q (q (w 0x279403ac6ef0db6 0x181c302876b0dd6 0xfcc26686370b32 0x1b1c00f41898566) (w 0x32c0de802701b6 0x323c14781a30342 0x1fbc3968a130de2 0xacc516857f0312)) (q (w 0x1bbc06441899f3a 0x29244d980510e56 0x112028c2b3046a 0x86409c80750dc6) (w 0x15fc31b863904d6 0x32406581a3145a 0x1bbc36d8a690fca 0x116159872b13ae)))) (q (q (q (w 0x4e400f86e300e9 0x29a40d18a2d0afe 0x279437780cb0db6 0x11414789b3045e) (w 0x6241d78003075a 0xe03e80510566 0x301c27885011269 0x7e1d0839d13ca)) (q (w 0x1062022c11b044d 0x1461ca82a706c6 0x3ad45f340758732 0x3cec2e3836305a2) (w 0x32630986450832 0x196a065c58d0e2d 0x50c27241398b1e 0x6260818297033e))) (q (q (w 0x284c1cc8ccf0345 0x5f40e24219938a 0x80c2b98ebb0212 0x22c0ac81a0838b) (w 0xa5e24e864684d7 0x682159cb37033d 0x74494439d9392 0x1a7433a87cc8743)) (q (w 0x112c74d43ad8d3e 0x15fa1d7cbff0846 0x27c0d543f388ee 0x117c5738c1e8897) (w 0x18162948b9e8ae7 0x23143ba8ce702b9 0x2e4417b415d80fa 0x355447780108d8f)))))) (q (q (q (q (q (w 0x1af2371c24b0dca 0x1d0c73a46eb8a52 0x25ec2bd8d2c8ddf 0x240a378c363126e) (w 0x244a390c89d0f66 0x4092393cab71b2a 0x7c0ef41d983b2 0xaec1bf853d03bf)) (q (w 0xaac33f4749856e 0x35a233fc2670562 0x5840078009035e 0xbf436947978252) (w 0x30945e389430552 0x1e6e00f8ac51262 0x1f0e4d08c2f1251 0x1b0a3e9cab712b1))) (q (q (w 0x1fbe00f8093011a 0xa44116833f1d91 0x37417e88b50fde 0xc6c18b8ac505a6) (w 0x261446c89131f2a 0x2a3453887d3156e 0x2f1c1b18c1b1526 0x1b6c3d989128fdf)) (q (w 0xbf4365480393ca 0x22418d83171d52 0xaa41558803050e 0x2a345e38ac514e2) (w 0x7c48988d9130a 0x24c44a186d29007 0xa1c3774809803e 0x46c4f486c1158a)))) (q (q (q (w 0x5540128c368ddf 0x2fac11384ff00aa 0x7c2578d1313d2 0xfa62e683e89017) (w 0x3022413cc41187d 0x93c5bd483380da 0x21160d68566849f 0x118a426c1b10809)) (q (w 0x29b4207845b0186 0x30e36089c51836 0x149402a8c531371 0x13f41cf85770a3e) (w 0x116e00f84af0a0a 0x6f40e18f2d11a1 0x21447aa8d3a89fb 0x9ac75485388a0b))) (q (q (w 0x27d46c686db08f6 0x4ca28fc01f13ca 0x7c5414133904e 0x209e16386488a4b) (w 0x6662ad838b0331 0x1fec03e81430dc5 0x13ac6b948518f66 0x2db44bb48598016)) (q (w 0x91c5ad48d38a6a 0x2f144d04385870a 0x6843808753111a 0x26545e348e3915a) (w 0x1b6c1428faa9257 0x22b44f289ab16d2 0x24d64ca888d1252 0x258e0b5817d1255))))) (q (q (q (q (w 0x2db24b8c01d0da9 0x25c4d0498393c6 0x32dc04b8994930f 0x2db43dc89c50f86) (w 0x269e29a8d42932b 0x25dc25e89630a5e 0x26ae19589a0897b 0x27d24d9c7d10ba5)) (q (w 0x26524dcc32308ae 0x258c29789770a6a 0x2fc4bb499581ea 0x2a40ca81b69393) (w 0x3cd45648b5b174e 0x25dc7c18cc493a7 0x12f45868b970a6a 0x274c1a786b913af))) (q (q (w 0x139431082eb172e 0x258c25e873d05de 0x2654004800f19ba 0x275a310c01701ea) (w 0xbbc310823f168e 0x188625e80f5132a 0x1cf65468a7117b5 0x2b540538edd1095)) (q (w 0x1884063873d115a 0x3c00b8cdd05a6 0x265417789130012 0x274e75e80c68c43) (w 0x275e4568ded133d 0x2374506c1b1137d 0x5c06389d71b1a 0x244c5cb85350012)))) (q (q (q (w 0x3d40078d6705de 0x34aa46ec97712c6 0x1a2a4ebc4a51f06 0x188631082eb09ba) (w 0x2d0423a857f12ed 0x1b747bf4a1787b2 0x26843fb85fd06ea 0x6a432d888d175e)) (q (w 0x285c2c185650276 0x12f4494800f1b5a 0x149c25d84a50a6a 0x268250bc01712c6) (w 0x1742ad85ed0d4a 0x7ac0a683a3111a 0x27bc32d826303ca 0x2a4c5cd8b51146e))) (q (q (w 0x306c6018cf7192a 0x26647a38cd514a2 0x149c1df807d142e 0x236406a8017094a) (w 0x24a416f8963130a 0x28a600f80c7097a 0x2722516ca6911a5 0x14ba521c6930012)) (q (w 0x28b64f28963145a 0x180435286bf1341 0x14c433784070bda 0x28b42528a2919ee) (w 0x306c1b187ad1736 0x26647a38a5113d6 0x12f449482df12c6 0x160c7e24a29818e))))))) (q (q (q (q (q (q (w 0x13946d684a5142e 0x258c0078a291d26 0x285e25e892905be 0xefa514c5c51325) (w 0xffc51445278a4e 0xc74238858503c6 0x2d4453883c50cb6 0x46c6018a8d044e)) (q (w 0x3bc56488ad094a 0x5c38685931332 0x4e2514c4bd12c6 0x244c34989930b0a) (w 0x1c344cc84a51452 0x107409d84bd12c6 0xa82514c4bb002e 0x3b3c116833f1f72))) (q (q (w 0x266434983a11326 0x12f44b180170e1a 0xa8603e8a29080e 0x1eb44bb8f8311d9) (w 0x275c2388ab108ea 0x8b4767899307b2 0x244c16f892906c2 0x107409d8a290542)) (q (w 0x22b407a84bb080e 0x1c344cc80ef1592 0x12f44b1801700fa 0x5c03e85270a62) (w 0x20e458642a192c6 0x1b6c5cd8b510342 0x306c6018c971256 0x264c456858513ca)))) (q (q (q (w 0x156c082888c867f 0x266474984230ab2 0x741d0874b067e 0x22b425284bd0d26) (w 0xa8407789631592 0x46c15089e8820b 0x2b2445681051226 0x31ea082c0ef12c6)) (q (w 0x5c00480b90e1a 0xa860828963001e 0x2f241b181050dad 0x2d02150c0f50542) (w 0x5c63d870d082e 0x29c56a433f894a 0x16445c685588743 0x25c472184231d26))) (q (q (w 0x258c00780170012 0xcfc456441781ea 0x258c00b864f0742 0x244c08284bb01de) (w 0x264a077c2a1082e 0x4140638a17157a 0x340c16042a181de 0xb0608280c700fa)) (q (w 0x266419fcca5146d 0x3f843a543a1818e 0x1b641d08dad0542 0x24a408280c7001e) (w 0xa8616084bd01de 0x196a160c6931391 0x244c16f8a170efa 0x26646018b511486))))) (q (q (q (q (w 0x3bc4948105094a 0x34c447143a1897a 0x1d2c25183d90aca 0x36b45a0807d014e) (w 0x193c1d084230e1a 0x12ec08280ef0542 0x12f44b1800f002e 0x34c41b9898681df)) (q (w 0x24a44c288d9115a 0x294c4d04105803e 0xa864b180ef012e 0x22340a6894913dd) (w 0xb7c66a81050542 0x2a4c5388a431226 0x31c7a38c1b151a 0x266425e898511b2))) (q (q (w 0x24a44b180ef09ca 0x78c3464105803e 0x2b2405b8103066e 0x258c07784e5001e) (w 0x12f449482df020a 0x25c16a89a0820b 0x3bc25e81031252 0x42c16a414d92c6)) (q (w 0x53407b80ff10da 0x4144568929097a 0x3bc04b89a1132a 0x234c29740f792c6) (w 0x34c43fd87010f5a 0x3bc08288ad01ee 0x290c48940f792c6 0x258c58d40f781ee)))) (q (q (q (w 0x2e5c25e862101ee 0x2374077c0ef01ee 0x3dc4f38d6681ef 0x258c00780ef01ea) (w 0x3de7fc896306b6 0x24a207fc5851331 0x46c25e80f718ee 0x1a4c0274105915a)) (q (w 0x244bb81051226 0x3dc0d6892a820b 0x26fc3d8410b820a 0x25640d7884b12ee) (w 0x1d4c0858831111a 0x3dc49480ef13d6 0x2a5c06340f7820a 0x42e0d889eb1096))) (q (q (w 0x25dc2028a2115a5 0x42c56481b1035a 0x24aa085c11f01ee 0x240858dbf02c2) (w 0x27ac3a984088217 0xa860d78a0e829b 0x5340b08ac9018e 0x31c1538a2e86e7)) (q (w 0x6bc42583350732 0x20c418d888d03c6 0x1d0c4f587530206 0xdcc09489130d82) (w 0x239c7f3893086e7 0x212c4bb8ac51dd2 0x23644f58753035e 0x25a4085886d130a)))))) (q (q (q (q (q (w 0x7c1b9895901ee 0x29c507414d829a 0xe860f6814e86e7 0x53449481731635) (w 0x244c47e8c2487b3 0x241ec82d31dfe 0x24a4085800f002e 0x26dc3d9410b829a)) (q (w 0x5a4086414d872a 0x43600780170012 0x24a419282df1dd5 0x103c6218e08864b) (w 0x105e00f87c487b3 0x12251c01f0d91 0x7c3674005803e 0x149e00f86d0897b))) (q (q (w 0x1542307c01f0c1d 0x7c1d94551803e 0x188600f87688767 0x1daa346c01f1599) (w 0x7c36146c9803e 0x1b3e00f876e8d87 0x8e2368c01f1165 0x7c3e04239803e)) (q (w 0x1dae00f887e8ed3 0x3a123b7c01f1825 0x7c744477d803e 0x1f1600f8ec08f83) (w 0x3a7241cc01f1d51 0x7c2a5484b803e 0x57e00f815e8a97 0x3bca43fc01f1839)))) (q (q (q (w 0x7c04048b3803e 0x142e00f850a8103 0xb72469c01f17f5 0x7c82442dd803e) (w 0x238e00f904a91bb 0x233a389c01f0e25 0x7c70548cf803e 0x252600f8cd69263)) (q (w 0x122a16dc01f05b5 0x7c791448b803e 0x14e600f853892c7 0x3472132c01f04c9) (w 0x7c1b84971803e 0x31c7ca8c72803f 0x2bc3d543719226 0x26560cd8e54930f))) (q (q (w 0xe12311c6231771 0x3984596438583b6 0xe5c1a1828c9393 0x271439681a10687) (w 0x275e4f286c10db6 0x10940078aa51811 0x2da24f3c6930d22 0x10941df4a178292)) (q (w 0x2eac1df4a298026 0x1b1450380130b86 0x2be2128007015e 0x170e08d8aaf0ff5) (w 0x139a503c54d1645 0x12340014a2d8cce 0xe41a89131222 0xe001807d133d))))) (q (q (q (q (w 0xf1440a8ac11b19 0x1f400980030b3e 0x14d42528a29013a 0x1094299853109aa) (w 0xe05780c713ce 0x1f4001899f1211 0x228a001c9e71452 0x2b4001809d9a86)) (q (w 0x109429885351452 0x3c2998c09145a 0x1c544584003884a 0x1b1226ac8a310e6) (w 0xc0318425000e 0x1c56170831c8b3f 0xfd44588a631145 0x18042c7865b094a))) (q (q (w 0x22ac27385fd0b06 0x31c0098cd505be 0x26bc0348143015e 0x279c44c846f08ea) (w 0x5bc4398063084a 0xc0bf81791136 0x167a034c59f0d1e 0x2e245b4458f8d1e)) (q (w 0x1de42e18e5b1202 0x4c1fa81a9094a 0x50c05780c7001e 0x1a423983c5135e) (w 0x163c4f38063084a 0x2da22c7c00302fe 0x21ec480891706ea 0x163c80380c71cb6)))) (q (q (q (w 0x5fc0b78143015e 0x1a64f3800300d2 0x11cc03485bd09cd 0x109400180630b3e) (w 0xc74989bc8007 0x18e07980030396 0x1a32034c7a91341 0x98411c40af8d86)) (q (w 0x5be2078e090bd2 0x3b5a043c0870ae5 0x407c6e44375855e 0x163e2408d6e89cf) (w 0x30944f2865100c1 0x1d1a030c10f13da 0x1a722cfc3e70876 0x32745ee45bd999a))) (q (q (w 0x19460508f2e8bfb 0x391c1e78b0f0341 0x3eac440477988c6 0x1de63bc891b113e) (w 0xa8c10582230021 0x88e69889348417 0x127a209c4131275 0x1fe464285eb0b4e)) (q (w 0xdac1b286d30cfe 0x184240acc1b1736 0x169c2668d990d5a 0x1a3433e869b13da) (w 0x38436187690fb6 0x27ac4068a511cf2 0xe5a33ecc1b1736 0x1b0c36543979d72))))))))) (q (q (q (q (q (q (q (q (w 0x3a6c2118062926b 0x26be7b785c49277 0x40c08d81ab1139 0x26f40a1811c937b) (w 0x8b40f18989063a 0x17e24dec1c705be 0x171419b82a30c7a 0xe9c1d283b5135e)) (q (w 0x1a3c0e381cb137a 0x1ffa31ec8bd1172 0x2974544867106d6 0xe9c2fc86010b8e) (w 0x120c3ae47ff8396 0x22742278d61118a 0x22f43d58c770236 0x19c4411444f8b8e))) (q (q (w 0x95c1c38a890907 0x17142e3844f0ffe 0xe940e5863d0532 0xa6618a81c7117a) (w 0xa6412cccb904b1 0xa660e383a70396 0x71c14c86931205 0x177c2e242998d1e)) (q (w 0x8261258a5d0412 0x1c0a227c5351041 0x3340a0463d8a6a 0x28ac42f8b710a26) (w 0xc4c81b854f125e 0x1aec18686010cde 0x12bc08d863d11f6 0xee41d283b5026a)))) (q (q (q (w 0x1dd43dd838303ae 0x75c104822d1172 0xed41d283a70d26 0x29dc14c81cb038e) (w 0x392c0a1833d1746 0x95434782810156 0xa6434981d70412 0x71c1da83a5074e)) (q (w 0x1fea066c1db0396 0x297c0a0c5351306 0x1dd406681831516 0x392c0a1868f0156) (w 0x95414088b90772 0x1a4c0eb820903b6 0x71c1da83a5074e 0xc22066c2990396))) (q (q (w 0x1dd45a68bc3025a 0xb4c17683550156 0x82412a8281019a 0xed40e581d703b6) (w 0x22e40e383a7074a 0x368a066c2990d26 0xf944f884f9032e 0x8a4115811b09da)) (q (w 0x1dd409a85c70bae 0x3aec0fe80ab0b8a 0xedc1d281cb0502 0x7841dc868b1172) (w 0x78c27486348157 0xac44f58a270fca 0x17e452e86010f56 0x293405580c7027a))))) (q (q (q (q (w 0x8b4347868b095e 0xe9c1dc83a50396 0x1a4c0e388c90532 0x50c0a040ab819a) (w 0x1dd45458b4d153a 0xe9c1d480ab11d6 0x1a4c45c8299038e 0x3360a190068157)) (q (w 0x1dd434988b9169a 0xe9c1d4829911d6 0x2f7c4a0412d838e 0xe9c56385e30d52) (w 0x19c4545853b1806 0x2a2446481cb095e 0x2ac0e3812d0d1e 0x4b616d8c848157))) (q (q (w 0x171c31686451289 0x32142738273144e 0x8b43dd82551b0e 0x1e1c45c81ed038e) (w 0x202209ac0c70156 0x305c357867704c6 0x20343a881bb0a76 0x2a2c0d8885713d6)) (q (w 0x28e44f088eb1192 0x289c03e8ae1118a 0xea452e8a890e52 0x17e430080c703da) (w 0x31a09ec3a70396 0x1eac06381ed031e 0x8b445c8135027a 0xe9c12c80ab0f0e)))) (q (q (q (w 0x2a2a09ac1cb038e 0x2ac09a813d817e 0x50672e8820826b 0x1a4445c822d0e51) (w 0x31c0558787026a 0x11d432589448307 0x376c25386690b8e 0x23ac4648a8b081e)) (q (w 0x1dfc4ff83a70752 0x60c51c89e51836 0x1eec12a8d8704e6 0x96434888b9018e) (w 0x4d40e581c7074e 0x60e22880ab0f0e 0x1cac0c7c6db0e41 0x22e40f68a390522))) (q (q (w 0x1eaa0cbc451018e 0xe9c0e58a5d0516 0xd545b2831c83c3 0x19bc538866d05a6) (w 0x2a2429d8c17151a 0x1ca403e8ca503c2 0x2a2c0cb88eb1192 0x8b40c185f90c02)) (q (w 0x1a4445c81ed0752 0x72c0e383a704b2 0x31c0558787026a 0x2b8403e87288307) (w 0x4d434888b9045a 0x24bc06380ab0f0e 0x279209ac1c70306 0x2b8403e8691031e)))))) (q (q (q (q (q (w 0x4d40e3892f19d2 0x6840a18b4c8307 0x279436d8775031f 0x4d44978ce9032f) (w 0x328435141e1838e 0x147428d85e31516 0x3214112830b128a 0x1eec59781a10b0a)) (q (w 0xf7448c8ebb047e 0x300c36d81e11192 0xedc1168a8913ca 0x1e1c0c18ce90eea) (w 0x71c49782950156 0x147466d41e1826a 0x50c1c4830b06b6 0x1eec0d087b70b0a))) (q (q (w 0x1b6c19c8ebb14ca 0xf744f28a8d1232 0x33a43ba822d1192 0x24bc05587870306) (w 0x65c0f081c7026a 0x4d40e3892f19d2 0x24bc1d383a508e6 0xe944978c23038e)) (q (w 0xe7a0c1c1c7074e 0x69440d84ff09f6 0x1b6c1e78c79095e 0x24dc4f287a5180e) (w 0x60c0e387510376 0x65e46480ab0f0e 0x10f41f68785044d 0x40dc25383cf07ee)))) (q (q (q (w 0x56c48c8ebb0f76 0x1d440dd822d033a 0x2ac3c38135038e 0x6ee0c1808b0122) (w 0x2fac08d86911205 0x65c46481c70376 0x20ea0cbc1830122 0x217c6b784810362)) (q (w 0x301c1e781c714f6 0x2ac3c3818313ca 0x6ec05f89028377 0x65c44e81c70156) (w 0x65e0e38937038e 0x11544a280710bd9 0x14d40d3881708ea 0x2e6c81c894b153a))) (q (q (w 0x8b44f28c1b14d2 0x2a2c3dd87b7076a 0x4d4042883b1d76 0x71c0c181970eea) (w 0x1c453b8b4c80e3 0x71c0cb833d0a2a 0x2da41b58a8880e3 0x2a740c081430ab6)) (q (w 0x8b40e38197169a 0x1eda038c071117a 0x2d340a181670426 0x69e47588bd045a) (w 0x65c1d383a900e2 0xea40d34071838e 0x6020cbc1c7074e 0x6820c0ca9d0ab6))))) (q (q (q (q (w 0x1b6c0c741a78286 0x65c3ba807113ca 0x3c444f2418f838e 0x6ee2078197879e) (w 0x1c40c180ab0f0e 0x4d40e38ebb0f76 0x1dd209ac18f1192 0x120441d41e19466)) (q (w 0x5443db8d25035e 0x279436d877f03c2 0x60c1168135117a 0x232403880ab0f0e) (w 0x71c49b81c7031e 0x2ae1268f0a80e3 0x195a09acf791225 0xd8c5b141518b4e))) (q (q (w 0x82616f874483c3 0x15a4109c8390a71 0x263436d8a6904d6 0x2ba113c53b11c2) (w 0x10d402c84ab0a1a 0x172c758857d0afe 0x1b6c3d28a690342 0x3d6466242298a7a)) (q (w 0x9663e6869a8457 0x14d429d8c3f1259 0xe2c168861c84e7 0xb4629a8c8a8533) (w 0x11dc22f843715a5 0x406a16dc9e50efe 0xbf41ca4309859a 0x1f74569431385ca)))) (q (q (q (w 0xe7e36185388717 0x20e428f85090d19 0xed64f286db04d6 0xd941b38211057d) (w 0xede1ca8ac5062e 0x247a1dcc4651121 0x31a19fc975067e 0x191c36c4337866e)) (q (w 0x3a0406343ed854e 0x117e05480c6887b 0x10ba232c2c9018d 0x106a274c06b0a56) (w 0xed2251c4a30ee6 0x1eb45fe84ed9f4e 0x50c48644f993d6 0x8c0128a0089f7))) (q (q (w 0x16c02e830a8047 0x8fe11f80c68a27 0x31a1a8c351018d 0x1b94063451d9aaa) (w 0x153e2e388de8a57 0x27a2168c2d11b19 0x11d45a445e39372 0x18b629e8d8c8c3b)) (q (w 0x36344f686a7178d 0x18f67c980c68c6b 0x2282325c6e3018d 0x13ca263c899098e) (w 0x272c5388aad0b7a 0x370c4b88fcc8b7b 0x2544461859e8cd3 0x942f18d8d13ea))))))) (q (q (q (q (q (q (w 0x13cc5f589e900aa 0x253c27a89e5180e 0x1564f283f7180e 0x1544aa85e312e5) (w 0xf5c3af853880ab 0x27d460384e107ce 0x22821ebc9e51b1a 0x13ce454889f18f2)) (q (w 0x11ec62b87890d19 0x2ab45368c530a8a 0x2a3460d8d8d13ea 0x15472383228b3f) (w 0x14e42b886c280ab 0x68402e81968647 0x11ec6fc84b30116 0x284c5568a6d18a6))) (q (q (w 0x306c6c689f50232 0xf3c1fb86c1151a 0x178e6ba80c68967 0x257a33bc1b310f5) (w 0x50c6e8468b93aa 0x21444db8ebc8d47 0x248445d84b28dc7 0x12ca372c91b1e7e)) (q (w 0x3e42808993130a 0x1c0e546872309fa 0x247479f86791259 0x405c47086688e43) (w 0x140433c472b8a02 0xe9c03885fe8e8b 0x100c4564751802e 0x1dce08d8f5a8ebf)))) (q (q (q (w 0x1e1e4e780d71161 0x149a372c6e51135 0x3c7446e81130232 0x15c23c4c3d71016) (w 0x56c4f287890f4a 0x259457a8991124a 0x31e4780457191a2 0x75616181d48f6f)) (q (w 0xb0e4aa87a91325 0x25a22b8c5711151 0x11343ddc8d90cd2 0x122624489f48f9b) (w 0x2b123eecedd1079 0xf1c48347ff916a 0x6f414848099222 0x346c1ee481b837e))) (q (q (w 0x24244808e830f12 0x2d4406289e50f4a 0x1a2a3c4c4af1806 0x1e2408d87fb1016) (w 0x1b6c5a8833b018a 0x1e2625789e51806 0x94a405cac119c5 0x1fec8214253895e)) (q (w 0x2404389887a9047 0x1ba448588b71212 0x20ee4ca8beb0236 0x1352428cc21121d) (w 0x242c2cf48579ea6 0x3acc0fa485f920a 0x237619588b0917b 0x39e246fccaf1169))))) (q (q (q (q (w 0x5643c248fb86d6 0x21ec3898906928b 0x1c4e48588b71202 0x115656984550a45) (w 0x20ea291c7131211 0x75c16747138d26 0x10646c7855f0d12 0x2ba2afc613160e)) (q (w 0x296c4f485090122 0x2b142b482a7076a 0x3a0c7d389211176 0x29a4345815b02aa) (w 0x2be4f286db04d6 0x113c64c8b9f0b39 0x113e30981331d2a 0x248448085690769))) (q (q (w 0x1a264f28a691f4e 0x1f6c2ca83d91301 0x25c616f83b69077 0x1144057844f1045) (w 0x279436d8c0315d6 0x962057c7130d26 0x2b142b4825986f6 0x22ec1ca8671195e)) (q (w 0x29a4345815b1dfa 0x1ff436089c513ca 0x89c48b444f93d6 0x6845f584550a76) (w 0x25ea113c9e50db6 0x260e48f8713985e 0x1694057844f044e 0x27146018aeb0c52)))) (q (q (q (w 0x31da057c6930d82 0x2bc48e89070dd2 0xa42bb40af8d26 0x322420782fb082e) (w 0x180430f89271246 0x11443238ec32036 0x142436442279242 0x19e4227cbc71496)) (q (w 0xaac23a82270cc6 0x15a44e3838b054e 0x1a2c0aa89211f4e 0x66c8058bf31466) (w 0x29a43bf86db08a2 0x31c04a881b13ca 0x556360872d015e 0x174c339836517cd))) (q (q (w 0x1b0c3e886c9116a 0x89e15580270a4e 0x12f420d8029101d 0xa441a28ebf0ece) (w 0xaa411389ef068b 0xd0c0ab81530556 0x15a416d900b17e6 0x5544b0895f123a)) (q (w 0x2bc06380951036 0x1dfc53489c50e5a 0x27943608b510db6 0x114431485a51806) (w 0x556344891e815f 0x1a3420789ad0d85 0x1b6c135890b1222 0x20e441d438b93ca)))))) (q (q (q (q (q (w 0x14dc2b4838b09f2 0x18ac5348fa708aa 0x6840488beb04d6 0x1a3a1c5c9e50db6) (w 0x20c443d40af815e 0x1b044e280748837 0x84411b82dc88ab 0x47467d811706ce)) (q (w 0x2ff41ee8709158a 0x246c59e8957120a 0x1d0c0cd89511186 0x16943c442378d82) (w 0x2be05786930a6f 0x246c30fcc2f12b9 0x1a265ce892c8cc7 0x11d45568f0708d5))) (q (q (w 0x2e646e88705080e 0x1d9e257815b1466 0x46c3ab8f3f0b79 0x3be23c4c90100ea) (w 0x1f46560850105be 0xf5241dcdeb08e1 0x12f41ca8ee906ce 0x20d43dc807f138a)) (q (w 0x20ec23a849b0f6a 0x44c08c876700fa 0x3d6c484890b116e 0x56c0cd87d10ee6) (w 0x126c7be43d5895e 0xb1c80d476797ee 0x2be057868e8ee7 0x1f4648f8f3f202d)))) (q (q (q (w 0x171c52089cd0d31 0x19c43238643054e 0x29045e786988c87 0x206440989c51396) (w 0xdac32186010d56 0xfbc1d646438ce2 0x257c6438f2b0f6a 0xe641b383ef918e)) (q (w 0x29a43a987fd072a 0x16945ed8741153e 0x1a4c48382df0c52 0x2be34780af123a) (w 0x30946a082d70e91 0x11fc5628155178e 0x240448f89290a12 0x248445d8cd31236))) (q (q (w 0x204e41c86ca8c8f 0x13e627c850d0a3d 0x244c46c8985064a 0x84a192c0f9015e) (w 0xaf41ce81d900fe 0x397c28681b3107a 0x1c242018eeb10c2 0x230c48282df0412)) (q (w 0x56c192895912a2 0x1fe05786930c8e 0x2b1404582bb05b9 0x3bac1b3811707ba) (w 0x25bc4bb82df0e12 0x1fc4a789091196 0x1a4c057864702b6 0x3564376831e80ff))))) (q (q (q (q (w 0x2b143d489c5057a 0x25344b4895f0d82 0x28f203fc0af00fe 0x100c48f41d9857a) (w 0x1fc22885368413 0x3cfc104407f8d26 0x25a4222895e8427 0x2ff203fc0af00fe)) (q (w 0x1fc34740af89f2 0x84e109892880ff 0xb764848ac10805 0xd1218fc0b5130d) (w 0x1dfc0ab8153044e 0x1cb440d89e913ca 0x402c15482ab0d82 0x15fa113c56905b6))) (q (q (w 0x24c2192c4770a92 0x135c23043458a16 0x106479d813b082a 0x153467044158aae) (w 0x11de496887d15f2 0x1eb44ae898d044d 0x1524306422793d6 0x19c46578ce10d56)) (q (w 0xaac154822706d6 0x1cb44e2881b0686 0x89e4f5880d0d82 0x257442588df1879) (w 0x25404789511186 0x338419486aa89f3 0x25ec1b58671195e 0xd0c11382ab0552)))) (q (q (q (w 0x1cb44e284f91036 0x89e4f5880d0d82 0x258a194c1a9187d 0x3a7c6e2850d0572) (w 0x22ec4908689158a 0x1df43e744f9925a 0x13e448d450b8ba6 0x3fb452744f9923e)) (q (w 0x13e428fc5570c26 0x1fa27cc07f106e 0x12f438f451f8a3e 0x2c9c0fa423b8476) (w 0x2f0a0fac71b1d7e 0x17ca29bc91705be 0x13e41b586931582 0x9743be81f48c1b))) (q (q (w 0x165c10b83f1037e 0x2f9c52985f31646 0xdac338860d05be 0x147c56285a50a6e) (w 0x14de2f0869309f2 0x33fc59c819d05a9 0x147c0cd8537111e 0x257229bc69309f2)) (q (w 0x13e429b860d8656 0x2b1c13245378a3e 0x9963aa84cd07e2 0xe4c2f98b2317ce) (w 0xdac33882df185e 0x21044bd8909010a 0x89a1c9c96f129e 0x89e8058c0316a2)))))))) (q (q (q (q (q (q (w 0x147c1c985370fba 0x1fc28a85a509f2 0xe4e34986290bc2 0x30fc1658eab1245) (w 0x184c17a83fb0352 0xde412c42cb9232 0x1a245e387fd0a1a 0x24b433888bb13d6)) (q (w 0x143410b850a84b3 0x19c42f98b2317ce 0x96612c8ac4842f 0x1694480891f0596) (w 0xe4c349862900fe 0x23cc2da861a8597 0x31c1648e951aba 0x50c38489052016))) (q (q (w 0x1af426b83630a5e 0x6a409d8b8b187e 0x6042ab861307f6 0xf2c22e42f58336) (w 0x12f43be809108f6 0x101c32d85870f7a 0x14d42978531094a 0x11ec3b743cb8bc2)) (q (w 0x1f542bf84cf04c2 0xc941e58a910d5a 0x1fd45638a69068e 0x55c0a989f915ce) (w 0x1d4c3aa875b0286 0xb7c2f08a41072e 0x140458c426186d6 0x245c61787571396)))) (q (q (q (w 0x1d4c54f8bda872f 0x39aa1e5c2df0732 0x1ff42b483ad0366 0x33ec3a08a9f14d2) (w 0xd9c1b282bf0422 0x238406086290b4a 0x11760a48891131a 0x84412e84bd03e9)) (q (w 0xc5c7248347004e 0xe543a98a9f13f2 0x16940ab815308ba 0x263447082df0bc2) (w 0x303c045823a83eb 0x1cec36d8a7f0342 0xafc1088cfb0e82 0xd9c1b28111022e))) (q (q (w 0xf2c0fa87091dd6 0x18a42f088e1131a 0x1f02060c2df0182 0x45c28685970a4e) (w 0x2c8c0ab8153037e 0x294c16a85f317ce 0x3041b586711672 0x1454113839705be)) (q (w 0xe4c16582f50bc2 0x169403f86290d26 0x14342a487468183 0x2c8c0ab811716ba) (w 0x2ce416a87f50be6 0x25743a982df06d6 0x230c3318905027e 0xb2c17a80c112a2))))) (q (q (q (q (w 0x30603f86930726 0x2f9c591814904c9 0x19c459c8c2f0be6 0x25bc4bd890906d6) (w 0xe4c16582f50182 0x30603f85150d26 0x24a448d80f9123d 0x161c09c41538182)) (q (w 0x1eac00d86d10f7e 0x25c2ad8d85094a 0x17840cd81431a62 0x244c77680f711b2) (w 0x3e42d2807f026a 0x3de0a980c10d26 0x30407b844512b1 0x9841b5821681ef))) (q (q (w 0x23644c289131342 0x26341b288bc826b 0x30bc5e382df11c2 0x1d0c15b82bb1a7a) (w 0x27ac3608ac50ea6 0x16943498135156e 0x3dc0a980c100fe 0x3de0a980f70c1a)) (q (w 0xd9c1b282bb1179 0xb7c55b8395158a 0x1d0c3498909026b 0x25bc4f586c10ea6) (w 0x54c07b89771196 0xa42060c5a50182 0x1a3a07bc1f700b6 0x11d435140c18182)))) (q (q (q (w 0x30ea09cc7f100fa 0x46c2de81210e0a 0x54e2118f3f1202 0x7d621981a91275) (w 0x159416f81431dd9 0x32dc1b58af9122e 0x85c0c081a8842f 0x66c5f480630a6a)) (q (w 0x14c20d4c4230b82 0x14d449d80630272 0x1d9c0fa82170a02 0x1a4c0cd81530352) (w 0x30403f84230b82 0x25ec08d82d48273 0x247c49b890903ea 0x30421185c10272))) (q (q (w 0x16f209cc69300fe 0x2adc40141538236 0x18c5f480c70353 0x221210bc423134e) (w 0x46c7e582d5150e 0x2adc0638be900c6 0x247c4bb890905be 0x108c3498139042e)) (q (w 0x1fe347807f0182 0x90a060c6130621 0x1f41ce41398236 0x24a423f8ad2842f) (w 0x247a113c91b123e 0x96448f423b96da 0x23844c6897084b3 0xddc6644261922e)))))) (q (q (q (q (q (w 0x16645f842658a96 0x99c3b742cb8b2e 0x46c63b42d58a8a 0x1b24284893085eb) (w 0x20e21c9c3250ad2 0x1a347d58bd70116 0x19d437f408b8aa2 0xe544f68b2b04c6)) (q (w 0x247c79f89f5158a 0xb421cbc5a51176 0x2c6448b439d8a02 0x2a342808153073a) (w 0x24221e5c9eb0ffa 0x1a4c1cb83cb05ea 0xbd631486c1138a 0x14040a982dd1225))) (q (q (w 0xb7c5ed4153951a 0x84c0a9890905bb 0xbd45468a710d26 0x101c3298fba82a7) (w 0x8cc23083f50286 0x54c34742f5894a 0x68e08b81a282a7 0x23621cbc4fb17d5)) (q (w 0xe5a145c1bd0516 0x1c4406343cb8a02 0x206c42588b488bb 0x247a1a1c1a10686) (w 0x118648e891b17a6 0x39e223dc62f12bd 0x222a267d00b1cbe 0x259c4ba88d50452)))) (q (q (q (w 0x257c72c8fce8453 0x2fc0038ce489f3 0x133c06384f909f7 0xce419d81130452) (w 0x8403e8995151a 0x118436d8d931cca 0x148c0a989e50f4a 0x6c36187da8453)) (q (w 0x9ac05f83d9135a 0x24043408fa7081e 0x22ec48d891f124e 0x1b6c4f587ad123a) (w 0x1e4464343d993ca 0x279436d819b00aa 0xf9c062839e80ab 0xf7427084af0112))) (q (q (w 0x2a3419c89e5180e 0x2532062c9f51b1a 0x31446389650966 0xc3419640c5818e) (w 0x80c2d5800b05d2 0x2fc0038257018a 0x14046c685351932 0x40c54683390676)) (q (w 0x4cc02a81130232 0x25d202ac1530e96 0x15434580c589f2 0x1d2c09989e50f4a) (w 0x3a0c1c5405582a6 0x1544838909120a 0x1e945da822907b2 0x1d2c09989e51806))))) (q (q (q (q (w 0x15631486a102a6 0x3cfc04284810ae5 0x2fc1028651106e 0x8a648d891f1202) (w 0xb2455c8a0b1cbd 0x1de403e8711054e 0x66c4f286db0efe 0x184c2fc840702a6)) (q (w 0xb260a9874b0a8e 0x12840b58d7b031d 0x15843b88097058e 0x2e2c61f83bd09ae) (w 0x155c164855b0182 0x184c0558d8316f6 0x5ae0a9874b0a8e 0x2da2164c369142d))) (q (q (w 0x135c1b180970286 0x156c0608b8b0d7a 0x8a40b582c910f6 0x2dec2fc822d080e) (w 0x54c3a586130a8e 0x1b9449240c180aa 0x19f20b5c19b123e 0x27bc2b4881503de)) (q (w 0x221c15482ab0466 0xb6c40d89d71116 0x254587814902ae 0x1eb40a9819b2016) (w 0x1b0439689eb0ffa 0x255c69784ce82af 0x55c69942298336 0x12ca0abc2292016)))) (q (q (w 0x2c3c0a488870a02 0x1f427d42298336 0x1b6c27e82290342 0x8a6546872313ca) (w 0x1d4c1148e5f0729 0x16ca114c15313d6 0xf3c3c18fab1dce 0x23d44b9894f110a)) (w 0x18a40ab80c70452 0x2a3439189e50db6 0x55e0a980c102d6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14698537099),(2,1805962143481282566),(5,98967590600839),(8,810744151738220686),(10,98967590600851),(12,657604719695413264),(14,1080966727188471920),(15,34458186293663515101356054),(17,517972787932028935),(25,113812004331655),(26,14161666199),(29,70730204160225930347069582),(33,206725098397800),(34,45084674809887),(35,3793263735438554786575352534868118),(37,128102769434758),(39,1080990366688133217),(40,1441290985154633777),(41,567608602161276519391595796364699631829009),(42,626470505702742460429635076127),(43,29058523153),(47,15704891488),(48,63227824627737),(49,8670960626971927199878),(52,9298239945236414136399),(55,3579082731499056414794),(56,94018043199622),(57,581890458266250536891381235826),(58,175938840961259),(59,1139543212312363181),(63,129208119935007),(64,2170458015767001613509831155744785),(67,29319698112943136233086993),(69,26125724549620599430976888766048261725724384444447),(75,1139531116342124698),(77,1058442681200550027),(78,10603954206),(85,1062978719373975691),(87,247617327665864947962296418335),(93,8523238029752802369582),(95,126456119214177),(96,626470506329931758935759831071),(97,481935193209880593),(98,104580717454789895864975386),(99,1425454),(100,9335137998012866232477),(101,71032915284523648158122098),(102,10402324511),(107,563012082338594875),(108,3948067134974747598862),(117,1058466322848080019),(118,103366643605651),(119,1080984320984899696),(120,65893393987035604224016527),(121,120960977551507),(123,50184320121860138040179832348880232454),(124,7584096335),(125,76473450479735695975235728),(126,9298140897934140399704),(127,8855491060922825105507),(128,4381525416582241217224683948228744),(130,1080984317696565360),(132,581900129672843494267743715462),(133,131952066846832),(134,1139513522344140947),(142,517946396431958042),(144,8080583716078418067478),(150,20605366676720917908702815054700265506),(151,131951998918686),(153,9335137998015014060238),(154,6491138630753678208936946533064738),(155,76473450479729096623521907),(156,3959873567),(157,116561924391106),(158,1035928529408180358),(159,1135020363647705166),(160,539789010622461610340595228698),(162,8892371099300633370793),(163,1058448728514551943),(166,32989040074766),(167,170427993604121),(168,111829918476949987696984103),(169,15503671327),(170,460568704096617165563743166487),(171,5132046379089350893744479837536287),(174,62266837758503016538882063),(175,222846737750257574251306500102),(177,7158106903557298151558),(181,8486430117691931443231),(183,60149737269758787654810196241998233606),(192,1139531115335729310),(193,770195809891303502),(196,86446867058562759610523679),(197,563012082338488349),(198,7342541796896791240926692544692264),(199,986382336437338246),(203,56630151036942),(204,9335038889131766866060),(207,157232243359766),(208,157232243359758),(209,1288059732078215175),(210,104584702257691367454269459),(211,157240564899854),(212,131953609531423),(218,13651725641505651310642),(221,481941791085027342),(226,71032730817071915745009831),(227,873792345753075846),(228,873796743799586950),(229,124804368777350),(230,14905419600110310195234),(231,873791246241448070),(232,873793445264703622),(233,873797843311214726),(234,8892366574258851537069),(236,27649777681),(238,70730646882077102843486305),(239,279804675603069035504919257122),(240,851212768387612698),(249,10846928735012546469894),(250,76473450479735146152526018),(251,10847144912192706764806),(255,114363102060679),(258,100617059360865),(260,102262165405754),(261,3772981326741708165829318463864974),(262,100067303481398),(265,16107651130),(266,68727195140188),(267,78618302865434),(268,1950154857059180566),(269,8634008573885799587975),(270,9298212941231439978587),(271,1085496718316134573),(272,8634112174264918368306),(273,8855274911783164182575),(274,4612203994514123972650),(275,1080977172749582394),(277,6862873406341498241082),(283,4746623651378162023670695477231647),(284,17531121683048928624328710),(285,193526529491002),(286,10994736881380184383498),(287,102815948431406),(288,7583793169),(289,32439284260886),(290,433321934195562145398305284122),(295,9335137998015013806219),(296,76473450479738993033724076),(297,563013181447299101),(298,1053937981860438154),(299,1053944578930204810),(300,9297996745909740552250),(301,8560329705973458714759),(303,188021186420761),(304,53175408002350557433918336049447550992),(306,2292159902540378378306198247325725),(308,2211005499581924213504224828604426),(309,1288079526508879883),(312,4169432588351825379375),(313,596758130190459652250454941754),(315,563013182588461147),(316,10201497660),(317,1135037413930401981),(318,113813010571345),(319,1085494515534741673),(325,1360219032015683619),(331,8892393609601316421777),(332,9335137978771412787357),(333,792729753094307879),(335,792729752825872427),(336,131952066928687),(338,995415927595483293),(342,986391134476591218),(345,32987429421078),(351,2271877479334687806636249575604240),(352,131953677353072),(353,8855473096551423549528),(356,32438411845661),(357,1657386792058101839),(360,16979337304),(362,2535578531972398459317551496757297),(365,53331616178190),(366,1396179110363324447),(370,11289668611578937106450),(371,11289920815357093109778),(372,1139531664017686696),(374,102816485367922),(376,467997858884264306003884032134),(377,102816350888050),(378,60152698801175357777346493382708912175),(379,819754100241612915),(380,8486434621845811880075),(383,111834936455230239596232720),(384,9335137998013403193519),(386,102816753819818),(387,13651108587333000847410),(388,1085494517749325969),(389,58830449360938),(390,139102986379445),(391,103371201177208933120147526),(392,1139540462862499955),(393,11807294340549549907986),(399,8855369496720516964464),(400,596758434119240261596547211430),(401,3858174576816157536475397603896128374485172230),(402,1585335794821357645),(403,76473413581726355199197299),(404,76473450479735145682714805),(405,1024059),(407,1085495068377850032),(408,1135026963334512688),(410,21475221521),(411,8633913987295756763182),(412,3449203),(413,203424281813093),(415,8633913948806540812302),(417,53175245827228865514298211171722969094),(418,1010265462141132823406800633881),(420,1058470171138973835),(424,8892172917275247042606),(427,123626537570152994705276962),(438,76171219020333935068840108),(440,8855473083362115977238),(441,1080977720693874735),(442,1360130521329647633),(447,2515266397298923014271456770277404),(450,8670811987840976789619),(451,139104395567159),(453,4036905870613471949751035449061293005008527386),(454,1819509228529115170),(455,226515570262041),(457,15054128499942016950351),(459,986341650613919766),(461,1035928530213453854),(462,2072673),(464,1396172513025056793),(465,29922832695026112912244742),(470,7626470771035750198224399838314530),(471,76171182131347190535807111),(473,1805998431794724936),(474,16617317566371968862434698710594347031),(475,53175407655702561056362779533994377232),(476,138548935024668),(479,8080606260471344087182),(480,131953543487632),(481,98968060395688),(483,4612203991214515150879),(485,120403033055254),(490,72845418403546283737833503),(491,34760380900124920679956558),(494,50031738740750),(496,8892371099300566261929),(497,8486439136441897910466),(498,76473413581726354863652979),(500,13873563895874768879689),(501,76472638683373868250513522),(502,1062963870932803631),(503,7627057586651385411711178084065324),(505,1585320401323024461),(506,9335038905077705801922),(507,56630755057686),(509,1085497268072161425),(510,76473450479735146823565427),(512,100953940049995798590119950),(513,7584096344),(514,131955220938833),(516,1441283832623792187),(520,76473450457213299792085186),(521,13355924648407215857675),(522,626470506329990310133056618611),(523,264949393471234821048244518918),(524,1139543212648005808),(525,1441251946786152502),(527,15436529779),(533,981897982156300426),(534,1053955576194228362),(535,1053962173263995018),(536,8634058122827817435232),(537,76473450479735146286801090),(542,1085460979356147758),(544,113813212414094),(546,925793),(547,579418808948415062281202778248),(548,8043618185734217187342),(549,716157013214765191),(550,7584145505),(551,309515236545904646906911719458),(554,16980517099),(557,471006293420127573605149637940037407621126),(558,8892393593657189580846),(559,113809185431598),(560,856725237389638865962567942175),(561,1504245711217672206),(562,132503030603822),(564,9335137998562622144688),(566,932356183070220359),(571,9297996768449930207290),(573,8634058124470977789978),(577,8389550184),(580,62128917250121),(581,37782621648665600984367121),(583,1288116361289457690),(586,1712225),(590,1085484072456175761),(591,13873626950668336824372),(593,262470491963684835303855570950),(595,481941791085035599),(596,63228496027733),(598,563013182924087356),(600,8634058125027579355278),(603,12470512453668838203410),(604,120410819158130),(606,1823976541990764550),(607,1085484072456282306),(608,70730241049186286936604787),(609,121510599155912),(611,981884784929341470),(617,810744701695393960),(618,1134993977985597470),(620,1777869),(621,1540294300586934294),(623,193529482362960),(626,1058466323049865370),(627,517972787999858726),(628,1053958324973297819),(629,842273747646120104),(630,58488060295684537173479764579749978135),(631,1085481323139809415),(632,188022394601542),(633,69521278336085707285266462),(634,188022394503190),(635,188021991850006),(638,196828017057827),(642,76169927396925120759734351),(647,436893147474370577),(649,58830448975883),(652,72845455409661261185933454),(654,842268248410013742),(656,1558308699163549722),(658,247613398214215838445227622410),(659,1841990940500246534),(661,1058448728111824942),(668,14315123814493904920648),(671,8634062628076712738963),(675,76473450479738993033724019),(677,15052993577442286829597),(679,911196413060111146336152584222),(680,307039356319764441765379637276),(681,9335070435223637811314),(682,8892393593657189851303),(683,1139543211574403187),(684,9298240006267967611082),(686,1139527816330846322),(687,5132046387855723342474367261188211),(688,98967590625448),(691,12987642848257789526113),(692,193520556695625),(693,9335137995264959815880),(694,43433863667734),(695,2332724721747644911244232848785414),(696,38884584370715707175360841824808476750),(698,579425459663898580503449682054),(699,409871001766641678),(701,58639839069350577887559794),(702,193520556802136),(703,193520556802128),(704,106394770266998495654314081),(708,194621209362531),(709,194621209395299),(710,129208120270962),(711,6510206993),(712,1859767),(713,15705333875),(718,124806650757288),(719,309519467896989799045954920518),(720,5906251798),(721,131953878057007),(725,1085468127255675049),(728,1139531115805499549),(733,581894387828566615445524963443),(734,1896078670947606550),(737,369333656042594330),(741,12765561280205473407007),(744,9298240006267967348906),(745,13282160193960348811304),(748,1085481323140030609),(749,6936818041063652671602),(750,128108541313192),(751,131957033337000),(753,1058470170803527726),(754,1139543212648169641),(760,16106913839),(766,8892366585805401571526),(770,9335115471219240378523),(775,61147003104703472173903114312220278856),(776,13429788193594314162220),(778,1693492008557969524),(779,1085496717980688557),(780,9335137998013873062076),(781,1139539913509036205),(782,132506989559889),(783,1441290433048723515),(784,1824012830304206920),(785,66195625441946408410243206),(786,70730646661362233630933022),(787,71031291804385585078034547),(789,1630431714076123171),(790,53332421574685),(792,483357),(794,8389402712),(797,12987642854854053462032),(798,1441258545937203246),(801,8892267460977691918395),(805,1058448727105191982),(806,8080516178031825715357),(807,954878033860771985),(808,1085463728604979335),(814,16443531378),(815,1103502317779632242),(816,9298240006267967332527),(817,1441290433049608270),(818,134704335839346),(819,15235440754),(820,34760307099634528222986271),(821,14161436786),(822,1099002567986659442),(827,819739254552182812),(828,68725987041368),(829,4169428075405744930830),(831,37480722140563735369343010),(832,8634112156672665083962),(833,139104664068210),(834,134704470073458),(836,1135009368396988474),(837,981886979790856219),(838,1747451636638908488),(839,1892466),(840,1499250),(842,8634062628074497925234),(857,842273747041992818),(858,70730204160229230425260170),(864,432),(865,1751918947952836614),(866,1035941727305842822),(867,9335043393282626437235),(868,1837523629186318408),(869,14315123789751604543522),(870,2312442301262406305528384630046738),(871,2332739578539458082276755523616802),(873,15089887040847405711394),(874,8633918497494601515146),(875,131953073455164),(876,131951059410991),(877,3514655),(878,3547451),(879,37782916774058281973399612),(880,70729023460508926341406892),(881,1058448728513765407),(883,1842040973782482978),(884,981884780364947479),(885,9335115471219240435867),(887,3691372575),(888,76169226506208815098888253),(889,72844680538322124993282214),(890,132503030833198),(891,1085466478256726191),(892,9664602208),(893,76473450479738993235148974),(894,12282019937),(895,277330306866190676790396420130),(896,3383583),(897,8855473046523308793887),(899,193522435891229),(900,517946946456313882),(901,1288072926217846801),(902,8670956116774357254286),(903,563012083009732650),(904,8892393593657189851278),(905,175938772664379),(906,11437499269896189689875),(907,8670987648569691291822),(908,3186983),(910,3186987),(912,1135026965347835962),(913,3449191),(914,114363102093451),(915,1080963976328003631),(916,463901001343385614),(917,106394769803069456227459103),(918,3547439),(919,58639839069354977142194310),(920,3186995),(923,3350835),(924,936862535503962271),(926,3691397151),(929,3547447),(930,8389402715),(931,2028471242300489109506482273075206),(932,168798831366707088053488701717602577555490),(933,15436898419),(934,1711436585595797564),(935,2515266397298923009767857142906908),(936,1058470170333364358),(940,2621617),(942,62129386946577),(943,1080950778497794078),(944,1612350795918622790),(945,1612345298024800329),(946,3285329),(948,255045873156951779398740230154),(949,31738103172507353634668578),(950,2908499),(952,1085497268005109960),(953,1085494517749375145),(954,711649014735487006),(955,8855364996965891448886),(957,9335115471769533120691),(958,14942425704640249831496),(959,3514703),(960,7158160955549053804682),(962,247615513981974117185715519494),(963,76170370127768645412544542),(964,626470506329841684744189198367),(965,8671010148973494280327),(966,1139510767188885529),(967,1139543212312625357),(969,4612167953620597448730),(970,1058448728716075162),(971,7600882812768327278739),(972,5132029044302060292531397067882630),(973,2028481148238765635688335702958102),(974,1058442130840871051),(975,503678055741790088286143465109240276279323),(976,76473450416684750496833712),(977,100066027593782),(978,3514715),(980,62128917250127),(981,1080944184179867760),(984,53332220174353),(985,157233854013454),(986,23623114832),(987,539785382701146987553343807567),(989,594277109557407124335155150879),(992,15053106169082507141192),(993,1441290435331309680),(994,14942074387581001416719),(995,842273747042099354),(996,986403780672577675),(998,594277109557366591938508816415),(1000,1585369331805151290),(1001,131955220398127),(1003,1711436585595928635),(1004,78618302996522),(1006,113259361976367),(1008,33067857343278268256500813882572209388418291269666),(1009,15705358563),(1011,2621629),(1012,563012083009781840),(1013,14831853648),(1014,170436315242534),(1015,1080990368232030255),(1016,581898014790542441863391010931),(1017,1139513521471742109),(1021,157233854013466),(1023,1747451634491187234),(1024,119860794843279),(1025,1080963973643624479),(1027,819742553087066140),(1028,579421831557904821953730363423),(1029,131955221250102),(1031,12322780866295170981919),(1032,120402764980251),(1033,2028377149487147582856308617043978),(1035,1585329197751697487),(1037,166029410197518),(1038,76171219020333936612565192),(1039,1139540462795399282),(1040,63228093358106),(1041,7018421895296153359916521843056666),(1042,12684369951),(1043,1085495067505189033),(1048,21475319837),(1049,8080444104493258334323),(1052,14351814606019314769930),(1053,62871780211568413611016218),(1058,106394770212929461669724257),(1061,14351832620417824284678),(1062,1080977170938142801),(1064,1035927977437364278),(1067,76171182000705413717958686),(1068,76471457997162163891142791),(1071,4178627026309682143257812317814838),(1079,1139543211641364653),(1083,481935743771099215),(1084,102264782684218),(1087,63140865388219903370051416335550390344),(1095,7600878292668978028559),(1098,8633923006042299809964),(1099,53332488454169),(1107,8892141388778314014750),(1111,86867324829726),(1113,1825612476385536330874805383479311),(1114,14315123789751940145186),(1116,819735405792378934),(1118,51509653890049695051188111275354030114),(1120,562982392235900954),(1122,927821796849270862),(1124,981864992377716826),(1126,29058629680),(1127,15975393810079520383005),(1129,2515296122368783587787465577086982),(1131,1035948324778795213),(1133,13429788193594314203180),(1134,138549068783646),(1137,15053052125886106181711),(1138,100059182383134),(1139,21475319861),(1140,14905419600110645796898),(1141,986403780672577695),(1142,193520556769360),(1143,102816485294234),(1144,916146359718113031114648567858),(1145,819754099772031030),(1146,1053968764360220768),(1147,1139531114798727325),(1148,1049465718582927530),(1149,563008781253206042),(1150,1080963976328511511),(1151,1139543211641512051),(1158,986372987299758102),(1162,12618090917005437296662),(1173,131953878859888),(1178,247603725516224686323537100806),(1181,1058466873409667279),(1182,76167713706561583562055768),(1185,385065),(1186,2028466290540331967985382945153030),(1187,103371201042077303523967031),(1188,143617366974359995321851920390),(1193,927840490828922958),(1197,134702188298408),(1201,309515236545922659105659748386),(1205,936862531476611143),(1212,1139540460714754163),(1215,1035926881885814886),(1217,175938773401696),(1220,311),(1221,788217356300238993),(1223,916146359274931756155043266610),(1226,981886983817388059),(1229,842266599142613106),(1231,3691241486),(1233,131951999713310),(1234,932356186829086879),(1235,1810529),(1236,1040428282691068039),(1237,138554572144699),(1238,50032745373715),(1240,1612416773058781282),(1241,15053047625036465766440),(1242,3383655),(1245,126451421356128),(1247,131951596798041),(1248,9298244509318241714379),(1249,68727195058267),(1250,3547457),(1251,3547184),(1252,8633913992795529773191),(1255,1135026963468754974),(1256,8043708243432174264408),(1257,175937632559150),(1259,265738769448296462),(1260,3088737),(1261,63778184691792),(1262,1085496714558021798),(1263,13577839528293375270929),(1265,2892063),(1266,428),(1268,2080555022),(1269,413),(1270,950360),(1271,11142315338119445266446),(1272,9335151511563212128460),(1273,1080977170467922012),(1274,6510280784),(1275,8892380109248801398926),(1276,3383611),(1277,932345739924955275),(1278,594245071879327059109264850984),(1279,3481959),(1280,517972787932479526),(1281,10133889074),(1282,26391433527310),(1283,563013731605774365),(1284,15839617219),(1286,1080951331475030105),(1287,16107307055),(1288,986391134678106271),(1289,3547423),(1290,8634112154473641828406),(1292,11142297321521979711530),(1293,1630433364417462346),(1294,702640715096104976),(1295,21475762223),(1296,8855419025868775497821),(1297,3948013091778682150929),(1298,8486322025257252274310),(1304,109412029908202684592807978),(1305,1288079525166702606),(1306,206715904262229),(1308,927848736225615887),(1309,7158178972145177116786),(1311,70730278001253119375802483),(1315,3039553),(1317,15089999657227509891106),(1319,8892393606303452627088),(1320,481918149437308975),(1322,1139543212648366288),(1323,7490080713748104462364),(1325,132502963101784),(1326,1139543212648317130),(1328,4612203985717024194620),(1332,3514721),(1333,2892097),(1335,24181431311148993462222862),(1336,3449143),(1337,262466865186225991416331493382),(1342,34759974954640815620964378),(1344,986399381619105906),(1346,70730204160208885702017159),(1348,1134987379708313724),(1349,80273610948704),(1350,420),(1351,1139531116141191322),(1352,436899747295887408),(1353,3481903),(1354,8670902060383414247575),(1356,94904624852840169098043423),(1357,114363102478471),(1358,14765744323),(1359,3383607),(1360,8486150848334338334799),(1361,7785349180),(1363,1135028616360984765),(1364,2914833287466688176150),(1365,76171182131347190535807091),(1366,3449175),(1368,3383639),(1371,925743),(1372,491568),(1373,896312544523829383),(1374,463901001410535438),(1376,12214542390),(1378,48),(1380,932341340804694166),(1383,9335115465721481019580),(1385,6510313552),(1386,986391133402873998),(1388,842260551895662682),(1390,842269348257251467),(1391,8486186851289478258712),(1394,188030649040966),(1396,58639802126322834567553158),(1398,6899902034917157068915),(1399,8634112168221497196715),(1400,58639839069350577686233202),(1401,9664462895),(1402,1035947768780996691),(1403,1139539910891774067),(1404,138550948626493),(1405,8389001245),(1406,1035930179346415677),(1407,1612350795918393382),(1408,26390359621646),(1409,124807925784691),(1410,8633787858466026315806),(1411,1139543209493766259),(1412,66195846811884692344004763),(1413,981870487116439579),(1417,138553096110173),(1418,129206173802669),(1419,9298240006266692165771),(1420,206716575572056),(1422,833263249520951440),(1423,1040445877024571527),(1424,990912327095312498),(1425,68727262117948),(1428,62129319903279),(1429,852056),(1430,8633913992795529773222),(1431,1135037413930401964),(1432,102816753819802),(1433,990912328639144095),(1434,1396172513025056790),(1439,1139539913039519898),(1440,1058466322915647686),(1441,6715263390866586460175),(1442,1139531664151781490),(1443,9334894774494520754291),(1444,132506990542936),(1445,65288783363653115724300424),(1447,1666400589322141746),(1449,1134993975368638494),(1450,270242369075757070),(1452,12322861933837510909966),(1453,6936818044912748806259),(1454,1666400589322010674),(1455,68727194976315),(1456,936862535235526815),(1459,13208332681418425950255),(1460,32989308600346),(1461,981886983818403975),(1462,23623114844),(1463,8080516178032161185927),(1464,8634058125027579117706),(1465,129207784136843),(1467,7637740263871517638790),(1468,129207784038539),(1469,1139543212648317098),(1470,1058466322848465038),(1471,111834973357709642949214290),(1472,932356185352691847),(1473,1085481323139833991),(1474,72846451619424479909306545),(1475,6936818032266620067982),(1477,1139544862318485724),(1479,13651108586233153658962),(1481,1053969871657287846),(1482,9298140883638006054972),(1483,990912328639144083),(1484,3357676757270472679438),(1485,3481963),(1486,8389550168),(1488,626470505739608931382236455027),(1489,1139531114798792861),(1491,96218677321870),(1492,986391132329042035),(1494,96768768565387),(1496,11585073225236054728730),(1497,7157994304219489812526),(1498,3416427),(1499,62129319837744),(1501,8634062628076712550547),(1503,27649875997),(1504,8634067138824709456076),(1506,21475860509),(1507,60),(1508,986391685037965471),(1509,7505387856700126030729720984199195),(1510,13356005721448725102666),(1512,76473192009125538680750227),(1514,1139540460647653546),(1517,170427993702431),(1520,1139539913509396685),(1521,1139539913509298381),(1522,1103481976277581939),(1523,7785480252),(1525,2080587798),(1526,856725237389638850566653460506),(1527,6899902032168378056819),(1530,68312389427989571186147442),(1531,13960339651),(1532,990912328840241299),(1534,50031738740758),(1536,1540284404378034201),(1537,416),(1538,68725987016733),(1539,3514711),(1540,986399379404505203),(1541,3800398617788012552209),(1542,71032730812578761746538634),(1543,94909974516707936260407322),(1544,21476384816),(1546,1103484175300837491),(1548,932332544376094859),(1549,424),(1552,7584145496),(1554,3691397142),(1555,3691397145),(1556,932341891634372743),(1557,4381495706021261461097490666356870),(1558,1396179110094872614),(1559,21475860539),(1560,68725986779167),(1561,950359589014364275),(1562,932341891634348177),(1564,788217356300263559),(1566,8389091376),(1567,1139543212648267957),(1571,936862535235256395),(1572,114852565067384285721010205),(1573,132506990485703),(1575,1932106369059192911),(1578,581900130816564151434351984796),(1580,130305953980587),(1581,837756952133451792),(1582,117112015798416),(1583,932341891298746414),(1584,175938840789109),(1585,1630361895557636173),(1586,1049465169229701254),(1587,76473192009122789901680778),(1588,1040428282691272873),(1590,8671005642625087955083),(1591,132506990739537),(1592,1139535512979595432),(1594,113259898937422),(1596,517970588104065103),(1597,1053958323832209555),(1599,70729761325728686972256298),(1600,9298244509318174605513),(1601,103366643761299),(1602,517973337956999210),(1603,14630469721),(1606,1139543212648169560),(1609,1040451366730063895),(1610,4243233067197262110767),(1611,63779392733266),(1612,1139543211641249949),(1615,117269494126185788209430562),(1617,13208386732862775025702),(1619,130306826453197),(1620,86869203976222),(1621,7261682063565781206096727329161263),(1622,986391685037899935),(1623,21475860533),(1627,6510313532),(1629,981886983817855034),(1631,13651153627726985224245),(1632,76171182131329593450250374),(1633,86867593101342),(1635,121510666248348),(1636,15089945614031377539106),(1637,1612345298024587305),(1640,6715330999843625746571),(1641,1080977172749549626),(1642,4243233054552609906714),(1644,1630397080533745738),(1646,873796744135131270),(1648,68727195009084),(1649,1080977172481114166),(1652,113812541137055),(1653,1085482423053713424),(1654,941366128016760879),(1655,1058470171944542378),(1656,1693485416722628704),(1657,1080994218401956011),(1658,11031603344631304355874),(1659,63779392602162),(1660,68727195009053),(1661,1396179110363324454),(1662,87420905979928),(1664,1441220604195102737),(1666,1139531115805270173),(1667,58639506901844915670564998),(1670,343),(1671,1035927976296177703),(1672,87421442850832),(1673,63228026224662),(1674,72846267066411499455242374),(1676,1040445877024710791),(1679,79171280052271),(1680,129207784546474),(1681,927828394320977935),(1682,1504258905759932430),(1683,102260487618618),(1684,7158160953350030549130),(1686,85770296361021),(1690,1441238752647159838),(1691,6715330995445109481526),(1693,9298086840444423774296),(1695,7158183480145401471146),(1696,68725987041360),(1697,794716),(1698,9298244509318241452204),(1699,842260551761551502),(1700,986399381686542483),(1701,1135026963334570077),(1703,6862977020473640075402),(1704,1139543212312354989),(1707,716157561896435770),(1709,981886983817895994),(1711,102816485187731),(1713,128657693171867),(1715,8634062630277010899082),(1718,103371644007166290231492690),(1719,794704),(1720,9335151511563211866284),(1723,1040427732599824519),(1725,792729753027223687),(1726,96768768532615),(1727,8892141388779454971934),(1728,104576031409769848825667615),(1729,1085496717980590253),(1733,1657386792527913007),(1734,6510313560),(1735,1139544862318485692),(1736,8634058098081557733406),(1739,990912328639144093),(1740,13355929156955920621615),(1741,9298140884736309698590),(1742,1058466322915647630),(1743,100065759404086),(1744,131957033410728),(1746,7305734908138730094727),(1747,1245273),(1748,711652310518538270),(1749,8080547694432385982598),(1751,13356005721448724906026),(1752,127004197142558),(1753,128104850071694),(1755,8670956117324985655441),(1757,76171182126839191988600874),(1758,7600878300365559554063),(1762,53332488609809),(1764,13208386729564038815782),(1766,9298086833846011830353),(1767,7600761199081552486428),(1769,1080990368231456839),(1770,927828391099752463),(1771,76171219020333934464827560),(1772,824250551701291150),(1774,96768767614991),(1778,579425459663898580501503492230),(1779,9298140911124588765262),(1782,8855364983772758269967),(1783,1135033558256984169),(1784,1085481323139948679),(1785,58639654547857848767987850),(1787,824246153117777944),(1788,1540287703315791951),(1789,1058466322848489614),(1790,594282251329500161835642519694),(1791,62569069307998211073687698),(1792,981863889644167215),(1793,6789226075725204021383),(1794,1058472370161959051),(1799,7600770212331275804806),(1809,103371643899063401802514511),(1810,65893947393870761792094364),(1811,13873032533796472127546),(1813,1058466323049701515),(1815,1085463728873414798),(1817,579425459663898571157869510815),(1821,12322906976431257542670),(1823,120410617364555),(1824,114363102224523),(1825,58639839069354975732777094),(1826,66195846802871445708161179),(1828,1396179110363324438),(1829,1139513522210095258),(1830,13208386732862775025743),(1831,100066162573335),(1833,8486430115490425069607),(1836,981897975645864011),(1837,8633913996085943459883),(1838,8043483057952845250653),(1839,927827290380279867),(1841,927841588460380186),(1843,32438747373585),(1844,69519064483545852848431127),(1845,1134990677303369817),(1846,1630433370859986986),(1847,932332544376094855),(1848,842259452384034912),(1850,170427993604127),(1851,175929444237359),(1852,481918149437284378),(1853,1288072927291629590),(1855,25840603807761),(1857,8043618185727237677083),(1859,747805852612901954708832616486),(1861,581900130410798836606309752970),(1865,1058466873409659027),(1868,932345739992227975),(1869,1058466322915647623),(1873,886435798775263854489156403279),(1874,10201342044),(1878,87421711286288),(1879,8597218666330316988586),(1885,129205704024239),(1893,1630361895557537869),(1894,827020116169976890161529176111),(1895,517972787932512298),(1896,86446239594483646340751407),(1898,3547325),(1901,9298140897930449190966),(1902,385041),(1903,9298001285247925452954),(1904,837756952401887248),(1905,1396172513025007638),(1906,932341891634348167),(1908,21475172369),(1910,30239925461018),(1911,1135020366264647741),(1912,13208332681419029930031),(1918,9298140900131283918875),(1919,7158178974346951868550),(1921,7583793199),(1922,1139514622124294240),(1924,53332421107737),(1930,25233760344),(1932,50029859676174),(1933,30239791300639),(1934,53332421484570),(1935,981871590655615111),(1936,8855419053355559501905),(1939,14905446625006609326090),(1941,25233784929),(1945,109411734719758510718410799),(1947,9298244509318241558704),(1948,9298212975316300472413),(1949,1139543212648112304),(1950,87421711286296),(1951,12482977850),(1954,108203104088588605979025455),(1955,8855491099955487432747),(1956,12765664862996902928415),(1957,932345738851205255),(1958,8670956114573656211590),(1961,8855364983771751915550),(1963,12987435652987310841948),(1964,837753100084912186),(1966,9298212957725321977899),(1967,1058470170803527819),(1968,1085463728806281351),(1970,9298244509318174343337),(1973,16912449625),(1976,85772108242972),(1978,8855139796093801996316),(1979,8855328947281171587153),(1985,16107044953),(1987,8633913992243559088167),(1988,981871590654828571),(1989,842273747041992855),(1991,7158178969948368552070),(1992,8670879544034477555811),(1994,8855473083357954695207),(1995,851206721006551054),(1996,851274341038809102),(1999,76473450479741192996667580),(2000,347),(2001,96768432914478),(2003,1585320401255915597),(2008,15090877872901359730722),(2009,17044175241230),(2012,1450044),(2013,481917599077490714),(2014,1548336),(2015,71032435610619941236367519),(2023,1558308699096301594),(2025,132503030800430),(2026,995415378242396298),(2028,7158129427602614665262),(2029,93469629595694),(2030,14315231909132372639788),(2033,1058448727910498350),(2034,76473450488742895968469198),(2036,107212048482320),(2037,1288055334031802385),(2038,177),(2041,14026547292),(2042,175932330213435),(2043,175934343970912),(2044,189),(2046,76473561187221736735260878),(2050,925713),(2051,3691241498),(2052,2080587790),(2053,43433863667738),(2054,63779392675890),(2055,10551893420373029634070),(2057,1085497266461343889),(2058,1441281086395473966),(2059,1585335794821455960),(2064,12987070839973862924367),(2067,2312442300355490579888528234397719),(2068,34458555273569442103345186),(2070,1040445325121503367),(2071,9335137998015013806255),(2072,1040445326933418126),(2073,12683960337),(2074,936862535235395729),(2075,486447589735653418),(2076,1024029),(2077,463901001410535466),(2081,856725237389638863760793190426),(2083,1548465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577855 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b4114c007017d 0xe7e80581430a62 0x8cc2c28b7f1909 0xce41cf895712aa) (w 0xe7e5e084a5151a 0xa6435d90470dc1 0x326451f83bd09ae 0xd0a1dec55b1782)) (q (w 0x375464a89ef03de 0xe7c4ba896f12e6 0x2f0425283bd018e 0x66c0c081570ab6) (w 0x279436d89eb0ea6 0x3040b586c10e5a 0x55e0a980550aae 0x195433788250d75))) (q (q (w 0x1e8c2ad8bc1094a 0x5ac0ab8909142a 0x155c0608a8d0672 0x2ba02ac15300aa) (w 0x397c0df8883110e 0x3fdc5d8811d0c62 0x27ac3a9899508c2 0x1b0436e89e50f4a)) (q (w 0x309412e874e815f 0x2b141ca8a311996 0x249c492868102aa 0x247449088bb1236) (w 0x1c8c4f58753062a 0x54c6018bb5151a 0xe2a057c0af030e 0x3064f287a502b6)))) (q (q (q (w 0x2146e282db0115 0x263c1db85690ce6 0x304463896112ca 0x27ac3d68753062a) (w 0xce453889e50db6 0x2532045c2df151a 0x25406c4155846e 0x304045896512ce)) (q (w 0x1c2c1db408b862a 0x1a2c465896f1da2 0x2bc16f81550116 0x1b6c4f58753062a) (w 0x2ed45468a7113ca 0x22e0a9819b1806 0x1b4c310854b07e5 0x195a057c377039a))) (q (q (w 0x2bc1bf867505fa 0xb4466582630a12 0x1a0456283950ad2 0x22ec48d891f124a) (w 0x1eb43a986a11242 0x2a3419c872313d6 0x104c0888934815f 0xd941b381e903e2)) (q (w 0xe5418b85850486 0x22244458875110e 0x2a3453889eb0ea6 0x1962060c63105be) (w 0x1d4c5e084a518c2 0x366546833913d6 0x3642ad80c11101 0x155c05782df0c62))))) (q (q (q (q (w 0x11546018bb50116 0x18a4350815300aa 0x12bc139806e80ab 0x2d47b08f3f0022) (w 0x101c2a38d83017e 0x1d2c52e8423123a 0x54c3c4806f923e 0x1d64388408b80aa)) (q (w 0x1e9c5cc89c500fa 0x912057cf49095e 0xa641b18535132a 0x13bc0088f9f187e) (w 0x321c05f80b51ec2 0x151c6c180af12be 0x108c20386131412 0x241a057c74b14ba))) (q (q (w 0x1d2c52e842307aa 0x1d4c03a40af815e 0x3064ca834d13f2 0x2dec116815b14f9) (w 0x3663a58a5d080e 0x7a40f8884b193d 0xc5c1a6834705f6 0xa5454f89f90022)) (q (w 0x1d40648753058e 0x364463896112ca 0x22c05782df0182 0x2974504822d0846) (w 0x184c2a38b7b1b06 0x22e02a81530e96 0x247c057cf3f05a1 0x17a44d688d28183)))) (q (q (q (w 0x2ff41ee80210616 0x10bc24a846e8193 0x36600384ef0ad6 0x28c5198e0113ad) (w 0x279436d80d900fa 0x54c05f821b018e 0x556060808b00aa 0x17a42e5843f0191)) (q (w 0x7cc38c868c82af 0x16b45118ee90b9a 0xf1442084c51402 0x11bc239849b097e) (w 0x2ed40ab8407081a 0x271403e80210e46 0x2ff45468c030f4a 0x25cc4f286c107ba))) (q (q (w 0x257c4ba893712de 0x2e3a0abc62911ea 0x2b4c4fa85ad0a2e 0x11bc2398475078a) (w 0xce45da80c9080e 0x2a346018f1d0e46 0x244450a844900fa 0x55448789071d06)) (q (w 0x1a840a9819b02ae 0x30404580550c52 0x2212064c0c10272 0x5560a181490f3e) (w 0x5403c8199036d 0x95c5458ba71c5e 0x1e60018d510436 0xd9c21c87df0c21)))))) (q (q (q (q (q (w 0x39e46cc87c50616 0x44c03c80c70466 0x232c4ba86290d42 0x2fac0cd8c03176a) (w 0x279436d81a100fa 0xa6c063407982a6 0x335467d8257054e 0x1e44848387158a)) (q (w 0x2ed40aa81a100fa 0x300c36d8a710672 0x23d44ba89e5151a 0x3242ab8003073a) (w 0x54c02a808b0182 0x142433a874880ab 0x82456283951c4e 0x24744f587530ffa))) (q (q (w 0x248445d891f1252 0x1e602a86a102a6 0x1eec3d488c30cd1 0xcec6b785011e42) (w 0x22e02a8a8d0672 0x12bc6fc83cf08b5 0xf745fe80910226 0x232c4b78973129e)) (q (w 0x301c3bf808b12be 0x3260a989e50f4a 0xcec28084030f75 0x1b2a0abca8d0672) (w 0x5ae0ad884b12c2 0x3d24089843714e5 0xf745fe80211042 0x55c4af868b1196)))) (q (q (q (w 0x27943d280c908a2 0x8603c85e100aa 0x1f94284850d0c1d 0x24844f582270f52) (w 0x1a84494891b08fe 0x54c49280550bc2 0x20dc23a8db680f3 0x27ac3f281d90c66)) (q (w 0x1c5c21185f90c02 0x24a449285c900f2 0x54c02a80210e96 0x54c381895880f3) (w 0x140461089548193 0x183a0ccc70302af 0x1ea440b85690a12 0x3220f9c2cb08fe))) (q (q (w 0x3260a980550332 0xfd41e28f8315c9 0x3bc18f8dfb16fa 0x125474d41998846) (w 0x50c3864209817e 0x211c08e80a9044f 0x156c7ba4237921e 0x11d46ce893b0152)) (q (w 0x82411b85c90c66 0x8b4164819903b2 0x108c2fc85ff0c02 0x1f9460380c90e2e) (w 0x1d2c03c89eb13ca 0x154010819b0302 0x238c319407982a6 0xd8c35f8cc90c02))))) (q (q (q (q (w 0x156c33786750ce6 0x3fdc6788ac5072a 0x17244b788cb129e 0x1544bb802112e6) (w 0x27ac3fe87e50ea6 0x24ea0c0c15300f2 0xb2423a88850ab6 0x17fc300822d0c66)) (q (w 0x1f940c084230bf2 0x25cc4bb89eb0b92 0x54c3a58079123e 0x1f32010c02100aa) (w 0xce419d85710a02 0x154010819b151a 0x1e6045845102a6 0x26b436184ab0d19))) (q (q (w 0x104c6c083c918c6 0x1e944a7847b1cb2 0x232c4ba895f13ca 0xb8c3b4408b92de) (w 0x2a64044860706ca 0x31a0c0cd8b1e06 0x22c0c0803b8076 0xf14015807d03c6)) (q (w 0x25dc3b083dd1946 0x25d448f896f12e6 0x1e447a895f0d16 0x2a3439189eb0fca) (w 0x300c5da86c10dba 0xae0a980550042 0x129464a867f1589 0x17ac20384390a5a)))) (q (q (q (w 0x3d1c2c2855b0616 0x23644c989990446 0x2adc6018bb50d42 0x13c10d80c70b46) (w 0x24a203cc1530336 0x4d4487408b888a 0x1d4c4c9897d11a2 0x4d65468a7113d6)) (q (w 0x31c67d80b51f0d 0x3bc40189130f56 0x3be0018a8d14e2 0xc2c1b2808904d1) (w 0x1114077418183ce 0x8406480790116 0xa7a03cc02b00aa 0x31c31c85ef054e))) (q (q (w 0x253c55b845708b2 0x22e03e89eb0fca 0x362c11981811e05 0xc19b89eb0fca) (w 0x78c03e808b08a2 0x1d8465189bb0342 0x232c4b9897702aa 0x1e447a8975123e)) (q (w 0xce45da802b0a2a 0x2a3460186db0e46 0x54c02a802113ca 0x19c41ab83928043) (w 0x22ec49689251236 0x27ac3fe87ad1242 0x213a015c1530042 0x2fc10286510b1e))))))) (q (q (q (q (q (q (w 0x254473834280ab 0x1b6c4c68055018e 0x2fc00d872d13ca 0x1e64f587530d82) (w 0x30f435682d50d55 0x1e4338832506d6 0x1eb431485e10ad2 0x1d4c30f89eb101a)) (q (w 0x212c385407993d6 0x8440f682bf0d96 0xc5c1b2836703e2 0x263447082df072a) (w 0x2b146178997122e 0x18a401580790cc6 0x279436d89eb0ea6 0x54c0108a8d14e2))) (q (q (w 0x844f587531306 0x1424286887e8057 0x203429d8d410cf2 0x173c4b1407993d6) (w 0x14341ca869b042a 0x108c2fc86890c02 0x24943388079123a 0x1d2c49088bb125a)) (q (w 0x27ac3fe87530bc2 0x25b44c6872a8117 0x30bc064c9eb0f5a 0x1b2a077c9eb0ea6) (w 0xad41b281171096 0xe547248c0f1dd2 0x2634470891704c2 0x2b14300822d0fae)))) (q (q (q (w 0x82414085f90bfe 0x22c07787170846 0x27ac40687530e96 0x1b0436e8a8d14e2) (w 0x27ac3a9898302a6 0xae01586290042 0x2494045c5c90905 0x322077c929125a)) (q (w 0x1f940f9895d1556 0x265c4d089eb0f5a 0x3bc19585e10e96 0x326010802b02a6) (w 0x25cc4bb808b12f5 0x840a9802b0192 0x182424584908057 0xe4c562821515a6))) (q (q (w 0x1cd439b87650efa 0x3b2c569408b8e66 0xdec4b185090ed6 0xe5466586890d36) (w 0x195c072808b05ca 0xce45da8caf07d2 0x271453487fd0e46 0x27ac5468c030c52)) (q (w 0x1b0433889e5192e 0x24b4492868101de 0x22e49088bb124e 0x1560ee805512b9) (w 0x275c3ed82a90c21 0x32680580951096 0x3244ae849b1535 0xc2c4278439080e))))) (q (q (q (q (w 0x31c7ae8edd1b32 0x18a405f801b00aa 0x265c4ce858511c2 0x245a02acc03176a) (w 0x1b043a1805505ba 0x54c010802b0116 0x8c430585ea80ab 0x3be0ee80c68193)) (q (w 0xac0458c3100a9 0x10a02ac1530042 0x27ac3fe89a11bde 0x27ac3a98c2f02ab) (w 0x840a9808b00aa 0xcac4bd402b8056 0xac045c91f00ab 0x99c2f540218042))) (q (q (w 0x8cc3f0402b8462 0x222443a88870b0a 0x18843ef41819116 0x66e15180c68333) (w 0x2be48f80af1df9 0x45c0b581e9062d 0x90c13183650682 0x56c4638ac5072a)) (q (w 0x2a3453889eb0ea6 0x5ac3488e8282d7 0x54c057815b12ca 0x30449640af8042) (w 0x56e25f84708183 0x27b209cc1391211 0x13c41f3855109a2 0x14d421d852f094a)))) (q (q (q (w 0x14046b78b6d1e2a 0x1ff43d681490a2a 0x3044f28c0713d6 0x1a42057c0af0286) (w 0x2bc09c81498042 0x67400f40af8182 0x3cec1f540c1832e 0x12343ae4139967e)) (q (w 0x1b4c3fc849e82d7 0x13bc23a877083bb 0x1dc20f3c0bf0f6a 0x36405f420987f2) (w 0x184c1048a5481b3 0x88e3fd880a8413 0x8c628088511225 0xb4210dc21b018d))) (q (q (w 0x1fec11bc9091582 0x52405789e50db6 0x90c08d89168487 0x2be057814917d6) (w 0x1ed429a84751275 0x284063424396da 0x91674c80c68143 0x98677186cd0631)) (q (w 0x36c08c8bc502bd 0x1454060801f00ba 0xe3200fc9eb0ea6 0x27ac3a98caf0f8a) (w 0x10d402e84a28183 0x4640afcd2508c6 0x27a407088b284cf 0x3b8c3664269984a)))))) (q (q (q (q (q (w 0x3094538837b01c2 0x46c139ca8d178e 0x22ec4908021015e 0x5244808153124a) (w 0xcac0a48901200e 0x312c2fe4021815e 0x108c30981f50866 0x67c0a18120815f)) (q (w 0x245408c845a8243 0x1b6c63c83cf034a 0x27943d28c070efe 0xec421d860e8293) (w 0x1d840548f90833f 0xa6e235846f078a 0x68a14fc2bb0731 0x1dfc0af41a38122))) (q (q (w 0x944136841882bf 0x2faa128c6fb16f6 0x2f84527426984d2 0x329c35b426d8c26) (w 0x196c33784a513e2 0x2382151c5850cae 0x6fc0e188d50e1e 0x23b480b8f20856b)) (q (w 0x14044f18120858f 0x2892090c4230486 0x2bfa164c4731576 0x45c0f889e9004a) (w 0x2b4a012ca8d0e46 0x21420cfc485033e 0x143424442d59582 0x126425c83f485bb)))) (q (q (q (w 0x1eb44da829b0c9e 0xa6e00184230486 0x2a624d80a90a31 0xb8e16c836f14a1) (w 0x29c44f48ddd0639 0xb5c20b4319951a 0x27a418e808f05c2 0x3c9a18fca8d14e2)) (q (w 0x2af402d825d097a 0x44408b819d0e52 0x27ac3f2819e84bb 0xd063a18b34833f) (w 0xd0e00680130ea1 0x24b203cc67100f1 0x2d021a3c91d0fa2 0x10cc0fa86131896))) (q (q (w 0x27cc4268ad283eb 0xd5e7ac8cd2869b 0x3c0bc84291811 0xdbe7a98d6e82f3) (w 0xe2e7a989cf15a5 0x379c28082c700d1 0x379c5b6406996da 0x1ef42c4830a858f)) (q (w 0x167c3be8453079e 0x15a46b7850116da 0x1ce21c6c9e514d2 0xe7e21180b71bfa) (w 0x22ba1d8cda71739 0x141463a43b79ea6 0x38fc18543c99a76 0x2a3419c865b094a))))) (q (q (q (q (w 0x21f47ac8c0487ab 0x3d643d843d9925a 0x22021eec8371236 0xf9e4158f710f62) (w 0xfae6008e2310c1 0xf9c735854d1ead 0x16a459543e79a76 0x1a6a1f9c25f029e)) (q (w 0xb7c3388cfb02a2 0x186283806087f3 0xeac00983a71d15 0x10362528e228807) (w 0x31a0fcc1f9018d 0x92c063424d849a 0x80e10180c68497 0x31a05ac0b5018d))) (q (q (w 0x7ec0634207840e 0x2c605880c683f7 0x2e205ec2810179 0xa7406340b98502) (w 0x9561408254853b 0x31a167c281059d 0x29406342498492 0x2de05b80c6814b)) (q (w 0x31a14ac295018d 0xb1406341fd83fa 0xa4e14980c6858b 0x31a214c2811639) (w 0x1e740634433934a 0x10de5d380c6886b 0x31a224c28118f5 0x27dc063445391f2)))) (q (q (q (w 0x116e61a80c688af 0x319a230caed018d 0x33a406344838502 0x122663480c6890b) (w 0x31a246cd51018d 0x35fc06344919a7e 0x127e6a780c68933 0x31a251cc0d018d)) (q (w 0x134c06344b39b4a 0x133e56480c6898b 0x31a269cdf3018d 0x38bc06344d78aaa) (w 0x13e670180c689c3 0x31a27dcd7d018d 0x2d8406345059702 0x145e68a80c68a17))) (q (q (w 0x31a28ccdb3018d 0x3914063451f9392 0x14b614085468a47 0x31a29bc2810e2d) (w 0x2c5c06345458b56 0x152614087f08a8f 0x1e622a8c72f018d 0xa0412845558502)) (q (w 0xbc614082f084a3 0x31a2b2c781018d 0x26c06341098212 0x15c656e80c68137) (w 0x31a2b9c57b018d 0x176c063457b95d2 0x162614086d48b0f 0x31a2ccc9a9018d)))))))) (q (q (q (q (q (q (q (w 0x3efc063459f9d5e 0x16ae1408aee8b53 0x31a008c011018d 0x2eb406345c198aa) (w 0x17363ca80c68b97 0x22522edc28117a1 0x83406345f38502 0x7600e80c6841b)) (q (w 0x31a2fec61b018d 0xf84063460da05e 0xd261a480c687c3 0x31a180c301018d) (w 0xa0429f42ad855a 0x183e7b080c68a7f 0x31a13fc27f018d 0x27ec0634611a05a))) (q (q (w 0x187e5b780c68c37 0x31a317cb09018d 0x30e406346338de6 0x191e54a80c68c73) (w 0x31a327cc29018d 0xa0436b46539bfe 0x198e37b80c68cb3 0x3ea33ecd7b018d)) (q (w 0x51406340fb8502 0x87e10f80c6828b 0x31a09bc281026d 0x1cc063467f9c66) (w 0xbe617c80c680e7 0x31a223c281088d 0x3b9406346618cc2 0x51e0a380c68d13)))) (q (q (q (w 0x31a345c78b018d 0x3aec06345bb8b76 0x1ade4c580c68d47 0x31a365c9dd018d) (w 0x3e3c0634205840a 0x7560ea80c68da3 0x31a36acaf1018d 0x35dc06346d798da)) (q (w 0x1b965bb80c68dc3 0x31a376cb2d018d 0x71406342198432 0x1bc637880c6838b) (w 0x31a379c2810f2d 0xa041b846f7904e 0x82e10580c686e3 0x31a055c0ab018d))) (q (q (w 0x1b8c06346518ca2 0x32e14080ca8dc7 0x31a054c0a9018d 0x1dcc06343198632) (w 0xa06140855e8df7 0x31a1dec3bd018d 0xe7c06342c98592 0xe7e0568e04818f)) (q (w 0x7321a1c3ab0685 0x67c31082b70606 0xe6414f869b072a 0x1d4c3fe85090a1a) (w 0x229444989eb1842 0x22a435088ad0b92 0x67e2f080211146 0x172434f8c4f1009))))) (q (q (q (q (w 0x67e22a819e8757 0x840cf88dd1135 0x3ddc4df88ec833f 0x66c01f81ad035e) (w 0x1d4c3d68399054e 0x1c0e18a841e8abf 0x2b140f182a70335 0x1c2e360874319f6)) (q (w 0x316c7ac470f816e 0x247c4f58c2103b2 0x15f2388c929124a 0x356c7ac869f13b2) (w 0xa6c48f81af0362 0x100c381816b106e 0x67c49285c9123e 0x157c372416b9252))) (q (q (w 0x27ac222810b1256 0x2ac4572429b816e 0x2df43d683f5078a 0x140421182431bf6) (w 0xc5436b829a87eb 0xd940ee429b833e 0x2f1c3fe82bb056e 0x26ec0eec9eb158a)) (q (w 0x232c4b789770577 0x5ac38186a10536 0x283c0d7892a82d7 0x5ac0cf8ab70807) (w 0x232c4b782ba82d7 0x1a843818445123e 0x27ac2af892a8577 0x157e3d580b112ee)))) (q (q (q (w 0xc5436b82bb0216 0xc543f742bb833e 0x142a0b5c16b0576 0x18743da42bb8412) (w 0x11540b5461d8a02 0x1c0e778894e82d7 0x2e2c52a85351fe5 0x27b4595866f0b8e)) (q (w 0x82423847178a02 0x1cae24d80a70e37 0x5ac388829b00a9 0x2adc4d54055833e) (w 0x5ac0cf80550e22 0x25740f9899680ab 0x1eb43f289a112f6 0x1c445e389eb06d6))) (q (q (w 0x5ac0cf85e100aa 0x17742fa864480ab 0x37c401f81fb0866 0xc6c08184cf02c6) (w 0x2be462f819b03c6 0x1b045e382a70e86 0x121402a816b158a 0x2d9a0b1c19f016e)) (q (w 0x33ec1e287bf0b16 0x1c8c1b284710da6 0x29c15482ab0e86 0x1b045468bc70936) (w 0x3b740f6884f158a 0x24b4470898d132e 0x2f1c0d78af88537 0xcac76e88370c8b)))))) (q (q (q (q (q (w 0x67c2f081630536 0x3b820b1c05502d6 0x2be41c986e70572 0x2b144f58bc70f5a) (w 0x22ec490892d1236 0x3cac2e782be8537 0x98c3fe83650b1e 0x265c56289eb178e)) (q (w 0x18a4470898d12ba 0x5ac0b1829b00aa 0x58c14d832b033e 0x213a02ac19f02d6) (w 0x2be41b582bf835e 0xa6c02a8edd178e 0x22c0b1816b033e 0x1db425b405582d6))) (q (q (w 0x1a742c581150996 0x1ff477884f509e2 0x1d0454f89ff180e 0x31d41f941158e7e) (w 0x301c360874310c2 0x6c442e416393ca 0x20dc0f1831b021e 0x2b1415382bd0336)) (q (w 0x195a0b5c6c10e86 0x20da0cfc59b0b2a 0x2b140b582bd014a 0xebc2ac806282d7) (w 0x180436f429b8846 0xcae2ff85fb080e 0x145c2fc863f0a09 0xebe05b84231b3a)))) (q (q (q (w 0x39ba054c4650151 0x1d7a1f9c1ff16d6 0x228a25bc8a30a02 0x1c3c25b44f58ebe) (w 0x141602a807f0426 0x24a41ab900518b5 0xd5e03f889b123e 0x10146b786f912ed)) (q (w 0x29438545178a0a 0x14141ab84b70a2e 0x22f21abc05500fe 0xd9c1b28211037a) (w 0x1d0c5e38ac519f6 0x2a3419c819f0d82 0x16ec21a421185be 0x1872126c06b049a))) (q (q (w 0x22c2282c07514d6 0x228c2808b5f0e2e 0xd5c02a807f1136 0x1566534861c8a2f) (w 0x120448e893b1235 0x276c29a853b08ea 0x20dc0d68f590456 0x21f2115c91f035e)) (q (w 0x19c41158af9140e 0xd5c48f8717125a 0x145c02a85a50422 0x1fc201812e8457) (w 0xd5e1158ab700aa 0x1542d2845504b1 0xafc45842598c52 0xe54617833515f2))))) (q (q (q (q (w 0x27ac3a9822b00ea 0xd5c02a807f04b2 0x8ae24d903480ff 0x15212cc0b30a91) (w 0x133a02ac07f0d1e 0x8425b407f82ea 0x295a1abc711057f 0x2bf41b485290546)) (q (w 0x59c01f87090866 0x1fc26786e50286 0xcdc0f1831d0206 0x1b043a185150006) (w 0xb7c02a8a8d0672 0x15d201fc0b708a2 0x4740a184cf007a 0xfc33f822d0962))) (q (q (w 0xfe02a8315016e 0x26644ab81f31321 0x27ac3f287ad12ea 0xadc1b28934823b) (w 0x2f1c0de81f101be 0x1d0c67d8e49158a 0xce416f819f0d82 0x27ac3a9829f151a)) (q (w 0xac4fe41f18826 0x256466586750ad2 0xd346318445158a 0x2ed439189eb0f5a) (w 0x195c32d84cb1806 0xce418a81350b0a 0x253a015c2df151a 0x196c015897703e2)))) (q (q (q (w 0xc5408e81350b0a 0x300c5da8a8d0672 0x154350803f05be 0x4d2015c357057e) (w 0x1ff418a815507f2 0xce4360874313d6 0xae1ab802b151a 0x222a01fc0ff1325)) (q (w 0x28c446140ff9062 0x24a20aac1bf118e 0xc544928cab0b92 0xac02a8a8d0e46) (w 0x7ce55b899883e3 0x7c409a81ed19f5 0xac3608743062a 0x54c0b5889a8057))) (q (q (w 0x84209ac9290056 0x4d601581350b4a 0x4d40158153025d 0x54e0df828a8057) (w 0x22320b5c5a30269 0x2f1c1b48ab70542 0xae0b5802b026a 0x229409ac5c903b9)) (q (w 0x4d20b5c8a91126 0xaf44238843105e 0x6bc7fb4135958a 0x27ac3a98445026a) (w 0xac109802102d6 0x13443b541358d42 0x3cac4f6816b8876 0xd947c18b6d0f6a))))))) (q (q (q (q (q (q (w 0x25dc562839504c6 0x84c09a88d91326 0x27ac3fe87ad0ea6 0x77209ac02b0d1e) (w 0xac617898d1bde 0x27ac3a987c3056a 0x1a3c09a821300aa 0x121c569402b8056)) (q (w 0x3ba4369854b0d92 0x6b416b883710fa 0x142428683170362 0x1bb452d81e31eb2) (w 0x1d4c3a182a704c6 0x27ac3608ac5178e 0x22ec02a802b070e 0x247c010889b1242))) (q (q (w 0x78c15386ec826b 0xe1c02a8317158a 0x4d416f86c10e86 0xe7445141358056) (w 0x3cf20f8c02103bb 0x53c32484750f6a 0x1bb428f81e318ca 0x2b143d68743054e)) (q (w 0xe1c02a89eb0d82 0xac09a81f10d1e 0x140452d4055862a 0x2b143a982a71fee) (w 0x15602a802b13d6 0x3b740f8839d1d59 0xe747fb405580aa 0x27ac3a98055026b)))) (q (q (q (w 0x8bc1548a1880ab 0x21e435389ec83e3 0xe5457c81ad1eb2 0x15449689eb0ea6) (w 0x846010889b123e 0xc6c1bc82ab204d 0x1d4c1ca8ac5062e 0x84e360874313d6)) (q (w 0x84402a802111b9 0x27d40b58d8c8517 0x6b473586151656 0xe541b38af906ca) (w 0x1d4c470897b132e 0x84402a89eb0ffa 0x27ac3a98c2f0516 0x1bfc595416b8422))) (q (q (w 0xd940d68e6b13ea 0xe54562836715f2 0x169431488e112f6 0xac4f5875302d6) (w 0x30bc108828b00aa 0xae10889eb0ea6 0x228a02aca4b1365 0x8445688a9089a)) (q (w 0x13e4186820a82d7 0x1aec3728c150406 0x2dc0c8819302c2 0x3441224191899e) (w 0x108c0638d9d0d8a 0x3e847e740c7816e 0x13c362895f080e 0x17f40c880c716d6))))) (q (q (q (q (w 0x2dc3a5834917c6 0x83432384cf0286 0x228a063c16b0056 0x346456889b0f0e) (w 0x245c483853b01ad 0xac48089131212 0x127c1e0820a81af 0x5843728203048a)) (q (w 0x5ae26780b7035e 0x2be45b5804f1729 0x35c32384cf02d6 0x31c14d80d10a8e) (w 0x228a063c74b0042 0x84015889901de 0xf1424a850a81a3 0x243c50a85c90b5a))) (q (q (w 0x1c8c01589131212 0x35e06380d1151a 0xcdc21984250075 0x328c2d681e3078a) (w 0x25cc47a89751376 0x35c10d804f12ee 0x2a3439180d1016e 0x1a4444c403b818e)) (q (w 0x31e01d80210056 0xac06386910419 0xac106403b8076 0xac3498898818f) (w 0xec077c02101af 0x5ac34980c682d7 0x2f2c7e7403b8076 0x2a3419c89e50f4a)))) (q (q (q (w 0x5ae2578c03176a 0xc269807f1765 0x239203fc485016e 0x2dc20c8c02b0042) (w 0x1a4c0c841939bca 0x21cc7c480528417 0x22841b185350f5e 0x3e7c61f81e70532)) (q (w 0x1784228861307ea 0x126405a84ef113a 0x2fc328882d048a 0x89c4504053840a) (w 0x14c45886791182 0x3f6c28082a7045a 0x2fc1028245016a 0x227444d81910076))) (q (q (w 0x34401088a30042 0xa9c0f08f9e80a7 0x1bc24b822d0286 0xaec5bd84cf08ba) (w 0x1d2c0c886470c26 0xec0298485016e 0x257c0b5897480df 0x101c05f891f11ea)) (q (w 0x2dc068c21b0d8a 0x644037821b00fe 0xebc01d406f80a6 0x786390891e82d7) (w 0x25ec4af82531109 0x9343728161017e 0x5ac0f08647099e 0x644037874b00a6)))))) (q (q (q (q (q (w 0x2e14257883a82c3 0x13446084b312da 0xa9c0d6822d1b4e 0x19443078b6b1fb6) (w 0x58410182451be2 0x50c05b803b03c2 0x133c3a5806f02d6 0xee0c880530c8e)) (q (w 0xec10d807f01a1 0x1a4402980b70322 0xee0c886930322 0xac026cab71225) (w 0x8409740538076 0x112c0d78b6a80df 0xa840c240d18256 0x24003812b1cde))) (q (q (w 0x1d2c29b85f1009e 0x1a44029803b00de 0x1bc01d416180a6 0x3b3c23a896a80df) (w 0xac45db87610466 0x25dc4b988f512ea 0x2a343918161123e 0x14c027816b8076)) (q (w 0x61601d806f06e6 0x12a43b1819911b5 0x2adc4c9803f190a 0x8cc1a5836b06ce) (w 0x35bc78a843b0b46 0x7cc0b5850116da 0x1ff44f28a6902c2 0x1c8c36086dd13d6)))) (q (q (q (w 0x50c059803b151a 0x614029812b1cde 0x1be029869100de 0x90c23a871b1b35) (w 0x27945348d6f16da 0x586010806f1146 0x3404458859104a1 0x226c0b080a3105a)) (q (w 0x228c05f89eb0ea6 0xac44c806f0076 0x3b3c34840a38042 0x11d454d8161880e) (w 0x22a445180bf1ade 0x22ac119802b1132 0x8444d803b0146 0x6bc76e88348147))) (q (q (w 0x6c442d416b8056 0x24040b5841a830b 0xec4f587530056 0x2fc48f41998146) (w 0x14b438941e18332 0xec34881f38e96 0x1bc05f89eb0ea6 0x1b12108c19903c2)) (q (w 0x25d44b9823302c2 0x66410881e1017e 0x347c19f41618076 0x2fc0b0807d014e) (w 0xec10881990146 0xd1c0d780fa82c3 0x90c65d84750a6a 0x247c79f8d270476))))) (q (q (q (q (w 0x279453480a300de 0x3b7442740fb8076 0xfcc1ca81af06d6 0xec2388e9b0412) (w 0x28c0b080fb0166 0x7864f5875300de 0x30f41b18f9f12f5 0x78424a8ced1572)) (q (w 0x3ec6f8800d0076 0x3ee03780a302c2 0x1a440f386811435 0x101c49389e514d2) (w 0x247c6b784751536 0x300c5da80a30166 0x1bc0b080fb0332 0x59c17a8a5683c3))) (q (q (w 0x114406c86910a2a 0x300c5da8df1001a 0x39bc1ca83691536 0x140427889eb0ea6) (w 0x78424a8471078a 0x584059806f0256 0x6644f28c070146 0x37c440e803b01f6)) (q (w 0x28c07d84951536 0x2bca06cc16100de 0x36401d806f0936 0x10bc0b38ff483cf) (w 0x37c42b581e71536 0x1bc051812b1cde 0x27ac3a98161000e 0x3640f0819901f6)))) (q (q (q (w 0x25ec47d897480df 0x50c0f080d900de 0xec07d812b1cde 0x1be0b081990146) (w 0x1ba051c36b14c1 0x1ba06bc02101ae 0x14e02980d98d26 0x18c48b85350145)) (q (w 0xec12c842303ea 0x140406b89031202 0x291c1ca40638056 0x160c33783630caa) (w 0x21ec1288b8b0502 0x12bc29e89170a6a 0x18c48386790d9e 0x17842d2803b08a2))) (q (q (w 0x1bc2808903116e 0x19e448b40638056 0x32c1288eda8147 0x140401d80630b1a) (w 0xac484802b00de 0x14e037869300a6 0x2fe40798e6d0621 0x241c48b80031172)) (q (w 0x11d41eb8d190c86 0x27d44898535176a 0x114455b8d431806 0x35c48589010b4a) (w 0xec015806f0a02 0x396c488806f0d1e 0x14c01d802b1212 0x2704237403b81b2))))))))) (q (q (q (q (q (q (q (q (w 0x14440c2883480a7 0x244c4f58ce303b2 0x18e15f803b0056 0x18c01d869302ad) (w 0x2c419b406f81f2 0x1a4c02780070406 0x81421a855e8197 0x18c065806f0216)) (q (w 0x369c34f4063857e 0x277c4dd88410362 0xac484869300df 0x27ac3fe87e5129e) (w 0x18c01d82bf12ee 0x1022065cab700c7 0x1d4c6b78405035e 0xec15f892913d6))) (q (q (w 0x18e03185f10196 0x23a2065c2050ca1 0x32bc1b5874d0efa 0x36a452d40d7987a) (w 0x6cc56282a71146 0xe6a06cc02100c6 0x22c403b84190a3e 0x2f1c61782a706c6)) (q (w 0x18c4f58753158a 0x8444d802b1132 0x8476e882c80ef 0x1de07780d900ee) (w 0x226a065c0cb017d 0x1dc43980210c62 0xc941a240218042 0x216c2888a5a80ef)))) (q (q (q (w 0x366031802b1212 0x2c4c57c8b6910f1 0x6ac0a181750266 0x26c6948071035e) (w 0x10f4116874b0076 0x66c0d880d90406 0x18c2328021014a 0x95c2e58dd88137)) (q (w 0x3be031819b091a 0x1adc09488330ac9 0x11940cd82031b56 0x84031843d014a) (w 0x3cc05f8b9481e7 0x26c07781af15f2 0x11940cd80d90406 0x8421e80a50362))) (q (q (w 0x18140d5409b80c6 0xa546948fd30022 0x29745bd80ab04da 0xec24686130266) (w 0x3fda052c0630042 0x27ac3a987ad0ace 0x2fa055c1ad0076 0x243408181ab0162)) (q (w 0x19c413c40d982ce 0x247c4bd836b01df 0x3cc06c83c881e7 0x2ac063803b1b4e) (w 0x1eb42c0898281e7 0x27ac07cc03b0ea6 0x1d2c05280ab01e6 0x296010809b018e))))) (q (q (q (q (w 0x3ce4ab858f1091 0x6b44f587530269 0x4d628089d081f7 0x3640dc41578076) (w 0x247c1de8ff481b3 0x18c2ab8da701b2 0xec4f58753018e 0x8404d80a501f6)) (q (w 0x2c412b8fda81f7 0x135a0b0c0070406 0x17a4153829d0c02 0x28c42078ac5045a) (w 0x25cc47a895f12ea 0x3ec0b080bf129e 0x840638063091a 0x29401d8c1b1736))) (q (q (w 0x6b46d380d881f7 0xec4f587ad0ace 0x1dac2d640c7818e 0x1d340648c630952) (w 0x25d41b58caf079e 0x253c4b9897b11ea 0x1d4c063891f1196 0x2e6c4ff89eb101a)) (q (w 0x2e52063c03b1836 0x3e40d68af902ae 0x2944f580fb018e 0x106a04dc0210136) (w 0x28c420389071a0a 0x28544888e5b0bde 0x15a406b89170a5a 0x1d4c3d6880d1736)))) (q (q (q (w 0x241448789eb1836 0x240445b890b1212 0xec3a580630056 0x18c1288644814b) (w 0x94405580c78e96 0x8404d874b00c6 0x101c1d88ecc8157 0x3d5c0b385350a62)) (q (w 0x22c06380ab07ce 0x9444f2877f14d2 0x26c01d874b00c6 0x3fc493408b8042) (w 0x31e7ac82d08157 0xd9c1b489430301 0x31c7dd8e7905b2 0x6bc22581430156))) (q (q (w 0x18c31480bf0256 0x306c5cd89eb0ea6 0x2aa063c1b10d42 0x2be41ec81431cf2) (w 0x2fc09581af0896 0x6c406389eb0ea6 0x31e6828ff68157 0xfa447484c90c41)) (q (w 0x30f41b586ad0caa 0x31c4bd82e30ce2 0x8cc2f784070816 0x253c4b988f512ea) (w 0x1d4c48f896f1196 0x27fc4f5880d0ffa 0x2a3419c8c1b1736 0x3b7441b40c78076)))))) (q (q (q (q (q (w 0x2124733888a8193 0x20f4733888081b3 0xdd4418882a81f3 0x1d4c06c823301f2) (w 0xec360872d13d6 0x10b468280c901b3 0x2ac01d80bf000e 0x18c2ab80a5018e)) (q (w 0x11dc0d683dc8193 0x59c26040f98076 0x1c00480f901b2 0x31c05580bf0192) (w 0x26c052803b0116 0x34405f408b8042 0x3ccc4ba40a5814a 0x253c4af81f311ea))) (q (q (w 0x27ac3a98063123e 0x18e01d8c1b1736 0x35bc3ee87b71541 0x22c03180a50a02) (w 0x18e010803b0136 0x1884474408b8416 0x35c1ce89168137 0x1d4c4f28a690ad2)) (q (w 0xec48289eb101a 0x22dc48589090116 0x18a01dc02b1202 0x257201dc03b0d26) (w 0x18e4a78881180a 0x1e8c0c8816b0041 0x1a42010c02b1202 0x28a010c0210076)))) (q (q (q (w 0x369c486403b9582 0x240c00686fc8117 0x8601089370056 0x69c3ba402b867a) (w 0x4052051c02117de 0x29601089eb0ea6 0x2a042f180b50395 0x92c17c84230592)) (q (w 0x178c3a586910042 0x35c2055c0210846 0x31643bd40c797ca 0x16c45d1855b012e) (w 0x32601081710712 0xd842308c331acd 0x82068c02111de 0xbb401040d785d6))) (q (q (w 0x3e61c1802081b3 0x8207dc3810041 0x92c01040ff848e 0x58651d802082af) (w 0x820b3c17f0041 0x5c4010416b82fa 0x5d60bd802082e3 0x820bbc1770041)) (q (w 0x5b4010417b86aa 0x5960b2802082db 0x820b9c1730041 0xd64010416982d2) (w 0x5fe1ae802082fb 0x820c0c35f0041 0xe24010418586b6 0x6661b080208323))))) (q (q (q (q (w 0xb9a0d7c02b0479 0xac17241b38056 0x79e11f802083c3 0x820f9c2490041) (w 0xbbc010420985e6 0x8461a780208417 0x8210dc3530041 0x2cc4010422795b2)) (q (w 0x8ee22480208467 0x8211eca810041 0x154c010423f95aa 0x91e5cb8020848b) (w 0x82124c99b0041 0x1f24010424b9906 0x9462418020849b 0x8211cc02b0471))) (q (q (w 0xac6ab4253995a 0x966248802084af 0x82136cd470041 0x2bdc01042798946) (w 0xa2e7f180208503 0x8214dc51d0041 0x23dc01042a19b2e 0xad618280208547)) (q (w 0x8215bc4eb0041 0x3b401042bb9c56 0xaf6712802081db 0x3a1a15fcd490041) (w 0x392c01042c98056 0xb666af802085af 0x8216fc5230041 0xac1bf42e39642)))) (q (q (q (w 0xb9e782802085cb 0x82175ce710041 0x154401042ed9752 0xbce2aa802085df) (w 0x82178c2f10041 0x15c401041098212 0xc16721802085eb 0x82186c5730041)) (q (w 0x18f401043118af6 0xc962c38020863b 0x20219bcedf0041 0x162401040818056) (w 0xcfe2d48020867b 0x821a2cf5f0041 0x2d6c01043478d66 0xd362e080208697))) (q (q (w 0x821a7c5cd0041 0x2eec01043539666 0xd5e7c5802086ab 0x821acc64d0041) (w 0x2f54010435b8bb6 0xd7e3f9802086bb 0x40a21b0c5f30041 0x7401043658056)) (q (w 0xd9e32f8020803b 0x821b4c60d0041 0xab401043018602 0xdae2188020855b) (w 0x821b9c52b0041 0x405401043798a7e 0xe063e3802086ff 0x821c1c6270041))))))) (q (q (q (q (q (q (w 0x2e8c010438991d6 0xef66388020875f 0x821e4c61f0041 0xac46743d98c5e) (w 0xf9e319802087bb 0x821f9cb870041 0x178c01043f597de 0x100e30b802087f3)) (q (w 0x82204cbc90041 0x2d1c010440b97ea 0x106e4e980208827 0x82078c0f10041) (w 0xbe4010407380e6 0x1096015894885f3 0x82218c6610041 0x21bc0104047808e))) (q (q (w 0xce01980208867 0x821a8c3510041 0x1a2c0104147828e 0x10f64778020886b) (w 0x82224c6a30041 0x188c010445d9422 0x11de368802088c3 0x820eac1d50041)) (q (w 0x2ec01044838daa 0x7160e280208177 0x82242ceff0041 0x1bc401044918c96) (w 0x93e1278020892b 0x8224fc8590041 0x4340104385870a 0x5be015816e821b)))) (q (q (q (w 0x82189c02b0625 0xac00f40218dc6 0x9ce0158272803f 0x982134c02b04d1) (w 0xac12e42618056 0x128e01586cc84bb 0x42015c02b0425 0x90441a4011886e)) (q (w 0x285432d42139226 0x90608880dd01be 0x10f414dc29b0021 0x1ecc0a1807d086f) (w 0x62c4ab44a98ff6 0x228a0c5c99d1116 0x199435f44b190ae 0x156c547809719e6))) (q (q (w 0x25e0b88191075e 0xb541d7c11b0795 0x24241ee888485ab 0x244c1ee888c8967) (w 0x1b0404b84b305aa 0xddc13281de85ab 0x21cc16e8ac50a12 0x229445184f5178e)) (q (w 0x25c16a88ad1126 0x21ea04bc0a5083e 0x24420efc9170e0e 0xf2c08d89171b5e) (w 0x9ca132cc1b1736 0x2684139c7fb0236 0x244c46c89851326 0x25ea16ac6c11426))))) (q (q (q (q (w 0x25cc4b788cb04e6 0x1b0450982651212 0x11d46b784b284e7 0x101c1df846f02e2) (w 0x63c05a82d504e6 0x29436082ad096e 0x25c0f9822d083e 0x46c1e584b2812f)) (q (w 0x9ce360880b096e 0x9ca156c2c50cf9 0x9ce20f80970192 0x227c458838d1155) (w 0x8b428a83af114a 0x25ec00f87fa871b 0x228c4b988cb129e 0x1b044058a13071a))) (q (q (w 0x29420f809704e6 0x12cc2548230803f 0xa8c3608a13096e 0x10da04bc01f083e) (w 0x77c45c8171016a 0x12a427a41df8006 0x2db429a82e303be 0x12a445141df8a02)) (q (w 0x1eb450981df1212 0x7c20f89eb0d82 0x14041d541df812e 0x8c6456889f1152) (w 0x5fa031c7a900c5 0x27ac3a982738fce 0x5c43fd84b0871b 0x202c509838d0286)))) (q (q (q (w 0x7c0ef80970d82 0x25e7fc8184803f 0xcc23b848502d6 0x7cc26041df83e6) (w 0x13c1e5c0090757 0xc9e193832c87bb 0x49c5f58da7076d 0x5ec10d83270206)) (q (w 0x80c0f383dd0286 0x31247b54127809e 0x5c41dc80630316 0x27ac406812707ba) (w 0x25ca031c691003a 0x306c4ff89751c9a 0x77c031894f0d22 0x18e00f801d014a))) (q (q (w 0x121409e816b0331 0x35ba093c0030066 0x80c7ed80a1080a 0x39344ba418b809e) (w 0x27fc0c58973129e 0x49c348801d1836 0x7e052801f00c6 0x35b2031cfd30c9d)) (q (w 0x1e8429840a58a02 0x155c2b0842d1fa6 0x49e0f9815701f2 0x285448b86710ca9) (w 0x13bc46b813a8317 0x19b20efc0b5097e 0x77c00584b90d0a 0x1ac47f241df80c6)))))) (q (q (q (q (q (w 0x1a0c2b08fd308d2 0x11941568dd6864f 0x129433683270ace 0x1eb40b8821b014a) (w 0x77c4f28c0713d6 0x7cc04b816b031e 0x7c0ea87e3083e 0x123c48441df82ae)) (q (w 0x50c3608a1303be 0x269c12341df812e 0x46c18c424781ea 0x198c12389091146) (w 0xb4c00f847701ae 0x31bc6b7424783be 0x2cbc0eb85dd0633 0xbdc10884ef1742))) (q (q (w 0xefc20e81570012 0x77c0bd8247016a 0xf52193c01f03aa 0xf2a1dbc97511ea) (w 0xedc193815702f6 0xb4c0ab822d048e 0x2102123c1df02f6 0x228c4b9894f1816)) (q (w 0x129468680a51212 0xc9415680631ace 0x5ec108824702c2 0x7c0ab81f303be) (w 0xd8c7dc83d880c7 0x2dea0efc17d0332 0x844514247877a 0x23343dc85671212)))) (q (q (q (w 0xa9c2328fd3048e 0x6641b1817107b2 0x199c1a2402182fa 0x7ec0398f4d0576) (w 0x198c1e1829d1fb2 0x107c01080d90412 0x18c00f81d50156 0x167c23386f68043)) (q (w 0x198c00a80110a66 0x34421e819901ea 0x1262055c1d507ea 0x3461538011042e) (w 0x2ac10bcfed05bd 0x860108063003e 0x12e43d0832f154d 0x73c033824d0a62))) (q (q (w 0x9647d1859f03f6 0x198c1e1829d1fb2 0x840ef80d90412 0x8600f81d500c6) (w 0x18e458903910e5 0xd1c1f3874b0389 0xcb2033c157069e 0xad40e981470406)) (q (w 0xadc0be82470722 0x59c0b582df0dea 0x55c2a2835900ce 0xcc7fc82ee80cf) (w 0xafc26040ab8042 0x155c0f98127085a 0x3641c0829c81b3 0xcb2093c067091a))))) (q (q (q (q (w 0xd546eb836d03f2 0x79c0f984c10416 0x25ea0a3c12700ce 0x81416988f5169e) (w 0x49c0a38199053a 0x49e0338a8d0672 0x3f4c15b8fbd0309 0x1a4409382a70dea)) (q (w 0x8400f80ab024f 0x6840ee836c8157 0x13ec0cd832d00fa 0x79c0bd84770406) (w 0x1b0450981431fb2 0x8403380ab02d6 0xf9200fcfed003e 0x2a14344402181ae))) (q (q (w 0x89448b4067816a 0xa9c22d40ab921e 0xd94562884103c6 0x25dc4b788cb200a) (w 0x51e20f839d1212 0x210c41e84ed0431 0x268c4178835107e 0x27ac3d686c1055a)) (q (w 0x120c19281d903f6 0x5ee4f582dd1ff2 0x68c2b487850149 0x244c4ac826b1f4e) (w 0x23644c288ad12d2 0x284c20f801f02f6 0x301c4f587ad0d82 0xe8a052c14713ca)))) (q (q (q (w 0x9ac4d6829f0606 0x25cc4848bc7004a 0x33c43608a13138a 0xc2c4f586070ffa) (w 0x25d44af8e59206e 0x2944bb88a3129e 0x51c00f822d02ae 0x111416a4025871a)) (q (w 0x296012841f096e 0x6640e480b50535 0x11ba0a3c249087a 0x210423a836b08be) (w 0x26ec4bd90050fd2 0x55c052897512ee 0x107c00f82f9028e 0xb2c4a84147804a))) (q (q (w 0x8b40ab8dba82f7 0x940a380a5071a 0x46c4284025803e 0x244a052cbeb0a02) (w 0x50c25b80a50ff6 0x29601286c11426 0xdfa0a3cb7304f1 0x33401241c5938a)) (q (w 0x9605288a31212 0x2964f4811b0425 0x2fac3d28fcf0dd1 0x20042f241cf93ca) (w 0xc041ae859d0022 0x7660ab8b7b0c26 0x77e36089c50835 0x21ec4838ac10c59)))))))) (q (q (q (q (q (q (w 0x32142518bda83f3 0x8b4545860101aa 0xae418e806708d2 0x98c4e28743054e) (w 0x2f1c3608ac506c6 0x25bc46589751082 0xe7448488a312e6 0x77c05482f9003e)) (q (w 0x1f0456941fb804a 0x3ba42458a4b07d2 0x2b141ca85850ce2 0x25944b3896d107e) (w 0x1b044e288c712c2 0x306c4ff89eb0ffa 0x3c6447082e4840b 0x1f42cd86710606))) (q (q (w 0x171c28c820f0d36 0xa9c1318d451bae 0x2714104cac5072a 0x8144f587fd0d82) (w 0x113a102c1d50152 0x1aa43048ccb07d2 0x22c45a98b05202e 0x22a445588a11b36)) (q (w 0x20344ff8893114a 0x306c10287ad0ffa 0x77c0fd802513d6 0x3ba43694205803e) (w 0x142436489c5195e 0x121c360860b0a1a 0x20d413b86791a82 0x242c4888907122e)))) (q (q (q (w 0x940548205116e 0x81600f81df03f6 0x19c1868d4b16d9 0x2b141ca82a706c6) (w 0x27ac3d686c1138a 0x7c0ef81fb05f2 0xb4c0c24205840a 0x23d433886570417)) (q (w 0xa9c033849505d6 0x2f1c56283631a5a 0x2a3419c897b05f2 0x77c00f81fb040a) (w 0xe4c6658a4a83f7 0x259c4b683950b0a 0x2534463896112ca 0x1eb436089c5120e))) (q (q (w 0x81660d89ff13d6 0x1b044e281d50411 0x75610289eb0ffa 0x2c141c98ccb0dcd) (w 0x229445488b1113e 0x940ea88991126 0x306c4ff89eb0f5a 0x77c0fd801f073a)) (q (w 0x7a40d98316804b 0x9a452587370222 0xe541c98caf178a 0x231c4b0896512da) (w 0x1b043a189c5129a 0x9820d9c9eb0f5a 0x3e9c2b489ad076a 0x265c4ce895d081e))))) (q (q (q (q (w 0x1b043a188e1131a 0x98c3a289eb0f5a 0x1b044e28ac5072a 0xec48341b38366) (w 0x2db20d9c1b30077 0x1eb401281b31b36 0x7ec00f839d13d6 0x46c130402583be)) (q (w 0x9ac13182391462 0x1d0c5cd8ac50346 0x1b0460d89ad1426 0x253c4ba8bc71cb2) (w 0x25cc4b788cb12be 0x7c01289091146 0x2fa012c1df03f6 0x8a413c41a38066))) (q (q (w 0x1f41b941b38346 0x1d2c21882e71e32 0x2c4c257832a83ab 0xd8c0ea836912f6) (w 0x1214175817d110a 0x9401983490212 0x257c451874b02ae 0x2de42484109803e)) (q (w 0x6cc0848279028e 0x1a44012801f0e96 0x3c644424109804a 0x4f40c9810d00fa) (w 0x6620d9c95f0066 0xb4c0d981f30c36 0x25cc5468339060e 0x8520d9c97512be)))) (q (q (q (w 0x1ccc1d985410c12 0xfa425584b503c2 0x19c46578c970cae 0x271418a81b312f6) (w 0x27fc4f587fd0d82 0x25cc54683391836 0x23d44ba895f12de 0x7c08481a31146)) (q (w 0x3a8c4a641b3804a 0x75600e8c1b13fe 0x5540f4c5010cd1 0x740bd8c1b1736) (w 0xb0a0aac9eb0fca 0x5560ea81550a02 0x5544548e4d113d 0x306c4ff86a1023a))) (q (q (w 0x3ce440b411d803a 0x4741c5815512ae 0x47600e89eb0f5a 0x5564a6858f107d) (w 0x21da0bdc8c303d1 0x1b0c36485390956 0x9ac2b489ad0a4e 0x5ec207862b1f4e)) (q (w 0x284c19d80f302aa 0x2e6c4f587ad0d82 0x5ee54683391836 0x6c0bd850109e5) (w 0x74a065c0bf0196 0x4720bdc16d02d2 0x424012801f0196 0xf4c2bb40cb8366)))))) (q (q (q (q (w 0x26b4135816f0122 0x25d447a8e59129e 0x32c451897312be 0x1b0460d8a131736) (w 0x1a4400f81090366 0x26c4238401f804a 0x14f4410402580a6 0x1cc058849080a7)) (q (w 0x3fb427d40738dae 0x133c01a840b02c2 0x5d403987e30006 0x117201ac01f083e) (w 0xbd433580b1031e 0x14d4081852f047e 0x1a542808d8d121a 0x5d4039803502ea))) (q (q (w 0x2192039c41f003e 0xd8c12f84830c72 0x107c5468bc7155a 0xf3c048c909003e) (w 0xd40398973129e 0x19a01ac01f02ea 0x2dc17c81931fda 0x19e0ef8035003e)) (q (w 0x6ac50182d3012d 0x1f9c24140738162 0x27ac3a9841f00e6 0x210412f8cfc80e7) (w 0xf3c4f280c3180e 0x25cc4af8975129e 0xd400f839d1212 0x7a05bc1df00ce)))) (q (q (q (w 0x6c4752407380e6 0x1cc0b285671626 0x2dc4f587ad041a 0xd600f8067006a) (w 0xf3c69681650121 0x25cc4a78bc712f6 0x7c03380b7006a 0x1f943fe806e806b)) (q (w 0x74027894f13d6 0xf240ba807f024e 0x344a033c035003e 0x133c08181251b4e) (w 0x1a440d1895f04ae 0x2c40d5406f8066 0x2202039c0bf0256 0x11a03fc94d00a6))) (q (q (w 0x3f6c0cd81b91fa6 0x11fc00e83510ca2 0x80c3488d6f00fe 0x5cc09e812b0162) (w 0x1cc0a1816502ee 0x1a5c64b401d80de 0x27fc2578c790b5a 0x25d460d86910b0a)) (w 0x1ce4b983cf12be 0x1bc00e894f067e 0x7601a801f00ce 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,14698537099),(2,1805962143481282566),(5,98967590600839),(8,810742502336348206),(10,98967590600851),(12,657604719695413264),(14,15436628014),(16,626470204061502298493289652339),(17,517972787932028935),(18,7261726632733512488302100442046562),(21,309519467896800624219152236578),(25,13893034119),(29,1135026965079400502),(31,8855491124144945102947),(33,206725098397800),(34,45084674809887),(35,453139555692417297216544383126),(37,128102769434758),(38,131953609588783),(39,1080990366688133217),(40,1441290985154633777),(41,517967289568698394),(42,2535578530763325079249585648762914),(43,29058523153),(47,15704891488),(48,7717969945),(49,138549069578270),(52,12987642866953648455777),(56,94018043199622),(57,8634112174269414506575),(58,175938840961259),(59,123323420671525002857275417),(60,37783175118555553999888475),(63,65894057930180428655345690),(64,264948488252807814147538649105),(67,29319698112943136233086993),(69,986372990990819350),(75,1458330),(77,247613398103517349160107237410),(78,10603954206),(80,79724190687278),(81,5801219808203854782019430184280078),(82,8855256889681630191630),(84,1085481321864765486),(85,623991299749592318643716669482),(87,76473450479741194271842498),(90,113809051148334),(92,5829819724262903169071),(93,1040426082593824814),(94,7600707155339020124207),(95,126456119214177),(96,37782621423459779884498959),(98,104580717454789895864975386),(99,5132043911671826842771677682745459),(100,1139531116073803933),(102,10402324511),(104,596741507128358065512420589594),(107,12148170899),(108,344405803063988872874142027239859283714094),(117,1058466322848080019),(118,12617703571),(119,83571273261116),(120,8043627186336402997391),(121,1053955572166901857),(123,50184320121860138040179832348880232454),(124,16980091061),(125,12685058205),(126,9298140897934140399704),(127,15772000427),(128,4381525416582241217224683948228744),(130,1080984317696565360),(133,131952066846832),(134,139100503122067),(138,51676050793307842338729817905243283503),(144,8670956116767846686742),(150,20605366676720917908702815054700265506),(151,131951998918686),(153,9335137998015014060238),(154,981897978934591585),(155,76473450479729094610018351),(156,626470506329990310133056618610),(157,116561924391106),(158,1035928529408180358),(159,1135020363647705166),(160,539789010622461610340595228698),(162,8892371099300633321518),(163,8670987648019868114990),(164,34760417793609768758427679),(166,32989040074766),(167,170427993604121),(168,111829918476949987696984103),(169,166042362306595),(170,981897978128900186),(171,15771983918),(173,8892285520461749043342),(174,62266837758503016538882063),(175,583942155996585595700527858608989173563398),(177,927825093034885175),(178,10671595675),(179,14698111115),(180,10537361555),(181,14698111123),(182,10537361547),(184,14698127515),(185,10671579283),(186,14698143899),(187,10671579275),(188,1058466319626756211),(189,873797844049551494),(190,12617924778),(191,12617859226),(192,103366039781530),(193,770195809891303502),(194,12617924762),(196,86446867058562759610523679),(197,916151800031929279537000103990),(198,7342541796896791240926692544692264),(199,986382336437338246),(200,16980091037),(203,56630151036942),(204,11946770586),(205,96768164479022),(207,203417369485362),(208,157232243359758),(210,104584702257691367454269459),(211,157240564899854),(212,131953609531423),(215,1342130966025822218),(218,13651725641505651310642),(221,481941791085027342),(226,238060039585838),(227,873792345753075846),(228,873796743799586950),(229,124804368777350),(230,14905419600110310195234),(231,8043600134496430841882),(232,873793445264703622),(233,873797843311214726),(236,9335137998014476812334),(238,16979836958),(240,1378131176279400466),(243,11611234350),(244,4243201550248355053599),(248,11142315362309238022189),(249,11476754478),(250,9335137998014544208066),(251,10847144912192706764806),(252,981884784794673206),(254,127004935774254),(255,114363102060679),(259,127004801294382),(261,12617728051),(264,12685041835),(267,986394982431809582),(268,1950149901203791894),(269,12684976283),(270,9298212941231439978587),(271,1085496718316118062),(272,8634112174264918368306),(273,10552618587334344171546),(275,87421577379930),(277,1085481322938622097),(280,8855473096555181645854),(281,12416622746),(283,16980033590),(285,128657021624367),(286,120410080436338),(287,120407194779790),(288,916146359717950851494646571027),(289,1585396276149215329),(290,1139534965237260402),(293,12617859219),(295,1139543212648317067),(296,9335106441476708581423),(297,120409141100703),(298,1053936882281431087),(300,873801693615439918),(301,8560329705973458714759),(302,262474420197709230964178378775),(306,5111746642254010252507226879377439),(307,3724368744993824600755777599792061485213171726),(309,1288079526508879883),(310,87421443268750),(312,4169432588351825379375),(313,21476229274),(317,1135037413930401981),(318,113813010571345),(319,1085494515199189038),(320,139103992914035),(325,129203757498414),(329,97318256042030),(330,97318255845422),(331,8892393609601316421777),(332,9335137978771412787357),(334,96768433111086),(335,21475762217),(336,120960977617053),(337,139102919147677),(338,995415927595483293),(345,32987429421078),(347,100617327837352),(350,8043694750227223527580),(351,120410080772243),(352,131953677353072),(354,97318121644078),(355,12987642854858214350926),(356,91284894117780385517895718),(359,797231703320035375),(360,16979337304),(363,139100369076378),(364,12147990675),(365,53331616178190),(367,8080547699380926505006),(369,120960977100914),(372,1139531664017686696),(374,120406120947827),(376,57128497300358411217584175),(377,626468389196880210121209200687),(379,819754100241612915),(383,111834936455230239596232720),(386,7158183477944901517446),(387,13651108587333000847410),(388,1085494517749325969),(389,58830449360938),(391,103371201177208933120147526),(392,7158129420455788986414),(393,1441320109661904914),(396,132506990739553),(399,19109822904840388723010964683852341270),(400,596758434119240261596547211430),(401,3858174576816157536475397603896128374485172230),(404,76473450479735145682714805),(408,1135026963334512688),(410,21475221521),(411,1135006074090520730),(412,3449203),(413,203424281813093),(414,1053940179675463727),(416,1950115267191627798),(417,1925315),(418,129207784521867),(421,846776797584769139),(422,71032730812568864195575854),(423,129204562903086),(425,120960977617055),(427,100616723710103),(429,9335106444225487724591),(430,139104060088490),(431,139099630723229),(432,1053945678844493871),(434,4206366610542943322146),(435,134704872505458),(439,1080977170870575134),(440,8855473083357954695190),(441,129203958825006),(442,1360130521329647633),(444,1053962723153567791),(449,8670789457197181001843),(450,1058445979601313907),(451,139104395567159),(452,120410617757855),(454,1392794),(455,226515570262041),(457,15054128499942016950351),(459,986341650613919766),(461,1035928530213453854),(462,2072673),(463,1058472370162098315),(464,1396172513025056793),(465,29922832695026112912244742),(469,579422134675010628176915095598),(470,7626470771035750198224399838314530),(471,120403033251871),(472,10201571443),(476,138548935024668),(478,139103456174248),(479,8080606260471344087182),(480,131953543487632),(481,98968060395688),(483,4612203991214515150879),(491,34760380900124920679956558),(496,8892371099300566212654),(497,8486439136441897910466),(498,76473413581726354863652979),(500,13873563895874768879689),(501,6937153599133337569513121891631159),(502,1062963870932803631),(503,7627057586651385411711178084065324),(505,846764151456030862),(506,819748601005752435),(507,56630755057686),(508,129207784521774),(509,1085497268072161425),(510,76473450479735146823565427),(512,100953940049995798590119950),(513,132506923581613),(514,131955220938833),(516,120409141166239),(518,103371644029684287965691983),(520,76473450457213299792085186),(521,1139510772894089331),(522,626470506329990310133056618611),(523,264949393471234821048244518918),(524,1139543212648005808),(527,15436529779),(530,16322417255883433553510406),(532,833263249386504239),(533,981897982156300426),(535,1053962173263995018),(537,139104395952301),(538,1058472915756965934),(542,12148097178),(544,113813212414094),(547,579418808837617502599097942063),(548,15772180526),(549,716157013214765191),(550,7584145505),(553,1049465718582886446),(554,16980517099),(555,8892380109248801128494),(558,120408470012063),(559,113809185431598),(560,8080520681630714650758),(561,1504245711217672206),(562,132503030603822),(566,932356183070220359),(571,873792345753042990),(573,8634058124470977789978),(578,873798945037435014),(580,1040428282355720238),(590,1085484072456175761),(591,9334876754598251790471),(593,282280554353289553171869614098),(595,481941791085035599),(598,563013182924087356),(603,16107421726),(606,1823976541990764550),(607,1085484072456282306),(608,70730241049186286936604787),(609,121510599155912),(610,810744701494034478),(611,981884784929341470),(618,1134993977985597470),(620,1777869),(621,1540294300586934294),(623,193529482362960),(624,1085460978416599086),(626,1058466323049865370),(627,517972787999858726),(628,1053958324973297819),(632,188022394601542),(635,188021991850006),(638,196828017057827),(642,1139543212715499617),(647,436893147474370577),(649,58830448975883),(652,128104447197230),(656,1558308699163549722),(658,247613398214215838445227622410),(659,1841990940500246534),(679,911196413060111146336152584222),(683,1139543211574403187),(684,235861419327585),(686,1139527816330846322),(688,98967590625448),(691,12987642848257789526113),(692,193520556695625),(694,43433863667734),(695,2332724721747644911244232848785414),(702,193520556802136),(703,193520556802128),(704,106394770266998495654314081),(712,1859767),(713,15705333875),(716,1040428280677720110),(718,124806650757288),(720,5906251798),(725,8634112168221362970671),(734,1896078670947606550),(737,369333656042594330),(744,9298240006267967348906),(745,13282160193960348811304),(748,1085481323140030609),(751,131957033337000),(754,1139543212648169641),(776,1040445324785672238),(780,9335137998013873062076),(782,193530221658209),(786,70730646661362233630933022),(794,8389402712),(797,12987642854854053462032),(808,1085458779393286190),(809,62569069307995462026018862),(812,131951059501103),(814,16443531378),(817,1085466478256726062),(827,819739254552182812),(828,68725987041368),(829,4169428075405744930830),(838,1747451636638908488),(839,1892466),(840,1499250),(858,70730204160229230425260170),(864,432),(865,1751918947952836614),(866,1035941727305842822),(867,9335043393282626437235),(869,1085496714423746606),(873,15089887040847405711394),(876,131951059410991),(877,3514655),(880,1040424983082360878),(885,9335115471219240435867),(887,3691372575),(889,7600882804521855770671),(890,132503030833198),(893,1085494517749325870),(894,12282019937),(896,3383583),(897,108206461377992323603292207),(902,8670956116774357254286),(906,11437499269896189689875),(907,139104396075105),(908,3186983),(910,3186987),(913,3449191),(914,114363102093451),(915,1080963976328003631),(916,463901001343385614),(917,76473450479741193466142865),(918,3547439),(920,3186995),(926,3691397151),(929,3547447),(930,8389402715),(931,2028471242300489109506482273075206),(933,15436898419),(944,1612350795918622790),(948,255045873156951779398740230154),(949,31738103172507353634668578),(954,711649014735487006),(955,8855364996965891448886),(958,14942425704640249831496),(959,3514703),(966,1139510767188885529),(967,1139543212312625357),(969,4612167953620597448730),(973,2028481148238765635688335702958102),(978,3514715),(981,1080944184179867760),(985,157233854013454),(986,23623114832),(992,15053106169082507141192),(994,14942074387581001416719),(1001,131955220398127),(1004,78618302996522),(1009,15705358563),(1011,2621629),(1013,14831853648),(1014,170436315242534),(1015,1080990368232030255),(1021,157233854013466),(1023,1747451634491187234),(1025,1080963973643624479),(1027,819742553087066140),(1028,579421831557904821953730363423),(1031,12322780866295170981919),(1032,120402764980251),(1033,2028377149487147582856308617043978),(1037,166029410197518),(1039,1139540462795399282),(1040,63228093358106),(1041,7018421895296153359916521843056666),(1049,8080444104493258334323),(1052,14351814606019314769930),(1058,106394770212929461669724257),(1071,4178627026309682143257812317814838),(1083,481935743771099215),(1095,7600878292668978028559),(1099,53332488454169),(1107,8892141388778314014750),(1114,14315123789751940145186),(1116,819735405792378934),(1122,927821796849270862),(1124,981864992377716826),(1126,29058629680),(1140,14905419600110645796898),(1144,916146359718113031114648567858),(1145,819754099772031030),(1146,1053968764360220768),(1150,1080963976328511511),(1151,1139543211641512051),(1158,986372987299758102),(1178,247603725516224686323537100806),(1182,76167713706561583562055768),(1185,385065),(1186,2028466290540331967985382945153030),(1187,103371201042077303523967031),(1193,927840490828922958),(1197,134702188298408),(1212,1139540460714754163),(1215,1035926881885814886),(1220,311),(1231,3691241486),(1233,131951999713310),(1238,50032745373715),(1242,3383655),(1248,9298244509318241714379),(1249,68727195058267),(1250,3547457),(1251,3547184),(1255,1135026963468754974),(1256,8043708243432174264408),(1266,428),(1268,2080555022),(1269,413),(1270,950360),(1274,6510280784),(1279,3481959),(1280,517972787932479526),(1282,26391433527310),(1286,1080951331475030105),(1287,16107307055),(1289,3547423),(1290,8634112154473641828406),(1292,11142297321521979711530),(1294,702640715096104976),(1295,21475762223),(1296,8855419025868775497821),(1304,109412029908202684592807978),(1306,206715904262229),(1308,927848736225615887),(1326,1139543212648317130),(1328,4612203985717024194620),(1332,3514721),(1335,24181431311148993462222862),(1336,3449143),(1348,1134987379708313724),(1349,80273610948704),(1350,420),(1352,436899747295887408),(1353,3481903),(1357,114363102478471),(1358,14765744323),(1359,3383607),(1361,7785349180),(1364,2914833287466688176150),(1368,3383639),(1371,925743),(1372,491568),(1374,463901001410535438),(1376,12214542390),(1378,48),(1383,9335115465721481019580),(1385,6510313552),(1391,8486186851289478258712),(1401,9664462895),(1402,1035947768780996691),(1405,8389001245),(1408,26390359621646),(1409,124807925784691),(1410,8633787858466026315806),(1411,1139543209493766259),(1413,981870487116439579),(1417,138553096110173),(1418,129206173802669),(1420,206716575572056),(1423,1040445877024571527),(1425,68727262117948),(1428,62129319903279),(1429,852056),(1441,6715263390866586460175),(1442,1139531664151781490),(1444,132506990542936),(1445,65288783363653115724300424),(1449,1134993975368638494),(1450,270242369075757070),(1452,12322861933837510909966),(1454,1666400589322010674),(1459,13208332681418425950255),(1462,23623114844),(1465,129207784136843),(1469,1139543212648317098),(1473,1085481323139833991),(1477,1139544862318485724),(1481,1053969871657287846),(1482,9298140883638006054972),(1485,3481963),(1486,8389550168),(1488,626470505739608931382236455027),(1498,3416427),(1499,62129319837744),(1503,27649875997),(1504,8634067138824709456076),(1506,21475860509),(1507,60),(1510,13356005721448725102666),(1517,170427993702431),(1523,7785480252),(1525,2080587798),(1526,856725237389638850566653460506),(1531,13960339651),(1537,416),(1538,68725987016733),(1539,3514711),(1540,986399379404505203),(1544,21476384816),(1548,932332544376094859),(1549,424),(1552,7584145496),(1554,3691397142),(1555,3691397145),(1557,4381495706021261461097490666356870),(1558,1396179110094872614),(1571,936862535235256395),(1573,132506990485703),(1582,117112015798416),(1599,70729761325728686972256298),(1600,9298244509318174605513),(1602,517973337956999210),(1603,14630469721),(1606,1139543212648169560),(1609,1040451366730063895),(1611,63779392733266),(1617,13208386732862775025702),(1620,86869203976222),(1623,21475860533),(1627,6510313532),(1631,13651153627726985224245),(1632,76171182131329593450250374),(1633,86867593101342),(1635,121510666248348),(1637,1612345298024587305),(1640,6715330999843625746571),(1644,1630397080533745738),(1646,873796744135131270),(1648,68727195009084),(1653,1085482423053713424),(1654,941366128016760879),(1655,1058470171944542378),(1658,11031603344631304355874),(1659,63779392602162),(1660,68727195009053),(1667,58639506901844915670564998),(1671,1035927976296177703),(1672,87421442850832),(1673,63228026224662),(1679,79171280052271),(1680,129207784546474),(1681,927828394320977935),(1686,85770296361021),(1690,1441238752647159838),(1691,6715330995445109481526),(1696,68725987041360),(1701,1135026963334570077),(1713,128657693171867),(1719,794704),(1734,6510313560),(1735,1139544862318485692),(1736,8634058098081557733406),(1741,9298140884736309698590),(1742,1058466322915647630),(1743,100065759404086),(1744,131957033410728),(1747,1245273),(1752,127004197142558),(1758,7600878300365559554063),(1764,13208386729564038815782),(1766,9298086833846011830353),(1767,7600761199081552486428),(1769,1080990368231456839),(1782,8855364983772758269967),(1784,1085481323139948679),(1787,824246153117777944),(1799,7600770212331275804806),(1821,12322906976431257542670),(1824,114363102224523),(1831,100066162573335),(1833,8486430115490425069607),(1838,8043483057952845250653),(1841,927841588460380186),(1844,69519064483545852848431127),(1847,932332544376094855),(1850,170427993604127),(1851,175929444237359),(1853,1288072927291629590),(1855,25840603807761),(1865,1058466873409659027),(1898,3547325),(1902,385041),(1910,30239925461018),(1911,1135020366264647741),(1924,53332421107737),(1933,30239791300639),(1935,981871590655615111),(1947,9298244509318241558704),(1954,108203104088588605979025455),(1957,932345738851205255),(1970,9298244509318174343337),(1973,16912449625),(1994,8855473083357954695207),(1995,851206721006551054),(1996,851274341038809102),(1999,76473450479741192996667580),(2000,347),(2008,15090877872901359730722),(2009,17044175241230),(2014,1548336),(2023,1558308699096301594),(2025,132503030800430),(2026,995415378242396298),(2028,7158129427602614665262),(2029,93469629595694),(2030,14315231909132372639788),(2036,107212048482320),(2037,1288055334031802385),(2038,177),(2041,14026547292),(2044,189),(2046,76473561187221736735260878),(2051,3691241498),(2052,2080587790),(2053,43433863667738),(2054,63779392675890),(2055,10551893420373029634070),(2057,1085497266461343889),(2064,12987070839973862924367),(2072,1040445326933418126),(2073,12683960337),(2076,1024029),(2077,463901001410535466),(2081,856725237389638863760793190426)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577855 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148200fc0c90545 0x5940a182271cba 0x20fa01ac17302ee 0x19e24088630362) (w 0xf92037c0a51345 0x117c03740918422 0x36440cb40a580fa 0x244405589128163)) (q (w 0x245c25689128157 0xf041c840b79222 0x6843fd888e8187 0xb4018828a8193) (w 0x32e69a88b08063 0x5fa084c3630415 0x49e1b1811d845a 0x2f1a0b0cfbd02f9))) (q (q (w 0x103c10e416f9dde 0x220a0c9c8211f9e 0x5bc0c9896d178a 0x1b044e289e50f4a) (w 0x68403e8fda82df 0x18920c9c9e50db6 0x12bc02241a396a6 0x301c1878c871582)) (q (w 0x14642ef404593ca 0x2d423885c507fe 0x16620d9c20707be 0x36845c941d5854e) (w 0xf7c05a8b1f03ae 0x7423b82f7040e 0x55c04841df82ae 0x79c04b81df01ae)))) (q (q (q (w 0x7ee5ed89088123 0xafc082840704c9 0x2e4c2e38042820b 0x7ec0828045078a) (w 0x1b044f587430ffa 0x2440ab84b7045a 0x79c06b856103fa 0x25c169821103be)) (q (w 0x79c0634043803a 0x79c01081570422 0x1302010c1570422 0x12dc0fd8069020a) (w 0x1b043a189e514d2 0x8b416980430042 0x55c04b821103e6 0xa72010c01d0d1e))) (q (q (w 0x10f41e140438b7e 0x8413940458826 0x11c2010c6c1138a 0xf7c05a85c508ae) (w 0x2d4c5f34069840e 0x16e40cd807d029a 0x55c1b18f370b8e 0x24242a68a608123)) (q (w 0x2d648b887b1582 0xc8432085b708e1 0xa4c1df841d04f6 0x31e0ab801d052a) (w 0x158416c80910169 0x79c0ab8593028a 0x1a423b80c706c6 0x7401081570b26))))) (q (q (q (q (w 0x32dc58582b28123 0x2d4661811b1626 0x158416c80b59626 0x164c1b181e7028a) (w 0x11dc0c2809102ae 0x5142b082d700d2 0x840ab8593003a 0x1a423b80d703ce)) (q (w 0x8400e81450ac2 0x2460ab859303ce 0xeaa063cfd31ec9 0x2024482410582ae) (w 0x52c3c94145922e 0x245c482890710f6 0x25ea0a5c8991222 0x22c40cdc96d03d2))) (q (q (w 0x96a0efc8e1131a 0x2db458541e98baa 0x46c10c8eed0f72 0x7f663f890683e7) (w 0xa640fe81f30139 0x11dc300820703d2 0xba406b86b90a6a 0xf8406c856112b6)) (q (w 0x79c1168021003a 0xb4c04881570b26 0x51206cc0970422 0x20441641f38e7a) (w 0x22ac4508d9b113e 0x61c0f988931146 0x11dc103865105a6 0x31c2b080d7020a)))) (q (q (q (w 0x25c0f3801d0042 0x2060ab809101b2 0x30944e2811b0195 0x414040814b0d82) (w 0x364063856101ae 0x74048809705a6 0x2060ab81e70042 0xf0a022c0450331)) (q (w 0x9fc1a7843d043e 0x246040801d0042 0x2d4c43985431645 0x66204bc8a11162) (w 0x114c79b40c78102 0x1140bf843d0cc6 0x7401080c704fe 0x7434780910102))) (q (q (w 0x242456083d68043 0x1694803890b120e 0x5ac0a184b708a2 0x55c2c981b308ee) (w 0x2082040c01d0042 0x24645088b10a86 0x31e4f286db0445 0x31c4d181d51589)) (q (w 0x50c00e816b08ee 0x2fb206cc0210102 0x1b6c3d280d91046 0x840a1808113ca) (w 0x398c031408182ae 0x19441f085611742 0x11dc103806903d2 0x50c00e817102d6)))))) (q (q (q (q (q (w 0x164c010821b03ce 0x2422031c08102ae 0x46c649887b00a6 0x2a40db405397d6) (w 0x164c034847702d2 0x8400e808102ae 0x11dc10381e880d3 0x2a600e81690532)) (q (w 0x1584054814300a5 0x79c00e806907c2 0x840ab85930102 0x3e845f6405380c6) (w 0x55c010814300a6 0x512029c06900c6 0x273c6544081a00e 0x14c0ef86710102))) (q (q (w 0x840a1806300d2 0x1f4020405382ae 0x2fac36d81030342 0x14c347404193ca) (w 0x72c1fc4053803a 0x18e211816b02ce 0x74c66081910695 0x6da034c16902da)) (q (w 0x1a407c801108be 0x7430880210826 0x2c0c239408180a6 0x92c07882bd0ca6) (w 0x204054c34d02fa 0x74308806300d2 0x30a040c0530042 0x3f6c14e845f04ea)))) (q (q (q (w 0x2a404085d10b7e 0x74308806300d2 0x532040c0530042 0x1dd40e4817d06c6) (w 0x5ac029815d1172 0x228a061c02102ce 0x10143da8909029a 0xd2c1b188cd0f72)) (q (w 0x8416f82a70782 0x81c7ed807d086a 0x204061801d00a6 0x3661e0834a8187) (w 0x12241628e0f06e5 0x5162df828a820b 0x51c1de814b81e2 0x20408280690186))) (q (q (w 0x41600e802100a6 0xd8c04b85bf0325 0x1a406181470286 0x7401080530102) (w 0x74034814b020a 0x204061814700a6 0x64406c40698042 0x1be1b1806e8103)) (q (w 0x1044508b532019 0x204037817d05a6 0x3f647ed807d0072 0x10d41038f1f0062) (w 0x7406180690012 0xc602980210286 0x184445c90070ee9 0x1a60ae80a28083))))) (q (q (q (q (w 0x31c5c9854f113d 0x81c7ed80390142 0x27ac36d87e500d2 0xb7c153804113ca) (w 0x50c00e816b02ce 0xe601880530042 0x104c07c80a50021 0x5b4020401186c6)) (q (w 0x242020c14302d2 0x4405b83b9200e 0x3fb412c401186c6 0xc401c80410022) (w 0x74010814300a6 0x840a188228023 0x27943d286db0072 0x1e945f680310022))) (q (q (w 0xc401c801113ca 0x762008c0210286 0x74c06840318826 0xe140b4816d0622) (w 0xe600e86110286 0x2a4020c3630169 0x184403180310072 0x7402980110042)) (q (w 0x184c1ae859c8063 0x1d4c608403996f6 0xb4c0fd40638e02 0x1eb42b3806302fa) (w 0x324382870114e2 0x33e42a688a280c7 0xe403188b110e6 0xb7c15384650dea)))) (q (q (q (w 0x9fc010814302e2 0xc400e80530022 0xe6209803880c7 0xc40318043028d) (w 0x10e00e802100a6 0x1a61988b130a41 0x10c2328e0f0289 0x840188063028e)) (q (w 0x1fda021c011003a 0x5f416981b5038a 0x3c7c365859d01f6 0x160c01c8043040e) (w 0x840188063028e 0x74029801104fe 0x74c0e880d08063 0x50c0b5816705be))) (q (q (w 0x131201cc01d0c22 0x722021c25901f2 0x5f4125863f0e4a 0x10c06880f906ba) (w 0x184413f81430826 0x10412c4063803a 0xc4400880630072 0x8400e80530c22)) (q (w 0xaf48188fda80df 0x3440bd804101e2 0xe4031806f0dea 0x4401081430c22) (w 0x8201cc01d00a6 0x10a020c053042e 0x4413f84131fda 0x5ba008c01d00a6))))))) (q (q (q (q (q (q (w 0x840a18fd902d2 0x10401c803100a6 0x743478fed0022 0x74a008c01d0d26) (w 0x2e52010c16b02ce 0x742018c97b1a5a 0x5dc00e81e70dc2 0xe3201cc01102e6)) (q (w 0x2ec01c80bb03ce 0x743478011003a 0xc5c7348c248023 0x4200eca8d14e2) (w 0x4bc4018039956e 0x9740d040418022 0xb4c0c0404393d2 0x18e67a82c880a7))) (q (q (w 0x1043098ff912f1 0x19d42e9869a80df 0x20e41d1850d0f96 0x17b44b9805d05a2) (w 0x68430082410bd6 0xa1c141897913d2 0x2b144c883630552 0x7b40f581e5072a)) (q (w 0x1d4c4f286db037a 0x306c5cd89eb0ffa 0x1760088a8d0672 0x23a418b82e10f89) (w 0x230a040c8d51302 0x165c203812d08e6 0x2804273830b078a 0x1f404a80810b0a)))) (q (q (q (w 0x306c54987291432 0x2065468a71185a 0xaac2738597082d 0x2af40218241022e) (w 0xce44f286db13d2 0x6fc5468a71185a 0x25e1428ac48123 0xa42040c0810122)) (q (w 0x23a408b84170f8a 0x2b14107831b05c2 0x25f44c8897f062e 0x174616808111a2) (w 0x2a4c3508629070e 0x445468a711836 0x18043f3897880bb 0x2464f58753190a))) (q (q (w 0x195a050c283138d 0x1433a87330626 0x9040148005882e 0x27ac3a9828513d2) (w 0x8d445b8a8d0672 0x16bc2e785b31222 0x2854360890b0142 0x271c4878c1b13fe)) (q (w 0x17448789110122 0x14a02ec0110d82 0x24418b8363045a 0x22644558bc703da) (w 0x2a34538805d1152 0x14e008804100de 0x7bc21c86c31fb9 0x2a4c1488c850616))))) (q (q (q (q (w 0x20e445a406f9836 0x10c616831b0112 0x1b6c470898d158a 0x7b45468a7113ca) (w 0x1b6c40d80428123 0x10e60d8a9313ca 0x7b41ca8109062d 0x27ac3a98a8d14e2)) (q (w 0x20e418d40a38022 0x230c6168ac5116a 0x2545468a7112a2 0xfc402a40a58112) (w 0x83c5ce869b00ab 0x265c4bf8671072a 0x1ff405188d112fa 0x14c31489eb0ea6))) (q (q (w 0x28e3a580410806 0xe5434d80550d39 0x1a6a02ac7530ffa 0x16c0d740a98b4e) (w 0x78432b80a90522 0xaa445a871d0e62 0x27a40d089c701b6 0x1b0448588b70bc2)) (q (w 0x27ac3fe89e50db6 0x2a3419c8c1b1526 0x11bc20389ac8153 0x304386849b120e) (w 0x32bc054807d1b7a 0x27ac76e8753106a 0x243c44c89170ce2 0x4405188b71216)))) (q (q (q (w 0xc7a051c0530082 0x4b411a822f1026 0x26742c28a011996 0x306c4ff88e1131a) (w 0x2a3453881ed185a 0x332c2cb81cc816b 0x8bc2c28f45097a 0x10c1208117046a)) (q (w 0x2a4c4f4881b0e52 0x30b419c8c1b13fe 0x2de5468a7103da 0x90406085970d35) (w 0x2a3419c89eb0ffa 0xc5c0e080b70ce2 0x2a3453880b50636 0xaac02a40b583da))) (q (q (w 0x265c05bc671158a 0x18a405a88d112fa 0x24d205dc01113d6 0xc2c011860b00b2) (w 0xc6a011c729190a 0x8c20b80598052 0x2d9c32b8c2d05c2 0x22c458281ed1996)) (q (w 0x22944548b531156 0x306c4ff80bb1126 0x44546833914e2 0x1aac21f87468047) (w 0x39421282fd19c2 0x7bc0148a008177 0x27a40d085130176 0x195c40689e50db6)))))) (q (q (q (q (q (w 0x27fc1f48a8d0672 0x2ee4f587fd1836 0x242417e87c119c1 0x23c04484250a4e) (w 0x195c1f480e50176 0x245c50a86711222 0x242c48788990316 0x27fc19c8023116e)) (q (w 0x27ac60d8a8d0ffa 0x14c02080110146 0x11d424d863a80a7 0x28e03e870d08e2) (w 0x264a061c22d0879 0x311c18540c7956e 0x2edc14483c508ea 0x306c4ff8ca30ec2))) (q (q (w 0xa1c3d940c980fa 0x1c52068c9e50db6 0xa4404487c51072 0x2a345498a7101a2) (w 0x2b1447488b51836 0x234402982fb0022 0x14c06188a912fa 0x34608887148187)) (q (w 0x16cc1e280a30149 0xaac15480d10746 0x23c0448083158a 0x10402982fb0086) (w 0x279453481ed0bc2 0x2a345388c1b13fe 0x11ba044c0110186 0x23e809849b0bea)))) (q (q (q (w 0x32c18b80fb0415 0x1d4c0f680530112 0x30c5468a7113d6 0xa9c81d40898022) (w 0x3e45bd8419045a 0x1d2c00880c30112 0xb22044c04100a6 0x1c3448340a38e3e)) (q (w 0x242403e8dbd00f2 0x178431482fb0152 0x19c400888991216 0x243c0208053122e) (w 0x312c0ad40a58112 0xa347cf807d1b7a 0x363c11682a70d0e 0x3e45bd86130832))) (q (q (w 0x22460d8a93014a 0x104029874b0022 0x22401180408113 0x8b43f681808047) (w 0x7b45468a712076 0xa420b40a581f2 0xc5c18d812d05c2 0x224c45288ab1402)) (q (w 0x1a8405282ab0102 0xbec06181ed0046 0x2245468a7100a6 0x9043b440238022) (w 0xa3c4f48235045e 0xce460d8a93140a 0x336421e4081951a 0x2d0c24d846f080e))))) (q (q (q (q (w 0x306c5cd807d1b7a 0x2ea052c9111132 0x245c052818b0ce2 0x242c45b8a8d0672) (w 0x244450a8899121e 0x17bc0508a00814b 0x11bc2388407078a 0x1f46de8b430936)) (q (w 0x2e6c36082fb0102 0x2264487890b1836 0x16ca040c911142a 0x144c25e87690052) (w 0x1b6c4f481a10482 0xce460d89ff13ca 0x4b42d940a1951a 0x23a40508287050a))) (q (q (w 0x29435080810552 0x243c44c8a151222 0x27fc01188b71216 0x4402080891836) (w 0x4022011c05305f6 0x170a029c0230286 0x367423883c515ea 0x1f404188470936)) (q (w 0x44805895500a6 0x302029c0230286 0x206041882f1086 0x2d9c0e185950181) (w 0x20424d8471078a 0x1784021807d0122 0x2fac0888c1b13fe 0x230c06040818022)))) (q (q (q (w 0x444040895d12a2 0x402c029804317d6 0x178401181430022 0x101c7e788a08087) (w 0x8c0a185ff19de 0x23c41640538e96 0x1ca415382af00fa 0x44029822d2076)) (q (w 0x5c406540539152 0x8b469085ff0856 0x1d2c0118b730e52 0x1e9402989eb0ea6) (w 0x10c00888a913ca 0xc5c17084bc8103 0x2340498ac511d2 0x30b4029889f0102))) (q (q (w 0x279454687a514e2 0x224c45288a903da 0x73a021c0110086 0x1f46ce846f080e) (w 0x20d436d849b0342 0x402c76e89e5120a 0x50c00880431132 0xac405140438046)) (q (w 0x2f1c40187c506f6 0x2a4c2f0809102a6 0x6845f581111836 0x7b40a189e50db6) (w 0x10c01180c70022 0xdec03140538022 0x30b473b82b1053e 0x22a445888ad03da)))))))) (q (q (q (q (q (q (q (w 0x17840298893114a 0x306c54989eb0ea6 0x440218a8d14e2 0x10e0088043009a) (w 0x12fc62587d908e1 0x3f5426e82a70276 0x1ae420c85290886 0x2974116821b0d7a)) (q (w 0x445bd8613049e 0x10c0d4804d8e96 0x1baa029c0230022 0x2dec3098a5d0436) (w 0x1d445640638266 0x14c4f58753143e 0x265a021c0430022 0x44468897d0182))) (q (q (w 0x50c4f286db0342 0x50c5f58241016a 0x440218a8d0672 0xb8420b40538046) (w 0x1ca43388ccb0cae 0x27fc5468339197e 0xa8426a40819836 0x1ac6b184e9085e)) (q (w 0x164040406b88ea 0x280454688a514e2 0x1ac238405983da 0x17ba035c4730882) (w 0x1ac44f8459012e 0x2c145cd805900fa 0x28041e28c1b1162 0x14c45481ed1156)))) (q (q (q (w 0x14e00880430046 0x25c02cc12d1401 0xa425e406b83da 0x23a418b831b05c2) (w 0x1cb4616806b051e 0x16411a86c10e86 0x229445581ed1402 0x1a8406688a91126)) (q (w 0x10c008802300a6 0x1ae15880c880a7 0x10bc5d083db0041 0x1e3c238846f01f2) (w 0x244c24d805d0e4a 0x24444878a1500d6 0x402c4828feb106a 0x8c0a181a100fa))) (q (q (w 0x10c00886c11426 0x16ca010c0531132 0xa1431b840708da 0x2ac3018bcd0512) (w 0x1c8c4f587e51226 0x28546018bb5151a 0x245c03e8911121e 0x17424d802480bb)) (q (w 0x20d4482807d0042 0x243c7f5900b0342 0x1c8c0298a151132 0x50c3608a8d1426) (w 0x8600880230086 0x1d0c18d82871589 0x401c0ce80110d82 0x960ee8023933e))))) (q (q (q (q (w 0x8da021c12f0021 0x1445804025804a 0x14e2b6801080a3 0x27ac4528893016d) (w 0x10e45880430c52 0x136a02ec4170521 0x10a035c96d1ed6 0x842d280110046)) (q (w 0x2b0458c4021804a 0x245c4f587fd0087 0x1a4c010c0250042 0x2061bb8394804b) (w 0x5246e9811304cd 0x25644c989e90342 0x54c55b89851bda 0x1b0436d877f0e5a))) (q (q (w 0x942f0801113ca 0x20c451836f0107 0x1a342848a348107 0x13c289801b0d86) (w 0x36c2b48693007e 0x27a48058a690ffa 0x26644f289eb05b6 0x23646f6895912ee)) (q (w 0x440108039130a 0x2ec64b403f8106 0x4401f812e8107 0x1dc1558fb0807f) (w 0x1c640fb805c80ef 0x3da02ec2ab116a 0x23a445a84bd0e32 0x195a044c81b0556)))) (q (q (q (w 0x78440782910bce 0x1743988029004e 0x6bc148405d916a 0x1c740008027011b) (w 0xaa406d88b50112 0x27943bf805c8003 0x1cb440d8a8d0672 0x2d72013c0950d82)) (q (w 0x27a406080e301c2 0x176546833917d6 0x22606e80df19ed 0xd8c2f282b70309) (w 0xa9c5378b5508ea 0x18c20a8407045a 0x100c0088a5d16f6 0x19cc04d408f8266))) (q (q (w 0x44c0af40918cea 0x402c4f281490232 0x263447083cf0ada 0x1d2c04a808f132e) (w 0xb5a049c5e10022 0x26e4a98097856e 0xb344bc8d231f2d 0x8b4153809b03ae)) (q (w 0x18c3098133082a 0x100c049895d16f6 0x943a5803f0042 0x1c26040938022) (w 0x50c1ad80bf0137 0xf4c50040a1a016 0xaac0378769082e 0x271c28980810552)))))) (q (q (q (q (q (w 0x25d44b988f5110a 0x271400f80a112de 0x1b0439680951036 0x2062b6900b01b6) (w 0x67c4e380910441 0x15a4003825105a6 0x279453480bf05b6 0x25440d8a8d0672)) (q (w 0x402c0a186c10e5a 0x64408e8a308143 0x25d44b98b0b12be 0x300c5da80810142) (w 0x44314900b0286 0x28041e980048103 0xaac289806f0506 0x26744e385850552))) (q (q (w 0x36c0408997131a 0x2542b6900b1036 0x1cb44e28629062a 0x4454683390d82) (w 0x195c33a8416800b 0x66450082d30052 0xaac037822d0506 0x50c06d85130552)) (q (w 0x1b044f481a1138e 0x2a3419c89e50db6 0xa1c02c40298b0a 0x1be5628059850a) (w 0x254446189570052 0x84049800512aa 0x94008803f0c52 0x271c6578000800b)))) (q (q (q (w 0x1cb440d89c512fa 0x36c1e782668003 0x25440d89e50efe 0x15b480586c10e5a) (w 0x1da438e808c8103 0x206c4e382a9116a 0xf4c212408d8e5a 0x165c2ca819f0b5a)) (q (w 0x32bc040826b011a 0x402c40d80db0002 0x1b6c18a80950ada 0x1b0439689c513ca) (w 0x4454683390e46 0x169c34c40018bc2 0x7845ae865709c6 0x22d402d87310522))) (q (q (w 0x1b6c0d089c7011a 0x27ac3fe872d13ca 0x27146578a8d0672 0x16e02e80890d82) (w 0x4fc02e80890182 0x44aa89511186 0x1a8400883150bc2 0x264401389c68003)) (q (w 0x402c06d86c112fa 0x161404140278ada 0x1b04396881b00b6 0x7bc212405b8ce2) (w 0x26040cf8dc90a26 0x9c02d85970b2a 0x206c06d8671195e 0x271404a856d2016))))) (q (q (q (q (w 0xce439186c10e5a 0x2240604027951a 0x230c09f805b00ba 0x4013895512a2) (w 0x4401280050d42 0x229a000c021062a 0x105469182cd012e 0x840318133011e)) (q (w 0x100c0088001113e 0x1601f80250e96 0xaac36983931145 0x2b1445288930552) (w 0x271400288b1195e 0x227c4f286c114d2 0x272002c0010022 0x325c2528bc10a6a))) (q (q (w 0x242013c8a9160a 0x224c451856905b6 0x227c4f28a69114a 0x1401f8557004e) (w 0x2b140088001004a 0x22a444f80050162 0x22c40378001004a 0x1445588a51126)) (q (w 0x401288a90022 0x78439887fe804f 0x32bc0d18c9701ca 0x271401386a10ce2) (w 0x22a400286c1160a 0x444988a5004a 0x601083150022 0xc002c4850679)))) (q (q (q (w 0x109c1a240278022 0x13c01c8976807f 0x40198021004a 0x23840cd404f8042) (w 0x7040e181b480bb 0xf8c2ec801480c7 0x5ac15f849b05e2 0x33bc362818f0172)) (q (w 0x100c00884230312 0x3f3a00ac03f0066 0x43405f895f1616 0x29745bd8407038e) (w 0x1be3a58033007e 0x18c4b980c100b5 0x4f402e80d5017e 0x2a3419c833b062a))) (q (q (w 0xfc019801500de 0x1b6c3a5804f0022 0x401289e50f4a 0x5ac09e40158042) (w 0x58201fc003004e 0xc1c2d5805905a6 0x25d44af805f0052 0x1a8405f88cb12e6)) (q (w 0x2a3419c833b0c52 0x270c4af40298066 0xa402e80bf11ea 0x2a3419c833b0066) (w 0x9400a8033007e 0x40108011009e 0x94019839a802b 0x601080150002))))))) (q (q (q (q (q (q (w 0x334200ac1c707e9 0xbcc010c1b10132 0x2f468340258022 0x3e640c240298022) (w 0x8b43ec403f88ba 0xd8c027c17f07e6 0xbdc0ed825480b3 0x2402dc33d07ea)) (q (w 0x44014833c80bb 0x1eac8108a8a8053 0x17e4648a89118a 0x60202cc0591571) (w 0xeb2031c1830392 0x2b1436c82a9141a 0x169455b89770ad2 0x29a400087ef0fa6))) (q (q (w 0x54c4f587fd13ca 0x1be00886c10e5a 0x3c0d880bd04d9 0x42c158804e8103) (w 0x84507404f80c6 0x445e38363009e 0x13e03784510002 0xd8c4b482d30811)) (q (w 0x344c5e38ab70e4e 0x39bc08181231b4e 0x4008806f009e 0x283c5068d8c809f) (w 0x59455b89771442 0x4008804f02ea 0x1b0476a8460809f 0x13c01c82c080df)))) (q (q (q (w 0x19640938a048107 0x6ac22586d900fa 0x400880830256 0x1a4c09e4083809e) (w 0x25a4510856e8113 0x25644c288d912ee 0x5940ba81430072 0x5dc0b980890036)) (q (w 0xcc000804f0106 0x20c0bb81730112 0x5200dc001009e 0xfb201cc3f51066) (w 0xdf457d86af0c02 0x2c4c56984751b9e 0x52027c9eb101a 0x4d2041c0010706))) (q (q (w 0x840d58131035a 0x41fa801500ca 0xdd442040398072 0xe41168021129e) (w 0x400883f5002a 0x102200ac6c10e5a 0xe541a9836301ea 0x1b046c689c50a6a)) (q (w 0x400a80811b4e 0x1c5c07e40398022 0x20400d8da70072 0xe60088001002a) (w 0x14d4219830905d1 0x3f419e802908ea 0xe41bc89f51b1a 0x20400d8da7001e))))) (q (q (q (q (w 0xa60088001002a 0x14d41f584a506a5 0xa6014841e8073 0xa4484806110c9) (w 0x400880150102 0xfec194800a802b 0x80412d400b859a 0x4dc16786410942)) (q (w 0x4420a841f0016 0x17dc21080ff0036 0x241fa8c090bea 0x6c4081808a8017) (w 0x373404340298896 0x1867b5895d109e 0x159c032c1ad0761 0xa403089e514d2))) (q (q (w 0x2c0048c09080e 0xa600a80010022 0x4cc30985b50631 0x369c07e40618036) (w 0x21c0d88844810f 0x4cc030874a810f 0xa44f28a69010e 0x4402d801b0002)) (q (w 0xa600a8009000e 0x2e7476e8d111b4d 0xa4008800b12f6 0x251a005c001002a) (w 0xdd442081b11b4e 0x27943608c070e5a 0x441fa822d0016 0x253c00a80090002)))) (q (q (q (w 0x2402d80291212 0x2e0088015000e 0x158419b80cf0bc9 0xbc413781ab0372) (w 0x4a4379808108ba 0x440448485060a 0x10a462e8100802b 0x6e42c885fb008e)) (q (w 0xff41408415026e 0x6c008801f0c26 0x211c0cb883c8053 0x14040a88698808f) (w 0xfc09f895505a6 0x11c1578b59051e 0x1cb43fe83390d26 0x1b044f58a8d0efe))) (q (q (w 0xb401b802913ca 0x30240d5840700fa 0x54004812b0896 0x6c000801102f2) (w 0x21142c040098016 0xb637e800a8053 0xa401bc5910265 0x4ac22589e514d2)) (q (w 0x6c0008009005a 0x5e400a40098016 0x2bca00ac01b0002 0x4400a812b0896) (w 0x5600580010012 0xdc4bd80650061 0x6c0008009002a 0x1bc17940098016)))))) (q (q (q (q (q (w 0x26c000801106f2 0x4400483790016 0x1bf4077897a802b 0x11840d58363024a) (w 0x26c1bc84c105da 0x40088379002a 0x253a00ac0090016 0xa634980bf00e6)) (q (w 0x12044238307107d 0x2a3419c88f101e6 0xce4478840100e6 0x1f44f28a8d0efe) (w 0x112c19e81ab05a6 0x1a4c01480070256 0x2400a80010022 0x8cc61540098016))) (q (q (w 0xe441dd84d903ae 0x6540dc81f50ac6 0x29c25d80e9162a 0x3ac2118e93057e) (w 0x3b2005c70d09ca 0xd8c30c40159ff2 0x29c09b8395092e 0x1b044e280150356)) (q (w 0x6c00480830022 0x1e441f40298002 0xabc0538841109e 0xcec00a80590356) (w 0x2c0148a8d0672 0x18a400080110106 0x2e2f080090036 0x18ea00ac1910c31)))) (q (q (q (w 0x29a44e28015066a 0x11d40dc89e50d82 0x48c01e81ff0456 0x37c40598e6f0e1a) (w 0x2400080110016 0x3374128400b8036 0x33b456240158022 0xfd472084751ade)) (q (w 0x240088015001e 0x9540bf400f8016 0x30641ca8363160e 0x240008011001e) (w 0x2c36089c50036 0xc66e833c801f 0x3fcc44240158022 0xf140d684711626))) (q (q (w 0x12bc03184f7015a 0xe54643836306fa 0x271422880430b7a 0x2a344f587fd0d82) (w 0x544f28c0700d6 0x3c00080090016 0xec2014c1310206 0x540358029023e)) (q (w 0x301c00480010206 0x56007800b13ca 0x130c15283331695 0x270464085d70096) (w 0xe241a98467083e 0xcf411d80d701ce 0x2c00d801100b6 0x6ac0538c19001e))))) (q (q (q (q (w 0xa60008009002a 0x4400c903300c5 0xb4c15782fe8033 0x2a3419c833d00b2) (w 0x640d580a71832 0x30640d580a70052 0x4008800f002a 0x3e005800908a2)) (q (w 0x2c007800700b9 0x1a4c1cf40078022 0x2e00081290112 0x1a4c50280bf1a3d) (w 0x1f40538199045a 0x2c60c81ab090a 0x24f2005c0010022 0xbcc54588c90a06))) (q (q (w 0x409480111bee 0x1b140368356801f 0x400780ad0d26 0x1c004800b004e) (w 0x3c60c8004801f 0x1c00080110016 0x240038f4b0012 0x115400d40058002)) (q (w 0x208415483ee800f 0x16940038b1300d2 0x50c00d86290022 0x279453487a502ca) (w 0x140ba89eb0ffa 0x40e444140078002 0x26589882112da 0x50c00d8007009a)))) (q (q (q (w 0x4002817502ca 0x369c1ce8946800f 0x11ea005c9e5180e 0x1b1c29a882102aa) (w 0x6c41ca836306c2 0x1b044e283870016 0x5bc4f287a52086 0x5cc0b281430022)) (q (w 0x400d800502ea 0x6c40274007800e 0xc46c68da71ed6 0x6c00880371626) (w 0x4002817502ca 0x5d401a400b800e 0x1fc2818066801f 0x11ec2bf857d1042))) (q (q (w 0x34a00ac9e514d2 0x274404f8049059a 0x1ec6b784750af2 0x10cc12a849f11fe) (w 0x5429a80c51a96 0x2c4f287a5001e 0x50c00d8011000e 0x140ba816502ee)) (q (w 0x1f9c56740078002 0x37c40268613163e 0x1ad2005c0010166 0x107c58f83df0926) (w 0x1b044e281770016 0x2400080b302ea 0x6c4f287a5001e 0x140ba81650286))))))))) (q (q (q (q (q (q (q (w 0x89a004c0070002 0x1c00480330282 0x5dc0ba816502e6 0x600080050286) (w 0x3b745e38a1d109d 0x1e0008690800b 0x142004c0010d1d 0x39ec04a87010ea6)) (q (w 0x25f403b89968017 0x216c03b8916801f 0x1b0200ac90b1212 0xaa401540198682) (w 0x22c40f6801b958a 0x14c3778904804f 0xc6a014c0111c9e 0x740f684a3020e))) (q (q (w 0x1d0c15480091152 0x1b044a18ac5178e 0x229444980110002 0x1a44014889910a6) (w 0x1e6c4b4401d8002 0xa40ba890c8053 0x21b44c288d911fa 0x2adc4ac891312ee)) (q (w 0xa600e80111b4e 0x2424687801b12f5 0x400888cb12de 0x1eb40e0800e805b) (w 0x2b1461283f70ea6 0x3e281810f13d6 0x7b439681f10055 0x21c443588690d82)))) (q (q (q (w 0x4007886710aa 0x7b4015400f8022 0x2154438886906f6 0x53a015cbc710ce) (w 0x2a7c43289091a1e 0xd8c29a87531522 0xa9c6c78b8b0732 0x4008813906ce)) (q (w 0x5d401480091b4e 0xf3c08a4031803a 0x21944a789730742 0x137a019c0010022) (w 0x26d4534857d0e06 0x17943a9875b08ea 0xd8c1de8535072a 0x160c32e8d8f1716))) (q (q (w 0x369c00080110266 0xcc01c857c806b 0x27ac3d685e11b4e 0x7400489e5180e) (w 0x5456240338a2a 0xc401988b7120a 0x444f587ad0ea6 0x13f43b58996802b)) (q (w 0x10ec26886a70606 0x2cac5b682a9058e 0x2b140168d6f13da 0x1c8c4f587ad178e) (w 0xd4018c011151a 0x5401480091b4e 0x216c3c680308067 0x369c00480150066))))) (q (q (q (q (w 0x6e40108254802b 0xe1c5e3836304a6 0x540ba8011003e 0x2552019c01d0052) (w 0xcc016800f02c6 0x3ff2007c0150012 0x19bc29a8ab1081a 0xe5455188970ea6)) (q (w 0x8fc0178446805b 0x34dc0108025093a 0xb41b182530372 0x1f8c48b801f048a) (w 0x216c484868f0c6a 0x5d41bc800f120a 0x446d380290002 0x343a007c01d002a))) (q (q (w 0xd841698317073a 0x1b045e3874306c6 0x44000868f070e 0x743478030803b) (w 0xe74018401d8002 0x3c00e89090d1e 0x40148da7002a 0x2adc47e8370801f)) (q (w 0x2b7a00ec011002b 0xb4c6128317021e 0x1d0c008838706c2 0x1c007401f8d82) (w 0x4348801c801f 0x1414451401d8012 0x3c2441f40218c26 0x96646849b1082)))) (q (q (q (w 0x94414849b1691 0x184c6d380211cfe 0x2400e80af1c9e 0x400786910022) (w 0x241c7848908804b 0x2422014c02310b6 0x43488023072e 0xe3c54f83a0805b)) (q (w 0xb442988991152 0x747278245097e 0x2401287e30022 0x369c000800f0d22) (w 0x9401484c6804b 0x302012c0010d22 0x27a45f585a101c6 0x22dc4858d9f122e))) (q (q (w 0x940088e4f0046 0x6a014c0010d22 0x400888a51126 0x22c40f6801b9132) (w 0xa444c802d9152 0x434880110012 0xe8426f4025804a 0x1d6c23a8a9f14d2)) (q (w 0x184c03a8b490ea6 0xa428288648053 0x2400886131b4e 0x1a440048011002a) (w 0x143c48440158002 0x184c41a8b4908ea 0x367c59489130e56 0x4400a885b121e)))))) (q (q (q (q (q (w 0x3c3488009004a 0xd8c00f400f8002 0x24007801d178e 0x367c1688908801f) (w 0x3e0008691001e 0x128a00ac9890741 0x25f446885a101ca 0x540878507184e)) (q (w 0xaac01580010022 0x45e38ac50552 0x560048011001e 0x2f1c41a837d100d) (w 0x3c00a89171dba 0x9400086910022 0x15b41a08954801f 0x343a00ac0110d82))) (q (q (w 0x64008401d8242 0x2c0404a8e528033 0x46c554401f9e36 0x4445689591f2a) (w 0x46c158801e804b 0x8c4451401f8022 0x7e0048025003e 0x36f415887770cf5)) (q (w 0x24244898905121e 0x7e0048011003e 0x25da012c11b0241 0x944b788cb06ca) (w 0x4008811b003a 0x22b42808b28803b 0x9c2014c8a31152 0x243c45c85c904fa)))) (q (q (q (w 0x744848ac11226 0x108c001823d0052 0x240008011003e 0x2408d8014803b) (w 0x22a40108026802b 0x400a8893114a 0x56004801d0022 0xa9c15782971069)) (q (w 0x184c40f8ac50022 0x217c48b401f8002 0x241448783cf003e 0x400a89091582) (w 0x5600e80090a2a 0x2a2c73f8ceb1535 0xc008811b004a 0xb40008423047a))) (q (q (w 0x540fa80090022 0x15c41a401f803a 0x90c54d87b90936 0x8f400f89091172) (w 0x7400a84230006 0x434880010022 0x7600c8972802b 0x10200fc03b1211)) (q (w 0x253a012c0010d22 0x1d4005875b0ab2 0x65a005c6130236 0x2b046c6900b0a36) (w 0x241c48789051b7a 0x24008800b1212 0x39d430e8d0e8017 0x1d4c3ad8a9f14d2))))) (q (q (q (q (w 0x2d22013c61300ea 0x21ec0c8855d097e 0x1af2014c6130002 0x2a441b18f9f198e) (w 0x184c01481870a7a 0x2b0448389090012 0xabc80988348053 0x2c0138029054e)) (q (w 0x5400486130022 0x2e0128021004a 0x25cc4b28745132d 0x7c00cc11b0032) (w 0x5600580150012 0x5444c8db10059 0x1c00080110016 0x36f40dd89048017))) (q (q (w 0x46c1d7801c802b 0x402a00fc009003b 0x24146c681971022 0x243c48480111b7a) (w 0x8600f8ac10012 0x9142088b831171 0x11d4489853505c6 0x35bc6108d8d106a)) (q (w 0x2b0401080031dba 0x400f8909121e 0x2400580110fc6 0x13c41e6877c8007) (w 0xa844e384a511d2 0x1d4c29a887b195e 0x1b046c68c05180e 0x243c56089e513d6)))) (q (q (q (w 0x22dc4858909122e 0x240088003003a 0x10442ec88f28007 0x11d42198b450aba) (w 0x540c889130a6a 0x7e42268b6d1ade 0x3b744f588350f5a 0x24244888907121e)) (q (w 0x2c00880010046 0x64000c0030012 0x19da001c0090006 0x245c76e8835177e) (w 0x4400089eb0006 0x1a940c64001801e 0xa0c1548bb500aa 0x27ac55b81e503da))) (q (q (w 0x6c5628bc71806 0x4445288931162 0xe7400588ab1132 0x600380011146) (w 0xe00081b1001d 0x2bca003c1ad001d 0x260088003073a 0x4400480070009)) (q (w 0x34000c0030002 0x161d480008007 0x2003c3a50001 0x5c00040098026) (w 0x361d380008017 0x2007c8bf0001 0x2c03840119272 0x2272009c0090006))))))) (q (q (q (q (q (w 0x429981432016 0x4497800d000a 0x1a4c8038902802b 0x444e85330286) (w 0x1eaa00bc005001a 0x240058003156e 0x21dc26685a08033 0x11e41e88525128a)) (q (w 0x38ec231815908fa 0x1dfc08d840f1f66 0x1e9460386db034a 0x6e008800f13ca) (w 0x1f47ed81e31ce9 0x240c36087430036 0x6422486931282 0x24bc44e80171266))) (q (q (w 0x4c00180010f56 0x200bc00b0012 0xd7c72e401b8686 0x24dc23f8ad300be) (w 0x2794534892f0f56 0x2400980170712 0x34002800b0006 0x1fac54e40178002)) (q (w 0x24ca00ec001126e 0x24dc23f801d094e 0x5c49f87ab125e 0x400c84491282) (w 0x5e00580030012 0x1f404284e11fd1 0xc0008017125e 0x69c29940198026)))) (q (q (q (w 0xfd200fc005001a 0x46c347900f0286 0x65c49f86931206 0x1b6c00a8933081e) (w 0x6c4a08a3913ca 0x4c005889d125e 0x50c02240158002 0x1a3c1e38fcf1296)) (q (w 0x11d449f86fb0d26 0x24cc2078e3b032e 0x1b6c3bf87a5003e 0x227400a801913ca) (w 0x24bc00b801b1282 0x252a00ac0010026 0x19e400bce5d06be 0x541c4893316da))) (q (q (w 0x24dc28089e514d2 0xc00480010026 0x5600680050016 0x24cc6a0801715a5) (w 0x2400989370712 0x14000800b0006 0x11d45fb4003801a 0xe00080150006)) (q (w 0x3400384730029 0x54003846a800b 0x22740004007801a 0x250400040038006) (w 0x1f400240098036 0x1e23a8006800b 0x46408984e30645 0x27a43d284ff1266))))) (q (w 0x27944fa801d15a6 0x24001800f126e 0x1c00280010022 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h43 h55 h59 h60 h61 h80 h95 h96 h107 h112 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577855 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,Z953,(R u98 Z1838 98),Z2753⟩,⟨⟨Z307,Z3949,Z307,Z307⟩,Z1129,Z2020,Z2997⟩,⟨⟨(R Z510 u66 66),Z4034,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1305 18),(R u60 (R u43 Z2229 43) 60),Z3460⟩,⟨⟨Z665,Z4143,Z665,Z665⟩,Z1532,(R (R Z2460 u16 16) u64 64),Z3689⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1000 82),Z1886,Z2800⟩,⟨⟨Z332,Z3971,Z332,Z332⟩,(R (R Z1179 u95 95) u119 119),(R Z2059 u112 112),Z3177⟩,⟨⟨Z541,Z4057,Z541,Z541⟩,(R u123 Z1376 123),(R Z2299 u61 61),Z3525⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4164,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3737⟩⟩,⟨⟨⟨Z139,(R Z3909 u112 112),Z139,Z139⟩,Z1052,(R u98 Z1932 98),Z2904⟩,⟨⟨Z353,Z3992,Z353,Z353⟩,Z1211,(R Z2114 u107 107),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z615,Z4094,Z615,Z615⟩,Z1453,Z2337,Z3578⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),Z2636,Z3784⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3928,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1083 18),(R Z1983 u55 55),(R u123 Z2942 123)⟩,⟨⟨(R u1 Z423 1),Z4015,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1251,(R u43 Z2171 43),Z3352⟩,⟨⟨Z645,Z4125,Z645,Z645⟩,(R (R Z1499 u95 95) u125 125),(R Z2377 u112 112),Z3632⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1794 u107 107),Z2700,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,Z964,Z1854,Z2761⟩,⟨⟨Z314,Z3955,Z314,Z314⟩,Z1141,Z2028,(R Z3013 u124 124)⟩,⟨⟨Z517,(R Z4041 u112 112),Z517,Z517⟩,(R u82 Z1323 82),(R u60 Z2235 60),Z3465⟩,⟨⟨Z680,Z4147,Z680,Z680⟩,Z1536,Z2512,Z3697⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3895,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1011 82),Z1898,Z2859⟩,⟨⟨Z336,Z3975,Z336,Z336⟩,(R u32 Z1184 32),(R u43 Z2067 43),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z550,Z4061,Z550,Z550⟩,(R u123 Z1383 123),Z2311,Z3540⟩,⟨(R u80 Z755 80),(R u98 (R u65 Z1694 65) 98),Z2604,Z3745⟩⟩,⟨⟨⟨Z173,Z3913,Z173,Z173⟩,Z1063,(R u98 Z1942 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z377 u16 16),Z3998,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1218,(R u34 Z2122 34),Z3321⟩,⟨⟨Z621,Z4098,Z621,Z621⟩,(R (R Z1470 u31 31) u61 61),Z2343,Z3594⟩,⟨(R u82 (R u65 Z864 65) 82),Z1752,(R u60 Z2652 60),Z3791⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3934,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),Z1991,(R u123 Z2953 123)⟩,⟨⟨(R u65 Z441 65),Z4020,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1262,(R u43 Z2181 43),Z3375⟩,⟨⟨Z650,Z4129,Z650,Z650⟩,(R u32 Z1503 32),(R u63 Z2390 63),Z3639⟩,⟨Z926,(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z971 18),Z1867,Z2779⟩,⟨⟨Z318,Z3960,Z318,Z318⟩,(R (R Z1155 u31 31) u55 55),Z2034,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z524,Z4045,Z524,Z524⟩,(R u82 Z1332 82),(R u60 Z2242 60),Z3491⟩,⟨⟨(R u80 Z700 80),Z4153,(R u80 Z700 80),(R u80 Z700 80)⟩,(R Z1552 u96 96),Z2538,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3899,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1032,Z1904,Z2878⟩,⟨⟨Z343,Z3980,Z343,Z343⟩,(R u32 Z1191 32),(R u43 Z2077 43),Z3220⟩,⟨⟨(R Z562 u107 107),Z4083,(R Z562 u107 107),(R Z562 u107 107)⟩,Z1428,(R (R Z2326 u111 111) u125 125),Z3553⟩,⟨(R u80 Z808 80),(R u34 Z1719 34),(R (R Z2619 u55 55) u59 59),Z3760⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3918,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1070,Z1958,Z2922⟩,⟨⟨(R u80 Z399 80),Z4005,(R u80 Z399 80),(R u80 Z399 80)⟩,(R Z1234 u96 96),(R u34 Z2134 34),Z3327⟩,⟨⟨Z628,Z4106,Z628,Z628⟩,Z1479,Z2354,Z3613⟩,⟨(R u82 Z902 82),(R u43 Z1764 43),(R u60 Z2664 60),Z3800⟩⟩,⟨⟨⟨Z262,Z3939,Z262,Z262⟩,(R u82 Z1108 82),(R (R Z2009 u111 111) u119 119),(R u60 Z2966 60)⟩,⟨⟨(R u65 Z449 65),(R Z4025 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1274,(R (R u43 Z2191 43) u59 59),Z3399⟩,⟨⟨Z654,(R Z4134 u112 112),Z654,Z654⟩,Z1508,(R u63 Z2398 63),Z3661⟩,⟨Z937,(R u34 Z1813 34),Z2732,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3879,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z986 18),Z1875,Z2787⟩,⟨⟨Z328,Z3964,Z328,Z328⟩,Z1167,Z2044,(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨(R u43 Z530 43),Z4052,(R u43 Z530 43),(R u43 Z530 43)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2283,Z3498⟩,⟨⟨Z722,Z4158,Z722,Z722⟩,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R u34 (R u18 Z2560 18) 34),Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3904,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1044,(R u34 Z1911 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z347,Z3984,Z347,Z347⟩,(R u32 Z1199 32),Z2096,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z574,Z4089,Z574,Z574⟩,(R (R Z1445 u96 96) u124 124),Z2331,Z3572⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R u98 Z1732 98),(R u123 Z2629 123),Z3764⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3922,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1075,Z1971,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z414 1),Z4009,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1242,(R u98 Z2154 98),Z3335⟩,⟨⟨Z633,Z4110,Z633,Z633⟩,(R (R Z1495 u95 95) u125 125),Z2364,Z3617⟩,⟨(R u82 Z909 82),Z1778,Z2692,Z3806⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3943,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1119 82),Z2014,(R u60 Z2977 60)⟩,⟨⟨Z478,Z4029,Z478,Z478⟩,Z1286,Z2223,Z3445⟩,⟨⟨Z659,(R Z4138 u112 112),Z659,Z659⟩,(R u32 Z1513 32),Z2446,Z3680⟩,⟨Z948,(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125),Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3861,(R u1 Z11 1),(R u1 Z11 1)⟩,Z960,(R u98 Z1839 98),Z2755⟩,⟨⟨Z308,Z3951,Z308,Z308⟩,Z1130,Z2021,Z2998⟩,⟨⟨Z512,Z4037,Z512,Z512⟩,(R u18 Z1306 18),(R u43 Z2230 43),Z3462⟩,⟨⟨Z666,Z4144,Z666,Z666⟩,Z1533,Z2488,Z3690⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1007 82),Z1892,Z2802⟩,⟨⟨Z333,(R Z3972 u112 112),Z333,Z333⟩,(R (R Z1180 u95 95) u119 119),(R Z2063 u112 112),Z3194⟩,⟨⟨Z543,Z4058,Z543,Z543⟩,(R u123 Z1377 123),(R Z2300 u61 61),Z3536⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z4166,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z3738⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3910,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1053,(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z363,Z3993,Z363,Z363⟩,Z1212,(R Z2116 u107 107),Z3317⟩,⟨⟨Z618,Z4095,Z618,Z618⟩,Z1455,Z2339,Z3579⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R Z1745 u66 66) 98),(R u123 Z2640 123),Z3786⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3930,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1087 18),(R Z1984 u55 55),Z2946⟩,⟨⟨(R u1 Z424 1),Z4016,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1254,(R u43 Z2174 43),Z3353⟩,⟨⟨Z646,Z4126,Z646,Z646⟩,Z1500,(R Z2381 u112 112),Z3633⟩,⟨Z917,(R Z1796 u107 107),Z2706,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,Z966,Z1855,Z2762⟩,⟨⟨Z315,Z3956,Z315,Z315⟩,(R (R Z1151 u31 31) u55 55),Z2029,(R Z3015 u124 124)⟩,⟨⟨Z518,Z4042,Z518,Z518⟩,(R u82 Z1325 82),Z2236,Z3467⟩,⟨⟨(R Z695 u16 16),Z4148,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1545,Z2513,Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3896,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1012 82),Z1900,Z2871⟩,⟨⟨Z340,Z3976,Z340,Z340⟩,(R u32 Z1187 32),Z2070,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z555,Z4062,Z555,Z555⟩,(R u123 Z1387 123),Z2320,Z3542⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u65 Z1695 65) 98),Z2610,Z3756⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3914,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1064,(R u98 Z1943 98),(R Z2911 u128 128)⟩,⟨⟨(R Z378 u16 16),(R Z3999 u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1224,(R u34 Z2125 34),Z3323⟩,⟨⟨Z622,Z4102,Z622,Z622⟩,(R (R Z1471 u31 31) u61 61),Z2344,Z3595⟩,⟨(R u82 (R u65 Z866 65) 82),Z1753,Z2653,Z3793⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3935,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1095 18),(R (R Z2005 u111 111) u119 119),(R u123 Z2954 123)⟩,⟨⟨(R u65 Z443 65),Z4021,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1267,(R u43 Z2183 43),Z3380⟩,⟨⟨Z651,Z4130,Z651,Z651⟩,(R u32 Z1504 32),(R u63 Z2392 63),Z3641⟩,⟨Z934,(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z973 18),Z1868,Z2781⟩,⟨⟨Z319,Z3961,Z319,Z319⟩,Z1156,Z2040,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u43 Z525 43),Z4046,(R u43 Z525 43),(R u43 Z525 43)⟩,(R u82 Z1334 82),(R (R (R Z2270 u107 107) u112 112) u124 124),Z3493⟩,⟨⟨(R u80 Z701 80),Z4154,(R u80 Z701 80),(R u80 Z701 80)⟩,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2539,Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3900,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,Z1905,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z344,Z3981,Z344,Z344⟩,Z1192,(R u43 Z2080 43),Z3222⟩,⟨⟨(R Z563 u107 107),Z4084,(R Z563 u107 107),(R Z563 u107 107)⟩,(R (R Z1442 u96 96) u124 124),(R (R Z2328 u111 111) u125 125),Z3559⟩,⟨(R u80 Z814 80),(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),Z3761⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3919,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1071,Z1959,Z2932⟩,⟨⟨Z402,Z4006,Z402,Z402⟩,Z1235,(R u34 Z2137 34),Z3328⟩,⟨⟨Z630,Z4107,Z630,Z630⟩,Z1481,Z2361,Z3614⟩,⟨(R u82 Z903 82),Z1765,Z2670,Z3801⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3940,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1109 82),(R (R Z2010 u111 111) u119 119),(R u60 Z2968 60)⟩,⟨⟨(R u65 Z450 65),Z4026,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1280,(R (R u43 Z2193 43) u59 59),Z3417⟩,⟨⟨Z656,(R Z4135 u112 112),Z656,Z656⟩,Z1509,(R u63 (R u43 Z2399 43) 63),Z3665⟩,⟨Z938,(R u34 Z1814 34),Z2733,Z3835⟩⟩⟩,⟨⟨⟨⟨Z88,Z3880,Z88,Z88⟩,(R u82 Z997 82),Z1877,Z2788⟩,⟨⟨Z329,Z3965,Z329,Z329⟩,(R Z1176 u95 95),Z2047,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u43 Z531 43),Z4053,(R u43 Z531 43),(R u43 Z531 43)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2285,Z3505⟩,⟨⟨Z724,Z4159,Z724,Z724⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3905,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1046,(R u34 Z1916 34),Z2897⟩,⟨⟨Z348,Z3985,Z348,Z348⟩,(R u32 Z1200 32),Z2097,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4090,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R (R Z1446 u96 96) u124 124),Z2332,Z3574⟩,⟨Z830,(R u98 Z1735 98),Z2630,Z3765⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3923,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1076,(R Z1979 u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4010,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1245,(R u98 Z2157 98),Z3337⟩,⟨⟨Z634,Z4111,Z634,Z634⟩,(R (R Z1496 u95 95) u125 125),Z2365,Z3618⟩,⟨(R u82 Z910 82),Z1779,(R Z2695 u124 124),Z3810⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3944,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1120 82),Z2016,(R u60 Z2978 60)⟩,⟨⟨(R Z483 u2 2),Z4030,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1288,(R u43 Z2224 43),Z3451⟩,⟨⟨Z660,(R Z4140 u112 112),Z660,Z660⟩,(R u32 Z1515 32),(R Z2456 u64 64),Z3683⟩,⟨Z949,(R u98 Z1829 98),(R (R Z2748 u119 119) u125 125),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3863,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z961,(R u98 Z1841 98),Z2756⟩,⟨⟨Z309,(R Z3952 u112 112),Z309,Z309⟩,Z1132,Z2025,Z3001⟩,⟨⟨Z513,Z4038,Z513,Z513⟩,(R u82 Z1316 82),(R u60 (R u43 Z2231 43) 60),Z3463⟩,⟨⟨Z669,Z4145,Z669,Z669⟩,Z1534,Z2499,Z3691⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3885,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1008 82),Z1893,Z2804⟩,⟨⟨Z334,Z3973,Z334,Z334⟩,(R (R Z1181 u95 95) u119 119),Z2064,Z3195⟩,⟨⟨Z544,Z4059,Z544,Z544⟩,Z1381,(R Z2302 u61 61),Z3538⟩,⟨(R Z750 u31 31),(R u98 (R u65 Z1689 65) 98),Z2594,Z3739⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3911,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1057,(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z369,Z3994,Z369,Z369⟩,Z1214,Z2117,Z3318⟩,⟨⟨Z619,Z4096,Z619,Z619⟩,Z1464,Z2341,Z3589⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,(R Z2643 u119 119),Z3787⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3931 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1088 18),Z1985,Z2948⟩,⟨⟨(R u1 Z426 1),Z4017,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1256,(R u43 Z2177 43),Z3359⟩,⟨⟨Z647,Z4127,Z647,Z647⟩,(R u32 Z1501 32),(R u63 Z2385 63),Z3635⟩,⟨Z922,Z1799,Z2707,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,Z967,Z1860,Z2776⟩,⟨⟨Z316,Z3957,Z316,Z316⟩,(R (R Z1153 u31 31) u55 55),Z2031,(R Z3017 u124 124)⟩,⟨⟨(R u43 Z519 43),Z4043,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u82 Z1329 82),(R u60 Z2240 60),Z3488⟩,⟨⟨(R Z697 u16 16),Z4151,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1546,Z2525,Z3704⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3897,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1023,Z1901,Z2872⟩,⟨⟨Z341,Z3977,Z341,Z341⟩,Z1189,Z2074,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z560 u107 107),Z4064,(R Z560 u107 107),(R Z560 u107 107)⟩,(R Z1388 u95 95),(R (R Z2323 u111 111) u125 125),Z3543⟩,⟨(R u80 Z804 80),(R u34 Z1714 34),(R (R Z2615 u55 55) u59 59),Z3758⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3915,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1065,(R u98 Z1948 98),Z2912⟩,⟨⟨Z386,(R Z4000 u112 112),Z386,Z386⟩,Z1227,(R u34 Z2128 34),Z3324⟩,⟨⟨Z624,Z4104,Z624,Z624⟩,(R (R Z1473 u31 31) u61 61),Z2345,Z3596⟩,⟨(R u18 (R Z900 u2 2) 18),(R u43 Z1754 43),(R u60 Z2655 60),Z3794⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3936,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1103 82),(R Z2006 u111 111),(R Z2963 u125 125)⟩,⟨⟨(R u65 Z446 65),Z4022,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1268,(R u43 Z2185 43),Z3382⟩,⟨⟨Z652,Z4132,Z652,Z652⟩,Z1506,(R u63 (R u43 Z2394 43) 63),Z3642⟩,⟨Z935,(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z982 18),Z1872,Z2782⟩,⟨⟨Z320,Z3962,Z320,Z320⟩,Z1158,Z2041,(R (R u123 (R Z3068 u107 107) 123) u124 124)⟩,⟨⟨(R u43 Z528 43),Z4047,(R u43 Z528 43),(R u43 Z528 43)⟩,Z1341,Z2276,Z3495⟩,⟨⟨(R u80 Z713 80),Z4155,(R u80 Z713 80),(R u80 Z713 80)⟩,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3901,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1039,(R u34 Z1906 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z345,Z3982,Z345,Z345⟩,(R u32 Z1196 32),Z2083,Z3223⟩,⟨⟨(R Z564 u107 107),(R Z4085 u112 112),(R Z564 u107 107),(R Z564 u107 107)⟩,(R (R Z1443 u96 96) u124 124),Z2329,Z3560⟩,⟨(R (R (R u80 Z826 80) u96 96) u112 112),(R u98 Z1730 98),(R u123 Z2622 123),Z3762⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3920,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1072,Z1962,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z406,Z4007,Z406,Z406⟩,Z1236,(R u98 Z2148 98),Z3331⟩,⟨⟨Z631,Z4108,Z631,Z631⟩,Z1490,Z2362,Z3615⟩,⟨(R u82 Z906 82),(R u43 Z1766 43),Z2679,Z3803⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3941,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1113 82),Z2011,(R u60 Z2969 60)⟩,⟨⟨(R u65 Z452 65),Z4027,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1282,(R (R u43 Z2195 43) u59 59),Z3437⟩,⟨⟨Z657,(R Z4136 u112 112),Z657,Z657⟩,Z1510,(R u63 (R u43 Z2401 43) 63),Z3668⟩,⟨Z940,(R u34 Z1815 34),Z2736,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z998 82),Z1880,Z2793⟩,⟨⟨Z330,Z3968,Z330,Z330⟩,(R (R Z1177 u95 95) u119 119),Z2053,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u43 Z532 43),Z4055,(R u43 Z532 43),(R u43 Z532 43)⟩,(R (R Z1367 u31 31) u59 59),Z2294,Z3517⟩,⟨⟨Z735,Z4161,Z735,Z735⟩,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98),Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3906,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1048,(R u34 Z1917 34),Z2898⟩,⟨⟨Z349,Z3986,Z349,Z349⟩,(R u32 Z1202 32),Z2109,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4091,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z1447,Z2333,Z3575⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),(R u123 Z2634 123),Z3773⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3924,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1077 18),Z1980,(R u123 Z2940 123)⟩,⟨⟨(R u1 Z420 1),Z4011,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1247,(R u98 Z2160 98),Z3339⟩,⟨⟨Z639,Z4113,Z639,Z639⟩,(R (R Z1497 u95 95) u125 125),Z2374,Z3619⟩,⟨(R u82 Z912 82),Z1782,(R Z2697 u124 124),Z3813⟩⟩,⟨⟨⟨Z300,Z3945,Z300,Z300⟩,(R u82 Z1121 82),Z2017,(R u60 Z2981 60)⟩,⟨⟨(R Z484 u2 2),Z4031,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1293 18),(R u60 (R u43 Z2226 43) 60),Z3452⟩,⟨⟨Z663,Z4141,Z663,Z663⟩,(R u32 Z1516 32),(R (R Z2458 u16 16) u64 64),Z3684⟩,⟨Z950,(R u98 Z1836 98),(R (R Z2750 u119 119) u125 125),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,Z962,Z1852,Z2757⟩,⟨⟨Z310,Z3953,Z310,Z310⟩,Z1135,Z2026,Z3010⟩,⟨⟨Z515,Z4040,Z515,Z515⟩,(R u82 Z1319 82),(R u60 (R u43 Z2233 43) 60),Z3464⟩,⟨⟨Z671,Z4146,Z671,Z671⟩,Z1535,Z2511,Z3692⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3886,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1009 82),Z1894,Z2805⟩,⟨⟨Z335,Z3974,Z335,Z335⟩,Z1182,(R u43 Z2065 43),Z3196⟩,⟨⟨Z546,Z4060,Z546,Z546⟩,(R u123 Z1382 123),Z2307,Z3539⟩,⟨(R u80 Z752 80),(R u98 (R u65 Z1692 65) 98),Z2598,Z3741⟩⟩,⟨⟨⟨Z172,Z3912,Z172,Z172⟩,Z1058,(R u98 Z1938 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z374 u16 16),Z3997,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1215,(R u34 Z2119 34),Z3319⟩,⟨⟨Z620,Z4097,Z620,Z620⟩,(R (R Z1469 u31 31) u61 61),Z2342,Z3591⟩,⟨(R u82 (R u65 Z862 65) 82),(R u43 Z1751 43),Z2647,Z3789⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3932,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1089 18),Z1988,(R u123 Z2952 123)⟩,⟨⟨(R u65 Z440 65),Z4018,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1260,(R u43 Z2179 43),Z3372⟩,⟨⟨Z648,Z4128,Z648,Z648⟩,(R u32 Z1502 32),(R u63 (R u43 Z2388 43) 63),Z3637⟩,⟨Z924,(R u34 Z1800 34),Z2719,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,Z970,Z1866,Z2778⟩,⟨⟨Z317,Z3958,Z317,Z317⟩,(R (R Z1154 u31 31) u55 55),Z2033,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u43 Z522 43),Z4044,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u82 Z1331 82),Z2241,Z3489⟩,⟨⟨(R u80 Z699 80),Z4152,(R u80 Z699 80),(R u80 Z699 80)⟩,(R Z1547 u96 96),Z2537,Z3706⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3898,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1027,Z1903,Z2875⟩,⟨⟨Z342,Z3978,Z342,Z342⟩,(R u32 Z1190 32),(R u43 Z2076 43),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z561 u107 107),Z4080,(R Z561 u107 107),(R Z561 u107 107)⟩,Z1423,(R (R Z2325 u111 111) u125 125),Z3546⟩,⟨(R u80 Z805 80),(R u34 Z1715 34),(R (R Z2616 u55 55) u59 59),Z3759⟩⟩,⟨⟨⟨Z194,Z3917,Z194,Z194⟩,Z1069,(R u98 Z1950 98),Z2920⟩,⟨⟨(R u80 Z388 80),Z4003,(R u80 Z388 80),(R u80 Z388 80)⟩,(R Z1229 u96 96),(R u34 Z2131 34),Z3325⟩,⟨⟨Z626,(R Z4105 u112 112),Z626,Z626⟩,Z1478,Z2351,Z3602⟩,⟨(R u82 Z901 82),(R u43 Z1763 43),(R u60 Z2656 60),Z3799⟩⟩,⟨⟨⟨Z244,Z3937,Z244,Z244⟩,(R u82 Z1107 82),(R (R Z2008 u111 111) u119 119),Z2965⟩,⟨⟨(R u65 Z447 65),Z4024,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1273,(R u43 Z2188 43),Z3397⟩,⟨⟨Z653,(R Z4133 u112 112),Z653,Z653⟩,Z1507,(R u63 Z2396 63),Z3651⟩,⟨Z936,(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z983 18),Z1874,Z2783⟩,⟨⟨Z323,Z3963,Z323,Z323⟩,Z1161,Z2043,(R u60 Z3085 60)⟩,⟨⟨Z529,Z4049,Z529,Z529⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2281,Z3496⟩,⟨⟨Z716,Z4157,Z716,Z716⟩,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1043,(R u34 Z1910 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z346,Z3983,Z346,Z346⟩,(R u32 Z1197 32),Z2089,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z565,(R Z4086 u112 112),Z565,Z565⟩,(R Z1444 u124 124),Z2330,Z3561⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),(R u98 Z1731 98),(R u123 Z2628 123),Z3763⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3921,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1074,Z1965,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),Z4008,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1239,(R u98 Z2151 98),Z3333⟩,⟨⟨Z632,Z4109,Z632,Z632⟩,(R Z1494 u95 95),Z2363,Z3616⟩,⟨(R u82 Z907 82),Z1769,Z2680,Z3805⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3942,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1115 82),Z2013,Z2972⟩,⟨⟨Z455,Z4028,Z455,Z455⟩,Z1285,(R (R u43 Z2196 43) u59 59),Z3439⟩,⟨⟨Z658,(R Z4137 u112 112),Z658,Z658⟩,(R u32 Z1512 32),(R u63 Z2402 63),Z3670⟩,⟨Z941,(R u98 Z1826 98),Z2745,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z999 82),Z1881,Z2794⟩,⟨⟨Z331,Z3969,Z331,Z331⟩,(R Z1178 u119 119),Z2056,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z539,(R Z4056 u112 112),Z539,Z539⟩,(R u123 Z1371 123),(R Z2297 u61 61),Z3524⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4162,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3908,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,(R u34 Z1922 34),Z2901⟩,⟨⟨Z352,Z3990,Z352,Z352⟩,Z1205,(R Z2112 u107 107),(R Z3228 u125 125)⟩,⟨⟨(R u80 Z597 80),Z4092,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1452,Z2335,Z3577⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R u123 Z2635 123),Z3774⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3927,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1082 18),(R Z1982 u55 55),(R u123 Z2941 123)⟩,⟨⟨(R u1 Z421 1),Z4012,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1248,(R u98 Z2161 98),Z3341⟩,⟨⟨Z643,(R Z4124 u112 112),Z643,Z643⟩,(R Z1498 u125 125),Z2375,Z3620⟩,⟨(R u82 Z914 82),Z1791,(R Z2699 u124 124),Z3816⟩⟩,⟨⟨⟨Z302,Z3948,Z302,Z302⟩,Z1126,Z2019,Z2990⟩,⟨⟨Z486,Z4033,Z486,Z486⟩,(R u18 Z1297 18),(R u43 Z2228 43),Z3456⟩,⟨⟨Z664,Z4142,Z664,Z664⟩,Z1525,(R (R Z2459 u16 16) u64 64),Z3686⟩,⟨Z951,(R u98 Z1837 98),(R (R Z2752 u119 119) u125 125),Z3859⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
