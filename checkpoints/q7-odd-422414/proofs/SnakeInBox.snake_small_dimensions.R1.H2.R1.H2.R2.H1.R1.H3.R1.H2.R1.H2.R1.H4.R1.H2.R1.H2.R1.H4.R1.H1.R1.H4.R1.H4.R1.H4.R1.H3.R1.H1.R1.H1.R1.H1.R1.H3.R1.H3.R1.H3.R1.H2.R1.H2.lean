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
private def s2577981 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13087473688) (lf 90119) (lf 90119)) (lf 96218610196615) (lf 15638143177) (lf 9298240007367613317292)) (node (node (lf 43433863536651) (lf 16241279011) (lf 43433863536651) (lf 43433863536651)) (lf 1433647) (lf 114912858316945) (lf 1711436585662906428)) (node (node (lf 1677910035) (lf 126458467762266) (lf 1677910035) (lf 1677910035)) (lf 4094074901) (lf 12765570287955625000986) (lf 3424567)) (node (lf 1286173) (lf 8389107741) (lf 57731273252903) (lf 3342701))) (node (node (node (lf 4764852231) (lf 13087506460) (lf 4764852231) (lf 4764852231)) (lf 12416524455) (lf 129206509461643) (lf 64329148555315)) (node (node (lf 96217938911367) (lf 138550143057966) (lf 96217938911367) (lf 96217938911367)) (lf 96768768655502) (lf 63227623530515) (lf 3285391)) (node (node (lf 100615582834823) (lf 131956831289446) (lf 100615582834823) (lf 100615582834823)) (lf 170427993702422) (lf 51133398229021) (lf 3178821)) (node (lf 10671579287) (lf 21475328048) (lf 7047274569) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 13087522846) (lf 40133852274697) (lf 40133852274697)) (lf 58827026554891) (lf 13758980237) (lf 2007157)) (node (node (lf 1812127763) (lf 12483076154) (lf 1812127763) (lf 1812127763)) (lf 97318524493969) (lf 16443416787) (lf 3490077)) (node (lf 32437673631771) (lf 1531963) (lf 16980353181) (lf 3277139)) (node (lf 1335331) (lf 1745097) (lf 1630362445917470762) (lf 3408255))) (node (node (node (lf 13624369291) (lf 1597475) (lf 13624369291) (lf 13624369291)) (lf 8633913991695749628042) (lf 114363102478534) (lf 9298262528114529304756)) (node (node (lf 1220629) (lf 15705071722) (lf 1220629) (lf 1220629)) (lf 63225610002451) (lf 1540282755513466950) (lf 3522857)) (node (lf 102814874558611) (lf 846779546229620890) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 1482925) (lf 127007486173319) (lf 68727060930637) (lf 119856431841296)))) (node (node (node (node (lf 1335431) (lf 15369175064) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 50033081294923) (lf 1657386792527921200)) (node (node (lf 43433863667727) (lf 100067235512366) (lf 43433863667727) (lf 43433863667727)) (lf 25841409253391) (lf 16174948559) (lf 139104127525053)) (node (node (lf 30238247673863) (lf 138553095848026) (lf 30238247673863) (lf 30238247673863)) (lf 12685058227) (lf 121510733439131) (lf 3391803)) (node (lf 10478164998020038606860) (lf 103916399599773) (lf 1612345298024710182) (lf 3441009))) (node (node (node (lf 10134560903) (lf 15369207836) (lf 10134560903) (lf 10134560903)) (lf 11879653513) (lf 8634058123378647646346) (lf 1666395641519685682)) (node (node (lf 6420178585566483398790) (lf 113261912113206) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3288719401) (lf 133605361361107) (lf 3416479)) (node (node (lf 819742003801809042) (lf 133056611369066) (lf 819742003801809042) (lf 819742003801809042)) (lf 12416639143) (lf 14832853197) (lf 3293509)) (node (lf 87421510402190) (lf 680003) (lf 108807456308923179341512744) (lf 3473785))) (node (node (node (lf 1812062219) (lf 15369224222) (lf 1812062219) (lf 1812062219)) (lf 102816082665643) (lf 15906611405) (lf 68727329415221)) (node (node (lf 5570256915) (lf 131953878499386) (lf 5570256915) (lf 5570256915)) (lf 132503030800529) (lf 14832803989) (lf 3440927)) (node (lf 50029725442059) (lf 1414163272303001642) (lf 778331) (lf 3424599)) (node (lf 811043) (lf 1876181) (lf 130307900334251) (lf 3539327))) (node (node (node (lf 918820095555379338) (lf 13825761358) (lf 918820095555379338) (lf 918820095555379338)) (lf 7315267629) (lf 113813011087502) (lf 1892535)) (node (node (lf 46731190542357) (lf 16241942642) (lf 46731190542357) (lf 46731190542357)) (lf 102816619602099) (lf 1540282755110715414) (lf 3359023)) (node (lf 120409073885339) (lf 4094124077) (lf 8929260084949279064226) (lf 3457383)) (node (lf 1368103) (lf 1035941177349128326) (lf 110016824881924623227781164) (lf 128652524994576)))) (node (node (node (node (lf 1597579) (lf 133051108442136) (lf 1597579) (lf 1597579)) (lf 8486322021408760414342) (lf 58829979607051) (lf 132507057856689)) (node (node (lf 96216999387271) (lf 113261375242286) (lf 96216999387271) (lf 96216999387271)) (lf 1360112928808026126) (lf 14027432081) (lf 139104060407996)) (node (node (lf 3691175955) (lf 15705350250) (lf 3691175955) (lf 3691175955)) (lf 12416622741) (lf 990912328639266970) (lf 3350935)) (node (lf 121508719730837) (lf 851282596235411612) (lf 15504007367) (lf 3359091))) (node (node (node (lf 11208351879) (lf 133051376877596) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123400) (lf 6241755211) (lf 16443662515)) (node (node (lf 44531361898505) (lf 126456051843126) (lf 44531361898505) (lf 44531361898505)) (lf 3288702993) (lf 1089987672217763986) (lf 3547567)) (node (node (lf 1261056275853262868) (lf 138554706460786) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 12282290327) (lf 121510733455517) (lf 3359055)) (node (lf 10671562897) (lf 1728707) (lf 132506789159081) (lf 3375485))) (node (node (node (lf 5033385995) (lf 133051511095326) (lf 5033385995) (lf 5033385995)) (lf 102816082649227) (lf 43435743043599) (lf 112434676543674628493180980)) (node (node (lf 14161191059) (lf 13826023502) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 5973368903) (lf 3178789)) (node (lf 32437673615371) (lf 103916399648939) (lf 778271) (lf 3359067)) (node (lf 1859747) (lf 6912860231) (lf 129758144512170) (lf 9663963152))) (node (node (node (lf 17043571204107) (lf 1335397) (lf 17043571204107) (lf 17043571204107)) (lf 12684992683) (lf 62127843434569) (lf 25233883240)) (node (node (lf 117108525703317) (lf 15369617486) (lf 117108525703317) (lf 117108525703317)) (lf 102816619585683) (lf 729113) (lf 3522863)) (node (lf 120407194820747) (lf 68723570860085) (lf 893029) (lf 3359083)) (node (lf 30239724199943) (lf 5973352521) (lf 139104127639757) (lf 85772107743256)))) (node (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (lf 3288670217) (lf 129206509478091) (lf 132506990739632)) (node (node (lf 113811198713999) (lf 126455514972206) (lf 113811198713999) (lf 113811198713999)) (lf 96218744414351) (lf 16174948497) (lf 3187075)) (node (node (lf 87421443301523) (lf 16242221170) (lf 87421443301523) (lf 87421443301523)) (lf 16443154581) (lf 1810525) (lf 3473729)) (node (lf 1288081172555055126) (lf 21475328048) (lf 1044962122311188646) (lf 3539315))) (node (node (node (lf 13356032135) (lf 95668115193886) (lf 13356032135) (lf 13356032135)) (lf 32438613270539) (lf 7315628109) (lf 16309313715)) (node (node (lf 14027202705) (lf 138550679928886) (lf 14027202705) (lf 14027202705)) (lf 7583703057) (lf 6241853525) (lf 3424537)) (node (lf 14564139161) (lf 101717040857256) (lf 16980353237) (lf 3490127)) (node (lf 1286297) (lf 1646787) (lf 1080992018976014504) (lf 3506557))) (node (node (node (lf 10403045515) (lf 12214255651) (lf 10403045515) (lf 10403045515)) (lf 6862972516324592599178) (lf 12322848423038629232654) (lf 139104664330421)) (node (node (lf 12013756563) (lf 1597541) (lf 12013756563) (lf 12013756563)) (lf 63225878454323) (lf 5973270551) (lf 3309861)) (node (lf 87421711769747) (lf 846779546229620890) (lf 1777873) (lf 3539291)) (node (lf 1482915) (lf 98531217785703672605851654) (lf 68727060930667) (lf 102264245534736))) (node (node (node (lf 43432789811215) (lf 15704342563) (lf 43432789811215) (lf 43432789811215)) (lf 15906250925) (lf 12396576851988690042896) (lf 68727329366109)) (node (node (lf 954862087519248530) (lf 133054732320846) (lf 954862087519248530) (lf 954862087519248530)) (lf 8929043885775664726162) (lf 119311240331416) (lf 3309875)) (node (lf 6862900449933387776138) (lf 4094074909) (lf 1941733) (lf 3506539)) (node (lf 88858040197222780681601030) (lf 14564270279) (lf 139104127393965) (lf 95667712540696))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113259898847256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005338443943) (lf 15638012041) (lf 1974385)) (node (node (lf 25840603750407) (lf 16241680498) (lf 25840603750407) (lf 25840603750407)) (lf 26941189349415) (lf 14027448521) (lf 1711436585126035516)) (node (node (lf 17044108140551) (lf 128657491050586) (lf 17044108140551) (lf 17044108140551)) (lf 7852236853) (lf 12765570287955624935450) (lf 3506487)) (node (lf 51129237069845) (lf 95509714816837451367415836) (lf 1612345848116297798) (lf 3285391))) (node (node (node (lf 2617434119) (lf 113260167282716) (lf 2617434119) (lf 2617434119)) (lf 11342766217) (lf 129207314768011) (lf 64329148424243)) (node (node (lf 113810124955783) (lf 102266795671606) (lf 113810124955783) (lf 113810124955783)) (lf 96218677297294) (lf 7718264915) (lf 3293443)) (node (node (lf 100615985488019) (lf 133056342933606) (lf 100615985488019) (lf 100615985488019)) (lf 170427993604118) (lf 68725718605853) (lf 3195205)) (node (lf 10671579279) (lf 1597507) (lf 7047274537) (lf 3408249))) (node (node (node (lf 756688309946753158) (lf 113260301500446) (lf 756688309946753158) (lf 756688309946753158)) (lf 58827831861259) (lf 14832771277) (lf 8389566579)) (node (node (lf 3422740499) (lf 15369453626) (lf 3422740499) (lf 3422740499)) (lf 132503030849705) (lf 14832836821) (lf 3522845)) (node (lf 50029859676187) (lf 33539064487979) (lf 139103053717661) (lf 3342675)) (node (lf 319523) (lf 1876169) (lf 1630362445917274154) (lf 3441023))) (node (node (node (lf 13624500363) (lf 1335363) (lf 13624500363) (lf 13624500363)) (lf 3288703019) (lf 936862535504150670) (lf 1135041811574325428)) (node (node (lf 15944596496403) (lf 16107044931) (lf 15944596496403) (lf 15944596496403)) (lf 63225878437907) (lf 1540282755513466902) (lf 3162411)) (node (lf 120407060603027) (lf 102816283967642) (lf 106994141370980030466244642) (lf 3359079)) (node (lf 1876141) (lf 927851487757353094) (lf 68727060930605) (lf 9664503824)))) (node (node (node (node (lf 1597575) (lf 126454038577176) (lf 1597575) (lf 1597575)) (lf 127005338427527) (lf 58829979639883) (lf 1657386792527724592)) (node (node (lf 81605370723237347941498886) (lf 102266258800686) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360113478899417126) (lf 14027448465) (lf 139104597410012)) (node (node (lf 3691192343) (lf 15435874405) (lf 3691192343) (lf 3691192343)) (lf 12148170901) (lf 121510733373595) (lf 3440955)) (node (lf 12684861595) (lf 139100906021037) (lf 15638257863) (lf 3457393))) (node (node (node (lf 11208302727) (lf 126454307012636) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 8634058124478159274122) (lf 1666395090623021106)) (node (node (lf 7600770206283894702214) (lf 119858981978166) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 3288719377) (lf 120410819158163) (lf 3449251)) (node (node (lf 819738705199775878) (lf 138554169589866) (lf 819738705199775878) (lf 819738705199775878)) (lf 100617327796375) (lf 16980353243) (lf 3342661)) (node (lf 10671595673) (lf 811075) (lf 132506789404873) (lf 3539321))) (node (node (node (lf 2885804043) (lf 126454441230366) (lf 2885804043) (lf 2885804043)) (lf 96218878664843) (lf 15906480269) (lf 8389566549)) (node (node (lf 5570453523) (lf 133053390143546) (lf 5570453523) (lf 5570453523)) (lf 797232803100295312) (lf 16443416725) (lf 3473695)) (node (lf 50031738724379) (lf 1414163272303001626) (lf 6376087631) (lf 3473751)) (node (lf 1368227) (lf 1026937276964864194) (lf 130307900137643) (lf 83572547584016))) (node (node (node (lf 918828891648401546) (lf 14630469667) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315365933) (lf 1712209) (lf 16242229430)) (node (node (lf 86321931657363) (lf 16913031292) (lf 86321931657363) (lf 86321931657363)) (lf 102816485367955) (lf 1777753) (lf 3408175)) (node (lf 102815008776339) (lf 4094124061) (lf 8929278099347788546210) (lf 3506535)) (node (lf 30239724216359) (lf 1646665) (lf 139104396091627) (lf 131951059927056)))) (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 99739700883462732043010058) (lf 132507057660081)) (node (node (lf 113809185431687) (lf 119858445107246) (lf 113809185431687) (lf 113809185431687)) (lf 97318524510375) (lf 16174948553) (lf 1139544861982818492)) (node (node (lf 30238650327047) (lf 16107044965) (lf 30238650327047) (lf 30238650327047)) (lf 16443187381) (lf 120960977617050) (lf 3375425)) (node (lf 8117414155484147122316) (lf 1135011022429913244) (lf 15504007335) (lf 3391859))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (lf 1400875) (lf 7315497035) (lf 134706483716307)) (node (node (lf 44533509398543) (lf 128655075131446) (lf 44533509398543) (lf 44533509398543)) (lf 7583703085) (lf 1089990970752647314) (lf 3383707)) (node (lf 1261056275853262856) (lf 828762948696850582) (lf 139103053766861) (lf 3408207)) (node (lf 1302681) (lf 1859779) (lf 1080992019110461640) (lf 3391869))) (node (node (node (lf 5033517067) (lf 138549069316126) (lf 5033517067) (lf 5033517067)) (lf 129205167055019) (lf 12322848423588720623686) (lf 139104664576213)) (node (node (lf 10403111059) (lf 14630469699) (lf 10403111059) (lf 10403111059)) (lf 32439284441139) (lf 5973368855) (lf 3195173)) (node (lf 50029859659787) (lf 103916399648923) (lf 6375989279) (lf 3391835)) (node (lf 10773348927599370633250) (lf 5302181895) (lf 129758144315562) (lf 10939924496))) (node (node (node (lf 25839664226315) (lf 1876131) (lf 25839664226315) (lf 25839664226315)) (lf 11611234445) (lf 62127843434513) (lf 25233883224)) (node (node (lf 117110136316053) (lf 126457662455886) (lf 117110136316053) (lf 117110136316053)) (lf 133603213631667) (lf 5973385241) (lf 3211569)) (node (lf 120409073901723) (lf 33539064438813) (lf 958565) (lf 3391851)) (node (lf 56628540203047) (lf 7047159881) (lf 139104127639725) (lf 86871619387416)))) (node (node (node (node (lf 1006706695) (lf 95667980976156) (lf 1006706695) (lf 1006706695)) (lf 7046832169) (lf 129207314784459) (lf 132506990543024)) (node (node (lf 96217938911371) (lf 128654538260526) (lf 96217938911371) (lf 96217938911371)) (lf 792729753094504590) (lf 8855378520966094717072) (lf 3195139)) (node (node (lf 100615582834835) (lf 16912449637) (lf 100615582834835) (lf 100615582834835)) (lf 9002857885867424759956) (lf 68725718605909) (lf 3506497)) (node (lf 1288081172555055118) (lf 2621500) (lf 1908841) (lf 3277173))) (node (node (node (lf 7305658333200028598407) (lf 100066161770526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831877675) (lf 14027432139) (lf 16309182643)) (node (node (lf 7674638247921714299016) (lf 13087752250) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 91882494582086001678942224) (lf 7852466261) (lf 3490073)) (node (lf 7969822186296669536392) (lf 101717040857240) (lf 14832803997) (lf 3539279)) (node (lf 1286289) (lf 1679555) (lf 1925227) (lf 3539325))) (node (node (node (lf 11476787339) (lf 12215148598) (lf 11476787339) (lf 11476787339)) (lf 8633913991695816810658) (lf 114912858300615) (lf 1135041812513980628)) (node (node (lf 14161240211) (lf 1876163) (lf 14161240211) (lf 14161240211)) (lf 63225475784723) (lf 6376022087) (lf 3326245)) (node (lf 87421711769739) (lf 103366643826858) (lf 14765719760) (lf 3318163)) (node (lf 1417385) (lf 127007486189767) (lf 62129722712141) (lf 9664225296))) (node (node (node (lf 43433863553039) (lf 15704809578) (lf 43433863553039) (lf 43433863553039)) (lf 15906349229) (lf 12396716465226405969936) (lf 68727329366077)) (node (node (lf 1237015) (lf 138552290541646) (lf 1237015) (lf 1237015)) (lf 8929061900174174208146) (lf 1794139) (lf 3391797)) (node (lf 8043492070650799079562) (lf 8389107765) (lf 2007269) (lf 3539307)) (node (lf 88859811084653856798556166) (lf 15638012103) (lf 9298240007368016167116) (lf 100065759117336))))) (node (node (node (node (node (lf 1138823) (lf 119856968712216) (lf 1138823) (lf 1138823)) (lf 127004935774343) (lf 8560262142083443769480) (lf 62129722695729)) (node (node (lf 43432789794823) (lf 16912449571) (lf 43432789794823) (lf 43432789794823)) (lf 26941189349391) (lf 132505178595529) (lf 139104664527069)) (node (node (lf 30238650343447) (lf 131956025983066) (lf 30238650343447) (lf 30238650343447)) (lf 11363716799950764785684) (lf 12765570287405265141786) (lf 3522871)) (node (lf 51129237069837) (lf 103916399665309) (lf 1612345848116297766) (lf 3375473))) (node (node (node (lf 4764917767) (lf 119857237147676) (lf 4764917767) (lf 4764917767)) (lf 15637749927) (lf 8043708269824413548682) (lf 1666395641519816786)) (node (node (lf 113811198697607) (lf 12214362166) (lf 113811198697607) (lf 113811198697607)) (lf 1450033) (lf 6107586579) (lf 3326211)) (node (node (lf 100615985488007) (lf 138553901154406) (lf 100615985488007) (lf 100615985488007)) (lf 1396146124410372118) (lf 68725718491165) (lf 3227973)) (node (lf 10671546511) (lf 581699) (lf 7584161865) (lf 3424633))) (node (node (node (lf 900812294115631238) (lf 119857371365406) (lf 900812294115631238) (lf 900812294115631238)) (lf 90067113590792198824411146) (lf 15906513101) (lf 7852679253)) (node (node (lf 5570224147) (lf 126456320278586) (lf 5570224147) (lf 5570224147)) (lf 132503030849681) (lf 16443449557) (lf 3359007)) (node (lf 32437539397651) (lf 33539064487963) (lf 139103053652125) (lf 3359063)) (node (lf 352291) (lf 1745101) (lf 1630361895557480490) (lf 3473791))) (node (node (node (lf 15944059559947) (lf 1597603) (lf 15944059559947) (lf 15944059559947)) (lf 7315234859) (lf 114363102478478) (lf 1990887)) (node (node (lf 46732801122323) (lf 16107724912) (lf 46732801122323) (lf 46732801122323)) (lf 92484965266054652776169490) (lf 1540279456575832086) (lf 3309867)) (node (lf 102814874558603) (lf 1548349) (lf 133606435250403) (lf 3408231)) (node (lf 1876149) (lf 8486430125394151096454) (lf 62129722466349) (lf 15369109520)))) (node (node (node (node (lf 1204363) (lf 128653061865496) (lf 1204363) (lf 1204363)) (lf 6715398561535624495238) (lf 50033081278475) (lf 1657386792259289136)) (node (node (lf 96216999387275) (lf 11677491246) (lf 96216999387275) (lf 96216999387275)) (lf 1360113478899417102) (lf 132505178595473) (lf 139104597409980)) (node (node (lf 30238650327059) (lf 15436914790) (lf 30238650327059) (lf 30238650327059)) (lf 16443154611) (lf 120410684874907) (lf 3522875)) (node (lf 14832345243) (lf 139100906021021) (lf 15638257831) (lf 3482023))) (node (node (node (lf 13355786375) (lf 128653330300956) (lf 13355786375) (lf 13355786375)) (lf 15637881001) (lf 1679437) (lf 16443662563)) (node (node (lf 7600842263877932630150) (lf 12214640694) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7583703087) (lf 133605361344659) (lf 3482023)) (node (node (lf 819742003801809030) (lf 133057014022256) (lf 819742003801809030) (lf 819742003801809030)) (lf 12282388647) (lf 14832853149) (lf 3342663)) (node (lf 10671595665) (lf 1630403) (lf 132506789404841) (lf 3187075))) (node (node (node (lf 5033287691) (lf 128653464518686) (lf 5033287691) (lf 5033287691)) (lf 129204361732267) (lf 1695823) (lf 8389566517)) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (lf 1080961229026328720) (lf 9003002018649834406036) (lf 3490079)) (node (lf 32437673615379) (lf 1414163272302936090) (lf 6376087583) (lf 3490135)) (node (lf 1400995) (lf 1630279) (lf 129207851638955) (lf 85771570872336))) (node (node (node (lf 918828892453707914) (lf 14631067738) (lf 918828892453707914) (lf 918828892453707914)) (lf 90673421238059478307651596) (lf 62127843434573) (lf 7852597337)) (node (node (lf 99516071190675) (lf 119860592590926) (lf 99516071190675) (lf 99516071190675)) (lf 133603213615283) (lf 729173) (lf 3457327)) (node (lf 120407194820755) (lf 8389107771) (lf 827491) (lf 3539303)) (node (lf 56628003282983) (lf 5973286983) (lf 132507057873101) (lf 133050571571216)))) (node (node (node (node (lf 1597587) (lf 86871887822876) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 99740291233316286277107722) (lf 132506789224625)) (node (node (lf 96217938927759) (lf 11677769774) (lf 96217938927759) (lf 96217938927759)) (lf 97318524510351) (lf 14027399313) (lf 3129438)) (node (node (lf 2080563207) (lf 16108003440) (lf 2080563207) (lf 2080563207)) (lf 12685058197) (lf 120960977551514) (lf 3408193)) (node (lf 1302559) (lf 1135011022429847708) (lf 127008828350631) (lf 3424627))) (node (node (node (lf 11208417415) (lf 10603487262) (lf 11208417415) (lf 11208417415)) (lf 32438747504683) (lf 6241787981) (lf 134706483585203)) (node (node (lf 10035389073414974177288) (lf 131953610063926) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 3288670225) (lf 1744981) (lf 3244303)) (node (lf 10268876937) (lf 101717107974297) (lf 121510733389981) (lf 3440975)) (node (lf 1302673) (lf 630857) (lf 1080992019110461608) (lf 3416479))) (node (node (node (lf 11476770955) (lf 11677319203) (lf 11476770955) (lf 11476770955)) (lf 129204361715851) (lf 12322848423588720623630) (lf 139104664576181)) (node (node (lf 12013723795) (lf 14631329882) (lf 12013723795) (lf 12013723795)) (lf 63225610018867) (lf 6376071239) (lf 3227941)) (node (lf 50031738740763) (lf 103916399583387) (lf 1810649) (lf 3473755)) (node (lf 1384611) (lf 56630151012359) (lf 129207784521898) (lf 95667175669776))) (node (node (node (lf 17043571204103) (lf 15435874339) (lf 17043571204103) (lf 17043571204103)) (lf 15906218155) (lf 62127843418129) (lf 25233784920)) (node (node (lf 117110136348821) (lf 128656685744206) (lf 117110136348821) (lf 117110136348821)) (lf 133603213598867) (lf 14564368537) (lf 3162419)) (node (lf 120409073868947) (lf 68723570860077) (lf 1876195) (lf 3441003)) (node (lf 56628003266567) (lf 7047028745) (lf 139104396091597) (lf 10200834072)))) (node (node (node (node (lf 1543626759) (lf 100066027552796) (lf 1543626759) (lf 1543626759)) (lf 10920940892388331929608) (lf 129207314800843) (lf 132506722107568)) (node (node (lf 113810124955787) (lf 131953073193006) (lf 113810124955787) (lf 113810124955787)) (lf 96768768688294) (lf 1728595) (lf 3227907)) (node (node (lf 87421443301511) (lf 16913309820) (lf 87421443301511) (lf 87421443301511)) (lf 1499191) (lf 51133398294557) (lf 3522881)) (node (lf 1288081172555022350) (lf 21475328048) (lf 7584161895) (lf 3342709))) (node (node (node (lf 13745036271623) (lf 102265185058846) (lf 13745036271623) (lf 13745036271623)) (lf 32438747488267) (lf 14832738507) (lf 133605898215603)) (node (node (lf 1204243) (lf 113262180548666) (lf 1204243) (lf 1204243)) (lf 97318524526737) (lf 14564368595) (lf 3522841)) (node (lf 1269787) (lf 101717040758936) (lf 16980353229) (lf 3211601)) (node (lf 1253521) (lf 1745091) (lf 58830516477995) (lf 3359103))) (node (node (node (lf 13624270987) (lf 12482723875) (lf 13624270987) (lf 13624270987)) (lf 8633859947400709554314) (lf 114912858300559) (lf 1135041812513980596)) (node (node (lf 14161436819) (lf 15435874371) (lf 14161436819) (lf 14161436819)) (lf 32439284424723) (lf 6376022039) (lf 3162407)) (node (lf 102815008792731) (lf 103366643826842) (lf 1859683) (lf 3514795)) (node (lf 1482921) (lf 113812943986823) (lf 62129722712109) (lf 13087408144))) (node (node (node (lf 25840603750411) (lf 16107044899) (lf 25840603750411) (lf 25840603750411)) (lf 15906218125) (lf 14027448525) (lf 1711436585663037532)) (node (node (lf 17044108140563) (lf 14630559834) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 50033349713947) (lf 3359031)) (node (lf 8043618171440365453450) (lf 4094009373) (lf 1892455) (lf 3178861)) (node (lf 88859811120682653817520134) (lf 14564335817) (lf 8855504637150434525356) (lf 102264782405656))))) (node (node (node (node (node (lf 1204359) (lf 10201374744) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 1663051) (lf 1657386792527921232)) (node (node (lf 43433863536647) (lf 16912769148) (lf 43433863536647) (lf 43433863536647)) (lf 26941189316623) (lf 114912858284177) (lf 139104664395965)) (node (node (lf 2080579607) (lf 133055537627226) (lf 2080579607) (lf 2080579607)) (lf 12416622771) (lf 121510733439179) (lf 3359035)) (node (lf 10478164998020038606868) (lf 139100906021045) (lf 1612345848116068390) (lf 3408241))) (node (node (node (lf 9597689991) (lf 10469810204) (lf 9597689991) (lf 9597689991)) (lf 12416589993) (lf 8634004080183119200394) (lf 1666395641519816754)) (node (node (lf 113811198828687) (lf 13087719478) (lf 113811198828687) (lf 113811198828687)) (lf 3288719405) (lf 102158438020455122562727954) (lf 3350935)) (node (node (lf 711652314142883974) (lf 131957099724906) (lf 711652314142883974) (lf 711652314142883974)) (lf 12416639155) (lf 14832853205) (lf 3260741)) (node (lf 87421577519247) (lf 614467) (lf 7584161833) (lf 3449251))) (node (node (node (lf 1138699) (lf 10604027934) (lf 1138699) (lf 1138699)) (lf 90068884532266470469812234) (lf 14027432077) (lf 7852679221)) (node (node (lf 3422773267) (lf 128655343566906) (lf 3422773267) (lf 3422773267)) (lf 132503030833297) (lf 16443482325) (lf 3408159)) (node (lf 32437539397643) (lf 32439015923739) (lf 9298154428528259072156) (lf 3408215)) (node (lf 417827) (lf 1876173) (lf 130307900334283) (lf 3506559))) (node (node (node (lf 24740957921293) (lf 13825064995) (lf 24740957921293) (lf 24740957921293)) (lf 4094042157) (lf 114363102445710) (lf 1990839)) (node (node (lf 29139004497941) (lf 16241279043) (lf 29139004497941) (lf 29139004497941)) (lf 92487031319405306755432466) (lf 1540282755513368598) (lf 3391789)) (node (lf 120407060603019) (lf 4094124085) (lf 8634112179769926238370) (lf 3424615)) (node (lf 1026919682631073954) (lf 1035937878814244998) (lf 110016382146554406048989228) (lf 126453501706256)))) (node (node (node (node (lf 1335435) (lf 131951596797976) (lf 1335435) (lf 1335435)) (lf 8486285992611741450374) (lf 58829174300683) (lf 132507057856721)) (node (node (lf 113809185431691) (lf 13087653934) (lf 113809185431691) (lf 113809185431691)) (lf 1360113478899384334) (lf 16174948557) (lf 139104597278908)) (node (node (lf 2080563219) (lf 15704342629) (lf 2080563219) (lf 2080563219)) (lf 12685090997) (lf 120960977617098) (lf 3277117)) (node (lf 14832607389) (lf 139100905971869) (lf 128108608413863) (lf 3539313))) (node (node (node (lf 10134610055) (lf 131951865233436) (lf 10134610055) (lf 10134610055)) (lf 15637749897) (lf 5436448843) (lf 16443662547)) (node (node (lf 1187857) (lf 15369420854) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 981901281160872082) (lf 3514795)) (node (node (lf 819742003734659206) (lf 138554572243056) (lf 819742003734659206) (lf 819742003734659206)) (lf 12282388631) (lf 139103053766869) (lf 3244363)) (node (lf 1302685) (lf 1663171) (lf 128108608430249) (lf 3219847))) (node (node (node (lf 2885902347) (lf 131951999451166) (lf 2885902347) (lf 2885902347)) (lf 129205167038635) (lf 44535523139599) (lf 7852433461)) (node (node (lf 12013707411) (lf 13825065027) (lf 12013707411) (lf 12013707411)) (lf 1080961228892078224) (lf 6376071251) (lf 3522847)) (node (lf 50029859659795) (lf 1414162721943142426) (lf 778319) (lf 3539287)) (node (lf 1466531) (lf 5302198343) (lf 129758144512202) (lf 86871082516496))) (node (node (node (lf 1171471) (lf 1876003) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 44535523155985) (lf 206715971502168)) (node (node (lf 117108257235091) (lf 13825253454) (lf 117108257235091) (lf 117108257235091)) (lf 133602810945683) (lf 729161) (lf 3506479)) (node (lf 102815008776331) (lf 33539064504349) (lf 860261) (lf 3342697)) (node (lf 56628540153895) (lf 7047028807) (lf 132507057873069) (lf 138548129792016)))) (node (node (node (node (lf 873787397950750854) (lf 10469269532) (lf 873787397950750854) (lf 873787397950750854)) (lf 3288670247) (lf 120410416455883) (lf 132506990739664)) (node (node (lf 113810124972175) (lf 15369355310) (lf 113810124972175) (lf 113810124972175)) (lf 97318524477583) (lf 132505178546321) (lf 3162371)) (node (node (lf 3691241495) (lf 16241279077) (lf 3691241495) (lf 3691241495)) (lf 16443220149) (lf 120410617757850) (lf 3440961)) (node (lf 17044242358287) (lf 1135011022027194524) (lf 15503777959) (lf 3473779))) (node (node (node (lf 13355901063) (lf 10940039198) (lf 13355901063) (lf 13355901063)) (lf 58827026571307) (lf 7315529805) (lf 16309313747)) (node (node (lf 11879456911) (lf 133053121708086) (lf 11879456911) (lf 11879456911)) (lf 7583703081) (lf 6241820755) (lf 3522833)) (node (lf 12416393365) (lf 101717107875993) (lf 139103053766813) (lf 3457359)) (node (lf 10537345169) (lf 11953940565911115726914) (lf 1049465172316979368) (lf 3441021))) (node (node (node (lf 13624254603) (lf 11678277678) (lf 13624254603) (lf 13624254603)) (lf 129205167022219) (lf 12322848423588720590862) (lf 134706483601589)) (node (node (lf 14161207443) (lf 1876035) (lf 14161207443) (lf 14161207443)) (lf 32439150206995) (lf 6376071191) (lf 3260709)) (node (lf 85232590957988797898440714) (lf 102816351084699) (lf 1810641) (lf 3490139)) (node (lf 1417379) (lf 6912794631) (lf 1941613) (lf 100065222246416))) (node (node (node (lf 25840603766799) (lf 15436374118) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 62127843385361) (lf 2072701)) (node (node (lf 954862087250813074) (lf 131955220676686) (lf 954862087250813074) (lf 954862087250813074)) (lf 6863008549520194945170) (lf 14564270233) (lf 3277107)) (node (lf 120409073868939) (lf 68723570860061) (lf 1908965) (lf 3457387)) (node (lf 56628540137479) (lf 14027399367) (lf 139104396091565) (lf 10939990040)))) (node (node (node (node (lf 2617368583) (lf 102265050841116) (lf 2617368583) (lf 2617368583)) (lf 11879653543) (lf 120410416439435) (lf 1990771)) (node (node (lf 113811198697611) (lf 133052584837166) (lf 113811198697611) (lf 113811198697611)) (lf 96768768688270) (lf 6107603027) (lf 3260675)) (node (node (lf 100615985504407) (lf 128658296356966) (lf 100615985504407) (lf 100615985504407)) (lf 170427993702438) (lf 68725718605901) (lf 3547567)) (node (lf 10551960965571011592206) (lf 2621488) (lf 62129454243913) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 10603749406) (lf 22541666230281) (lf 22541666230281)) (lf 58827831894059) (lf 15906480331) (lf 1099011914909499570)) (node (node (lf 1812111379) (lf 119859250413626) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 14832804051) (lf 3244315)) (node (lf 17044376608779) (lf 101716906541208) (lf 14832738461) (lf 3244369)) (node (lf 86871888822416) (lf 1679561) (lf 1630362445917470794) (lf 3383707))) (node (node (node (lf 11476885643) (lf 12483584058) (lf 11476885643) (lf 11476885643)) (lf 8633913990596238000266) (lf 114912858267791) (lf 1103514964915290292)) (node (node (lf 7748434236364146507923) (lf 15436636262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225878470707) (lf 5570617367) (lf 3211559)) (node (lf 120407194837147) (lf 103366643761306) (lf 63229100089443) (lf 3162467)) (node (lf 1876137) (lf 127007083520135) (lf 68726792478765) (lf 113259361976336))) (node (node (node (lf 43432789794827) (lf 16107462768) (lf 43432789794827) (lf 43432789794827)) (lf 8707709976289488486540) (lf 132505178595533) (lf 1711436585663037500)) (node (node (lf 30238247673875) (lf 15369715802) (lf 30238247673875) (lf 30238247673875)) (lf 4094074931) (lf 12765570287955625001034) (lf 3408183)) (node (lf 8043618172539877081226) (lf 8389107757) (lf 57731273482279) (lf 3244397)) (node (lf 100617059377319) (lf 15638077641) (lf 9298226494919463764140) (lf 10201096216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ce15c82ad0fa9 0x24d61d283ab0b05 0x24de0e181c90b09 0x119249cc3fd0795) (w 0x160a49dc46907ee 0x24cc306493d879a 0x25063df8762927f 0x1efc36249438e26)) (q (w 0x6644a2c7130d8b 0x25263df8712928f 0xd724a5c1550331 0x1ac438e494d81a6) (w 0x1c6a4a8c39f129f 0x254e366839f0d5e 0x1c5c4aac7a70f49 0x25661cf867112af))) (q (q (w 0x1e944adc7a70f11 0x257e15c839e92bb 0x18324b0c7bf0dd1 0x167433749638572) (w 0x259e3e3869492cb 0x6744b4c6cd0d5e 0x1acc3de869492d7 0x1e824b7c7a112db)) (q (w 0x25043d049718f7e 0x16744b2858312e7 0x25de3df870692eb 0x74c394875b0db1) (w 0x25bc3394979876e 0x25f6356876892f7 0x25bc4b2497f8b12 0x260e3d086709303)))) (q (q (q (w 0xe7c374c9490dd1 0x261e4b886fc930b 0x173a4c4c41d0a1d 0x24e24c5c3af0766) (w 0x1e124c6c4670876 0x121c1e5498f8f7e 0x1ac436744818902 0x264612982a2890f)) (q (w 0xd7a4c9c1f30515 0x25843c249958466 0x2666179835a932f 0xa2a4cdc2ad073d) (w 0xdac417499d930a 0xe6c1b58824933f 0x25be4b7866e9343 0x11a24d1c1550335))) (q (q (w 0x167449f498d931a 0x269e11f828c934b 0x26a60e782f5002d 0x1bd24d5c48b08cd) (w 0xdb41cc46f58f5a 0x19d44ae8608935b 0x26c62ec859d135f 0xfdc1f2847f0795)) (q (w 0xa7c02e85d287cb 0x26ce12682bf0bde 0x26d613882750d19 0xd244dbc9770e25) (w 0x26ee1b689b98736 0x20b24dec5eb0c2d 0x26fe4128823083a 0x270635686ed051d))))) (q (q (q (q (w 0x173a4e1c79f0e49 0x25140ce49c58bd6 0x29c45449c7873a 0x26c00b49c99112) (w 0x272e44388eb1142 0x1ce24e6c78d0e6d 0x1bbe37789cf8eba 0x1c52355c6ab0e01)) (q (w 0xe74380c7b30f6a 0x274e2a4884493a3 0x27560b18167002d 0x1c224ebc7bf0ea1) (w 0x276636387098f6a 0x22ec42f89d5117d 0x2354436801693ab 0x5a40b0816510db))) (q (q (w 0x275c3d849d593aa 0x27762a4890893b7 0x277e44388eb002d 0x217e45d885f002d) (w 0x278629484830795 0xf2a4f1c7c30d29 0x23b24f2c53d0a72 0x1bb24f3c893014e)) (q (w 0x270438c49e98d5a 0x27ae23e83ca9383 0x210a4f6c55110a5 0x540bc49ef8aa2) (w 0x153c4f749f18022 0x27ce2a488aa93df 0x5a4fac54911fd 0x5a439c3cb10e6)))) (q (q (q (w 0x143a4fbc16d02e2 0x1bf24fcc3af0762 0x255c33949fb8f7e 0x27fe4fd871293fb) (w 0x15ec3454a018646 0x1e9c3a44a038af2 0x139c503c6c9140b 0x282e3df87449413)) (q (w 0x19cc2738a0d8f42 0x284635586c8941f 0x1c7430686b10f1d 0x284e4b687128e3b) (w 0x216c00b4a15873a 0x1e343e2485b914e 0x1bb634a86ed142f 0x1ac43784a19851e))) (q (q (w 0x139c50287348de3 0x287629983ca9437 0x1b3250fc7b50f65 0x1c1c1a546af8d5e) (w 0xe74510c7130d66 0x25264a487449447 0xa7a512c0a70351 0x1a8437b4a27814e)) (q (w 0xeda350c6d705ce 0x15ec3464a298e42 0x221c0f34a2b8af2 0x1a9c36d4887923a) (w 0x107c28a46a783a6 0x28b606b85128db7 0x6a2517c05f06b5 0x5ac4364a3182e6)))))) (q (q (q (q (q (w 0xa72519c17302de 0x26c0d44a3584a6 0x5a51cc16f146f 0x174a51dc16f02d6) (w 0xb441ae4a3d84a6 0x29062958512947f 0x1d4a521c7bf0e61 0x291e3a38a458f6a)) (q (w 0x292647d8489125d 0x115c525c9cd0d95 0x13240c880f8949b 0x29340ce40f9862a) (w 0x20e20c8c8391122 0x17405444c98aa2 0xf9a526c46708c2 0x15444244a4f875a))) (q (q (w 0x294e504819c94a3 0x15444e94a559072 0x295e20f850e93a7 0xa8a52cc5511081) (w 0x128c4804a5b8412 0xdb41b5883294bb 0x29861c08a1494bf 0x298e462836b1055)) (q (w 0x2996418836b1195 0x299e40d83811141 0x672534c59d0b0d 0x223c00b4a6b92a6) (w 0x21a400b4a6d90ae 0x157c426486991a2 0xa7a538c85114df 0xf9430e4a7384a2)))) (q (q (q (w 0x83e0e5820e87cb 0x186c30c83ff0b6d 0x212c0a0882a94eb 0x1d743e34a77918a) (w 0xd6a53cc6cd0f8f 0x100430e4a7b85d2 0x1ab43c54a7d87fa 0x9c413d85d294ff)) (q (w 0x2a0e3df87709503 0x257433a4a858f42 0xf842334a878c0e 0xcf40ee833a9513) (w 0xcf6155839e8677 0x270615589c1073d 0x116c30b4a8b83e6 0x1e563d38794951b))) (q (q (w 0x263c3b8470b8e16 0x1efc3c847718c12 0x186422285fe931f 0x2a3e0ef822d0c3a) (w 0xce60ed81e10671 0xb2a548c2f106b9 0x1c041cd4a93844e 0xe0454bc681152b)) (q (w 0x2a6e38086809533 0x24b254ec7a10ce9 0x15e42ff4a9f8c36 0x17642ce8a869543) (w 0xc1c187835c950f 0x2a9650f87a29547 0xe6a553c7130735 0x2aa616f8a219442))))) (q (q (q (q (w 0xd741b1827104b9 0x2740518a3b1557 0x2ab63d686969477 0x2abe0e980030da2) (w 0x19ca558c2370482 0x25c3ec4ab38c8a 0xe6a55ac8bd107a 0x1ed43c94ab786ca)) (q (w 0x19cc26b83209573 0x1acc35487a10dfe 0x19ca354c7910f26 0x13742678321130e) (w 0xe7a26ec6a90c52 0x8fc14846a9854a 0x2aee389833c8f23 0x1d9251dc2f11475))) (q (q (w 0x214a3b2c7930f6a 0x1ba41ce47938c86 0xaac1b686e9851a 0x1a5c0014abd847e) (w 0xfdc52746978d32 0x11a423286690d33 0x14006841f0256 0x2b0650f8786957f)) (q (w 0x119a55fcabf0351 0x28b40d44ac3806e 0x5c455f4a2d82da 0x2b163218628957f) (w 0x261e19189870ce9 0x1a66234869908c9 0x1c1c563c6b3154d 0x2b2e1198ac9869a)))) (q (q (q (w 0x1bf61918ac70df9 0x1baa563c26f04bd 0x2a342cc46eb8f6a 0xa8c56382a0951b) (w 0x72c0e682a2958f 0xd32563cac7159b 0xdb456449b7936e 0x2b460b98512959f)) (q (w 0xf2a569c06306c5 0x1ac43864ad5890a 0x2b5e32186808d63 0x162256cc0fb0351) (w 0x15d42b44adb83e6 0x1842ea4add83a2 0x8cc1a64adf80be 0x1ace35982a30e0e))) (q (q (w 0x1752383c41d08d1 0x1372570c05b00ba 0x257a571c2df0c86 0x2b963c586ad0e32) (w 0x167433a4ae78c0e 0x2bae2f585d095d3 0x1a2a356c6ad0e31 0xe41504aed8c82)) (q (w 0x28861b58a2095df 0x94c14f4af185be 0x1ab6356878a95e7 0x2bde3058af5873e) (w 0x190457cc3650d1d 0x22f4578882295f7 0x2bfe2f5868a95fb 0x15a2580c6890b9d))))))) (q (q (q (q (q (q (w 0xa322b4c6670cd2 0x14bc50e4985930a 0x26d2581c50f143b 0x197a582c1e10cbe) (w 0x27fc1904b07898a 0xc343474b098736 0x18942eb8aec9617 0x2c16582825c95db)) (q (w 0x144a586c2a50731 0x1e343bb4b0f82ea 0x1a4418b868a8eef 0x9d413c829e9623) (w 0x9c413b829e9627 0x2c5e5898691162b 0x84258cc21f053d 0xa7c151821f006a))) (q (q (w 0x2c7602f82a29637 0xb7c1a54b1f958e 0x5c5668a6c9643 0x2c962eb868a9647) (w 0x12c2593c7b50ee5 0x12142334b298982 0x2cb630985fc9657 0x1a42597c55f0b89)) (q (w 0x185a598c3650bae 0x265c1464b338b56 0xa343758772932f 0x1bc4c246eb8b8a) (w 0x2cd60b983628ee7 0x1a4259bc5d70c2d 0xec428b4b39898e 0x190c47d4b3b875e)))) (q (q (q (w 0x278629389e0967b 0x14ac59fc4890ab5 0x28c0538a6c9683 0x2d0e20e851694db) (w 0x2aaa5a2c59b0b31 0x1faa555c363039a 0x19d25a3c89d0556 0xab45a34b4989e2)) (q (w 0x24cc5a34b4b8502 0x2d362ec8682968f 0x2d3e05180350351 0x1d9a5a8c5d90c15) (w 0x14a428a4b538f4e 0x2d5e02c846496ab 0x143a5acc5290795 0x29c2324b5b8a52))) (q (q (w 0x19cc4b8873096bb 0x25c621e85128e63 0x16da5afc1e1059d 0x2d8630b861b0456) (w 0x2d625b1c2770721 0x13c43394b598a4e 0x16fa5b3c64316cb 0x9541514aed95da)) (q (w 0x2dae3bb85c296d3 0x182a4f5c48313d5 0x29c2344997932e 0x2dbe244846096db) (w 0x5a5b8c54910d9 0x1c823fbc8010fee 0x2ab61db8003155a 0x38c020c041007a))))) (q (q (q (q (w 0x3a6098813301d2 0x2dce16982dd155d 0x198e34383170cc5 0xf2a0eac1d5002d) (w 0x15244764b758926 0x153c4784b778a9e 0x2dee2a7886896f3 0x1a2a5bec2f306c5)) (q (w 0x153c4684b7f898a 0x2e0e2a788f49703 0x22425c2c54f0fbd 0x153c47b4b878a9e) (w 0x2e2e2a488be9713 0x224a5c6c5491201 0x15244024b8f8a92 0x2e4e0f9880a9723))) (q (q (w 0x159a5cac5491209 0x107423045678aea 0x2e66295868e972f 0x2e6e19089ff073d) (w 0x22245cec0770fad 0x1a8635081d2973f 0x5e24b8c9710a2d 0x6625d0c0d906a6)) (q (w 0x2b725d1c551020e 0x1ed436345958b2a 0x2e9e321897a974b 0x13fc5d4ca450f81) (w 0xfc0994bab8d2a 0x10242068aac975b 0x2ec61c08aa6975f 0x144c2878061084d)))) (q (q (q (w 0xc84508819c9767 0x2ede1c0839a976b 0x2ee618686350cbd 0x126a4fec9fd0735) (w 0xf141e0855b0376 0x17fe22485fe9777 0x18aa5dec17306b9 0xd8a1a3c5c5068e)) (q (w 0x17642df4bbf8b9a 0x2e965d287529783 0x2f0e0aa85031296 0x1d4c0cf844f0a05) (w 0x1f0438f87b50d9e 0x1cfa367c54d0f92 0x11e623c83b71386 0x1cfe252849f1559))) (q (q (w 0x270e27b84f50795 0x2f16152859b0c39 0x2dd25e3c39f0cea 0x50c2814b75891e) (w 0x9e42ff4bc98816 0xd6a5e5c61d0c2e 0x6625e6c30d062e 0x2c641514bcf8282)) (q (w 0x2d5e0308b569633 0x29e634a8a790335 0x206a5e8c5f10b9d 0x25a40cc40f181e2) (w 0x2f561b2835e97a7 0xc825ebc07912d5 0x281c0ce4a119422 0xd8c4454bd989c6)))))) (q (q (q (q (q (w 0x45c504819897b7 0x2f7610f820e9413 0x206a5efc15517a5 0x19fc29183650326) (w 0x1f1c3a64be18cfa 0x2f8e27387c78d2a 0x1f0434a4be587a2 0x1ecc3da87c097cf)) (q (w 0x19f45f4c6950f67 0x3ce079813a97d7 0x1f52395c72b076d 0x285c3b44bed837a) (w 0x22742ce85830d2a 0x160c4b986748ed3 0x25ce44c889d0b3a 0x1a0a50bc09d0351))) (q (q (w 0x1f1434a4bef8e02 0x22625f9c78d17e3 0x1d743dc47698ed2 0x2fd608b819c8f73) (w 0x2fde444806f1072 0x18b430082750ba9 0x1fe25fcc3c50ca6 0x2ff62788bfb8366)) (q (w 0x1b2c3338bf70cea 0x181c3c5878d0f52 0x11ac5b7889d0b3a 0x2e3c1f3846908c2) (w 0x2fde44c85d7111e 0x2f8a5ffc75d0e99 0x1ecc3414c01822e 0x11cc5f647b38d2a)))) (q (q (q (w 0x1d8c3df87850c0e 0x13325f6c59d0b06 0x3c628c852301e2 0xd4417b800d04b1) (w 0x18044f2868f0612 0x300e31f85d504ea 0x215c601855d12e5 0x25ce1e2888f112e)) (q (w 0x6a4602c1b30255 0x139c0858bfa980f 0x20e44b3875d0e9a 0x22442a583d11802) (w 0x22644498bf71813 0x642605c6671112 0x1f5441c8079022e 0x156c0de81b308d6))) (q (q (w 0x15745f641919122 0x225c42b889d1806 0x2fb61e285d7111e 0x1a541a786b10f91) (w 0x2142528bae869f 0x1d340cf845309d2 0x1b3c3ae86cd0e72 0x45c0a1869512ce)) (q (w 0x152c44a8855111a 0x6cc41c46cd87a2 0x14ec40d86cd0d9f 0x1fe4366c1910a32) (w 0x302c27584ef09e2 0x152c1e886671112 0x12d44498bf71122 0x149c2874bf79132))))) (q (q (q (q (w 0x181a5fbcbf71817 0x22742ce896512ba 0x1ee45f04c0d9132 0x114c56f80570e72) (w 0x1224448842507a2 0x223c2ad846b181a 0x101c44c83c50bae 0x19045c788930b8e)) (q (w 0x228426384cb098a 0x148c5f747398ca6 0x6e440d8a67176e 0x228439c84f10ff2) (w 0x1ce644985d70ca6 0x2a723dcc94f176d 0x30362ce8be192da 0x1f24382c71f0e09))) (q (q (w 0x20e2607c6950642 0xf4460084e715b2 0x2b7c210805d1122 0x304e0858c0e9823) (w 0x14ec34183771035 0x13d460ac4cd0a32 0x33c4458c130ff2 0x1d2460880171352)) (q (w 0x1f0c3df87a70f62 0x223c42b86950f7a 0x199c31f82d11112 0x11ac3034c119132) (w 0x13d43c2855b182f 0x304c3de87f90f7e 0x22742ce88890d2a 0x304445089e50bd6)))) (q (q (q (w 0x199c44c85d7112e 0x18fc1688b8f111e 0x30465fb85c70e72 0x206c0d981431071) (w 0x64428c853b0a06 0x222a60cc89107a2 0x5c4d480cf182a 0x1ec43a98c190842)) (q (w 0x1ef43e087bf0f6a 0x101c44788570d2a 0x79c1668230819f 0xc2409a8137037a) (w 0x17cc34784cd0b66 0x33c45089e50bd6 0x304427584f10ff2 0x224c5c787390c7e))) (q (q (w 0x171c44c85d7112e 0x199c109888917ee 0x20e2067c88f10ae 0x223c42b89f71802) (w 0x222c1bb87b2826b 0x131c40d863f1352 0x4de44785190a62 0x13ac27881910ff1)) (q (w 0x4dc28981350427 0x36431f4135970e 0x228429786530a26 0x224400b83d1026a) (w 0x2224067841d0846 0x215c5fb85c70cce 0x33e44c85d7111e 0x118209ac46b08c1)))))))) (q (q (q (q (q (q (q (w 0x27f209bc4650066 0x42c50742cd94ce 0xf440c887f909e2 0x2e3c5fc8b3f1122) (w 0x222444c88970e72 0x131c26286410cce 0x13c40858a1a8b67 0x64423587f908a6)) (q (w 0x22445c383d10ab6 0x16cc2878407083a 0x222444c84c5098e 0x2fcc3c541918cce) (w 0x11ac39cc6070b67 0x16741e88891026e 0x22642eb889d12e6 0x2e3c06781910cce))) (q (q (w 0x25ce24481368f67 0x30224fbcc1317f5 0x222444c87b312e6 0x1ece44980cf0cce) (w 0x67c09e815517b5 0x11a403780a31072 0x1d8c2c183cd09b2 0x1e143c687bf0d96)) (q (w 0x4dc23586070f16 0xf445f647638b3a 0x18e42e487631122 0x215c44e8c030aba) (w 0xf142eb888f112e 0x33c0c886671132 0x13c43fc8b8f1126 0xf4436647638f66)))) (q (q (q (w 0x1fe43b189731122 0x1ecc27584f109de 0x199c4448899096a 0x1b365c78893019e) (w 0x1d8e4448117181d 0x22243b189f71071 0x18fc5c782d10cce 0x1b360c886cd0b8e)) (q (w 0x1c0c19047639816 0x45c273874d0eba 0xb4444481731072 0x133427a87f88e07) (w 0x1c0c17b830b1826 0xf4429385130426 0x18fc4488b8705a2 0x1b343b185c7083a))) (q (q (w 0x1c33388890322 0x33e42b8899019e 0x33a0c8c7050649 0x4dc1f340cf8cca) (w 0x300436742f788c2 0xf442ad821309f2 0x22245c782f71122 0x10fc44c86670a1e)) (q (w 0x33c1e584450892 0x33e3328897111e 0x156a1f3c1170331 0x1c82366c449088a) (w 0x158c1db875f0f5a 0x25942c184710c96 0x1e143d0876b0c0e 0x1d143a687bf0eba))))) (q (q (q (q (w 0x1c0e1e8859d09c2 0x181a390c59d0b05 0x1384236874912b6 0x1c0e2ce83d10e06) (w 0x1c0a392c725076d 0x22445c383d10426 0x112422282f71142 0x2154446843f0be2)) (q (w 0x175c2dd888f112a 0x24ca381c89d1132 0x13c43fc839f037a 0x1e3438c87a90cea) (w 0x156c23586070f16 0x1c0c1e584bd097e 0x223c44b889d0b3a 0x33c24e85d70c3e))) (q (q (w 0x199c44486651132 0x1d36533839a8e07 0x1d140d787bf0e26 0x84c60084e11072) (w 0x2e3c59f889107a2 0xf2c25484bd097e 0x222438185eb0bda 0x127433286671132)) (q (w 0x33e4478897019e 0x1cfc5d7811109d1 0x27ac20c82f68223 0x106c5ad47038796) (w 0x167c0da893e8e8b 0x129424f801d175e 0x1efc3c284e109ce 0x1f0c3d387490f7a)))) (q (q (q (w 0x1e3439b845708a6 0x140a2cfc3d10f8a 0x1ca41db476382aa 0x1dae2a686948e53) (w 0x1d5a3c5c1b309f1 0x5dc28b47578eba 0x215e5f987368f67 0x227249fc1170641)) (q (w 0x26924adc8991302 0x1a543de87bf0f0a 0x122c4fbc89d1132 0x1fe427882cc941f) (w 0x2eec24d81bd059b 0x2d8250dc55b078a 0x14bc3454b5b8912 0x173c031842497b7))) (q (q (w 0x149c4c44bed8ba2 0x1a2a5fbcb8f17e7 0x2fee3298bf98a72 0x1da2601c68b1141) (w 0x13ec5f68c098aba 0x22441e883c5111e 0xf445044c0b9132 0x8cc16883489413)) (q (w 0x1c7c2e8863f0e1a 0x1a543b487c90aba 0x5cc40d888b06ee 0x4f4504883902be) (w 0x224c29385130426 0x228433388891816 0x22441e880cf17f2 0x1024088470d9132)))))) (q (q (q (q (q (w 0x114c2d081f7081a 0x1d9c39b85830b12 0x1f143d3878d0e92 0x2fb42ae86950f86) (w 0x225442a888d09f6 0xf143338889111e 0x44644883d1096a 0x143c203885708a5)) (q (w 0x11ac08888930a4e 0x22441e8870d16c2 0x4460678899112e 0x140c35181530005) (w 0x1d8407884070eb6 0x12940fb87f90b9e 0x13ac278855d0ac6 0x30043b484e90b0e))) (q (q (w 0x16ec44a8855111a 0x45c44c889d0b3a 0x1d243e087b50ea6 0x1dac3e187a70ece) (w 0x50c0dc881a8813 0x13443fc80f10a02 0x102433a84eb09e2 0x1efc3da87a10ea6)) (q (w 0x22243b587bd0f82 0x3c644c889d0b3a 0x102634a8ba90a01 0x3c441c8bfd17c1) (w 0x2fe445086670c3e 0x226444e859d019e 0x4445f9889316b6 0x1332078c0cf112e)))) (q (q (q (w 0x166c30c411181c2 0x10f460485ce881b 0x226444883d10426 0x1eb42388a2889a3) (w 0x158c41c875f0b3e 0x256c3b48c010c96 0x225442a888d0d2a 0x158e44e889907a2)) (q (w 0x158a2cfc9e50d15 0x10b444485bb09a2 0x2dd45b0470d9122 0x22843a288930e1a) (w 0x33c30f87030b3e 0x223c07883cb0cce 0x2fdc38140f1912e 0x1c364478897170e))) (q (q (w 0x226439bc48b1349 0x114a3a4c46b113a 0x1d24448875387a2 0x1e943d387350f12) (w 0x131c2ad846b0ce2 0x22742ce8641098a 0x13444c047499132 0x22743a483cb0e06)) (q (w 0x222444c888f112e 0x173c20386410cce 0x33c38680f10c5a 0x84c398845289a3) (w 0x1224263889107a2 0x13445b0846b16ea 0x222444c888f112e 0x173c20386410cce))))) (q (q (q (q (w 0x33c38680f10c5a 0xd44138825881e3 0x3c633280f089a3 0x1ec4386ca670d01) (w 0x50c28087510f7e 0x1cc6450881b0a96 0x1f523a4c0790335 0x11ac39b475180f2)) (q (w 0x1d7e1d98adc8e6f 0x159a2cac3ad0b29 0x73c17d456783a2 0x8360e5820c85f7) (w 0x12ba32dc57b0cb5 0x15ec32f44af8762 0x19862bd86608cbf 0xfa22b5c1d10ad5))) (q (q (w 0xeb41f143e9875a 0xbe60e782f887c7 0x96a12cc1cd04b1 0x73412f425b839a) (w 0x9760e6825c84bf 0x12c2212c3af0849 0xec425944b18762 0x8460e582108967)) (q (w 0x98232ec57b0cb9 0xebc2144261839a 0x17f62bc85fc8853 0x10aa213c3af084d) (w 0x15dc2da442b875e 0x16e62bb85b88b6b 0x17ea300c5790c01 0x15dc2db45fb8af2)))) (q (q (q (w 0x1d9e04e8a6c8b6f 0x2c1a3b4c3b11651 0x7442b4476b8af6 0x1e262bd8bb88ad3) (w 0x1342331c4c70cc5 0x15bc2d444d1839e 0x19462b986508b53 0x104a20ac3a70829)) (q (w 0x7141234413874e 0xb9e0e382e6848f 0x7e2172c1c705c9 0x15c42f441f98386) (w 0x179e2b885e68bd3 0x912253c3a9094d 0x70c0fe4245838a 0x7ee0e181fa83fb))) (q (q (w 0x15821ecc3a507b1 0x15e459645618392 0x1e962a6894a8f1b 0x2c6a3dec09b16d1) (w 0x27455f47bf959a 0x1f0e29d8bba8f83 0x2eba3e2c1c51561 0xea439f43a7874e)) (q (w 0xf961d683e48e7f 0x28ea4a5c1cd1609 0x132452a495b8026 0x1a8e35180029413) (w 0xa352c6a50005 0x1a74001469b8d36 0xe34f80028d3b 0x74a34fc6d103a5))))))) (q (q (q (q (q (q (w 0x1b540e946d18da6 0x1b5636b81d28da7 0x8720e9c6d903a5 0x1b9c136421d8dc2) (w 0xc1637d830484db 0xeda36bc723076d 0x1f2434a43b78e4e 0x9b63da826c8d2b)) (q (w 0x1ae2182c7b50609 0x1d7435d46b98f4e 0x1b063ae86c08d77 0x1af235bc71f0d6d) (w 0x1c7c36146bd8e3e 0x87638f821c8d87 0x1b8a36cc7ad0db9 0x1ebc34d46dd8f5a))) (q (q (w 0x1b463d786d08d37 0x1a7236bc7af0dad 0x1e7c369469d8f3e 0x1b863cf87248da7) (w 0x1b52001c7830005 0x1e0c1db46d58f06 0x1a8e3ad86a2876f 0x1a92371c75b0e51)) (q (w 0x72c00b46a58e22 0x7660ec80168397 0x5a0e8c1d1002d 0x73400b41c18382) (w 0x73e0e78016839b 0x5a0ebc1d7002d 0x21c400b46e790c6 0x1c4641b80168df7)))) (q (q (q (w 0x5a38fc877002d 0x21fc00b47239106 0x1c9e40c80168e4b 0x5a394c87b002d) (w 0x240f340178fa6 0x3e00781e68013 0x79a009c01303cd 0xeac2b041e790ca)) (q (w 0xecc2b345618ada 0x15ae2ba856a8eb7 0x1e222b4c3b30ad1 0x15ec331475d8982) (w 0x7461d981d08cc7 0x1b9a0e0c8610381 0x236437d43a38746 0x79e46d81e68dcf))) (q (q (w 0x1c4237dc4450f19 0x237c38f47119082 0x1c8e47487228e3f 0x1c9a392c8e50e49) (w 0x238439447279042 0x5e3ee80168e53 0x2f0a1f3c55107cd 0x154460047838a9a)) (q (w 0x1e36053895a8f13 0x11ac2458b3f13ed 0x2e3c31b855b17da 0xf2c25484bf097a) (w 0x3c40678897111e 0x13a40cb84588f3f 0x291450289cd0a0a 0x1e9e5f389e317e2))))) (q (q (q (q (w 0x224c5b082130ac5 0x106c21d843d07a2 0x173c4508b871122 0x18dc444859f0e06) (w 0xf1421686670c5e 0x225c44788990f3e 0x3c406785bb0c3e 0x102c3a940cf8cca)) (q (w 0x2282109c89101e3 0x181c2eb85d90b3e 0x226c44b888f0b3a 0x29143994563819e) (w 0x11ac24482128ea7 0x76c2db861c8f3f 0x2d843d6caa104f2 0x1e7c5078a1a8f5f))) (q (q (w 0x224c5c78bf1139a 0x1ed62ad846b1132 0x73a3e4c96d1305 0x22723e9c00f0012) (w 0x11ac24785638ac6 0x20de1b5839a9033 0x84e235847d0425 0x186a431c40b1755)) (q (w 0x2a944b248658892 0x16842d1897890e3 0x21ee02f825c90ef 0x21fe00680db1555) (w 0x182a441c94f0739 0x260e499895b8b66 0x1be2504c0791411 0x283427146f98d46)))) (q (q (q (w 0x1e2c2ad4a0f8ce6 0x28a620b82f69437 0x226c235879f0ac5 0x158e5c78893019e) (w 0x1e7e40d896d1761 0x14e429d8a3b9142 0x2e3c44788970796 0x131432987b494ab)) (q (w 0x1ed6067889b0c82 0x18fc3fc82d11825 0x158c2ad84bd09ea 0x2fc43c289cd0f6a) (w 0x22642b38a5512da 0x225c1e586671112 0x158e0678b8f111e 0x22744d2893315e9))) (q (q (w 0x226423584890916 0x16745e3889c8f6b 0x27ec38b87a10cea 0x42c16883210d56) (w 0x13d426287f90c7e 0x22643da855b09d6 0x12a40678bb30ace 0x223c44b83cb0a4e)) (q (w 0x13d633388890ac6 0x7dc23880490e7d 0x181c22c850309fe 0x1e144e687570b0e) (w 0x25b45f8896716a6 0x167420583d113c6 0x228444e88910bb2 0x27942218b6105ee)))))) (q (q (q (q (q (w 0x223c28c8449087a 0x226442a8895112e 0x13d421686671112 0x33c44d8893171e) (w 0x1ed60a183e68ac7 0x6e40d9881b1072 0x2734109855b09f2 0x158c34a8bf1090e)) (q (w 0xf1433388891132 0x226c4498b8f09ea 0x17d45b040cf819e 0x18bc2d988188427) (w 0x10ec23e850f170e 0x45c50445638a52 0x6cc0de88390faa 0x224427584f907a2))) (q (q (w 0x14a42b18a290ab6 0x222427a83c5019e 0x33e44c888f0cce 0x116427aca4b0335) (w 0x118402e84288ac7 0x9e4550481988ce 0x17f2504c6170c3a 0x2fe4525c68f04f6)) (q (w 0x122c499860a94ab 0xdfc3534a6d88d6 0xf4c1e78aac9563 0x12643a88454957f) (w 0x148c5e4475188d6 0x24cc2398af6959b 0xe7a56ec1bb0faa 0x2fbc1ce4af79426)))) (q (q (q (w 0x2c1e13c8a92960b 0x97242bc85708a9 0x2d5c4d44b1b80b6 0x255c33a4b2986be) (w 0xa942cd8b2d873e 0x2bda5adc61b0c2e 0x13d422a4b69968e 0x2ea6003817c89eb)) (q (w 0x13d603c847309e9 0x104a4adc5d912b5 0x222a209c5c100a6 0xe6c40d836d02d2) (w 0x12742894bab976e 0x143a5d8c13d175f 0x25a45d14bb98876 0x33e33280ce9777))) (q (q (w 0x2f0e5338be90d01 0x14025f4c94f0e99 0x291c2714bf993b6 0x128c27881070a02) (w 0x1c063808bb697fb 0x14645338a9b176d 0x2284321853b1036 0xf2c067889f0a72)) (q (w 0x283a54dc88f112e 0x50c5dd4a0f8216 0x3026509839a9803 0x1a02605c5d70c35) (w 0x2fe61bb814b17f2 0x1740028a4f08cd 0x25241cf4c118852 0x20e4278810709c6))))) (q (q (q (q (w 0x6e40d789330ff2 0x50c5fe4c158376 0x6d40de88390ff2 0x20e460087f89833) (w 0x300624d81b5037a 0x11441d384ef09c1 0x2f4c0cd810f022a 0x14144b38bff0d5e)) (q (w 0x1a3a60dcbe7148a 0x27443404c1d8982 0x274632185230702 0x180260fc38d0d1d) (w 0x308e2ea8c2184ea 0x148c54c4c258b9e 0x2cc45364c278c86 0x25b43898785073a))) (q (q (w 0x309c450848b1266 0x128c60a881b1802 0x33c44f889d1536 0x72a598ca9b0ab6) (w 0xd946044c018062 0x30ae450868f1853 0xd941d04c2d984e 0x206a618c94f185f)) (q (w 0x13142518c15185a 0x225c1e5889d1662 0x33c44f8a9b111e 0x13c40838bd89663) (w 0x16a4352876e982b 0x22243348898985b 0x206c0a18c1a9867 0x30d60d981b91072)))) (q (q (q (w 0x215444a84f10ff2 0x215444a8c34986f 0xe6c57d8672986b 0x1d3c505894f0f42) (w 0x42c1e88c3295f7 0x228457d84e309c2 0x30dc61a87f9174e 0x30ce59f88910946)) (q (w 0x30ca53cc07914f1 0x223c44b83cb096a 0x30ce067889f1536 0x1314615cba71855) (w 0xf2c5988c3309d6 0x227c54d888f112e 0x2a145e04b31819e 0x2a16321855f12ca))) (q (q (w 0x2da2619c1730a29 0x30d627887f9037a 0x2fa25d5ca131755 0x1274271874f15f6) (w 0x41c5dd813d0a26 0x6d40de88390ff2 0x225c1e5849b0f86 0x2a6c2ad8c35111e)) (q (w 0x2bee2458b688f87 0x1f0a5ddc06f08d1 0x224c54d855b15f6 0x11409d47c39662) (w 0x1b2c4e6875095f7 0x27f2365c0790336 0xb325f4c7f909e2 0x1d2441c81af0366))))))))) (q (q (q (q (q (q (q (q (w 0x4f433b864312d2 0x126436587d4859b 0x20e40d98be88d97 0x1a2c1b286410d96) (w 0xb3445085eb0d22 0x144c5d98407027a 0x33c44f888f0a1e 0x12643ea8b3f1122)) (q (w 0x3052166ca9b0ab6 0x29e441c46cb80f2 0x13c461549698366 0x4f44b48a798ff2) (w 0x259c4e7875092d3 0x29e444881b31072 0x13044b48515080e 0x223c44b83cb059a))) (q (q (w 0x2cfc44880cf113e 0x2a6c2ad84990faa 0xb3659888930f86 0x2eac4508c291731) (w 0xb3425e84c50a26 0x225c1e58b311126 0x206a166ca9b111e 0xb5418f4751984e)) (q (w 0x1a9c0f488890f87 0x169c39585990cd2 0x17742ed859b0b4a 0x1cdc536860d1132) (w 0x1c4c38c89fb14fe 0x226c2b5893312be 0x262422d889d0faa 0x143c5c38b3f0916)))) (q (q (q (w 0x21544468895111e 0x11ac44f8b8f096a 0x175c60144b58ab6 0x29fc3398a6d0c86) (w 0x257c38b871912aa 0x1fe43ea889d09e2 0x2e1c0d981b5167e 0x156c25a84c10992)) (q (w 0x2c942df44b5913e 0x1c4c3218a831142 0x28841cd89fd0c42 0x101c067889f06d6) (w 0x57c44d888b1036 0x144c5fb813d02e6 0x2e3c2648b870a1e 0x12d427584bd098a))) (q (q (w 0x225c1e580cf059a 0xe6a166ca9b111e 0x25b438984b586da 0x18862918bf88bbb) (w 0x17862f185e112f1 0x27f22f1c36d13f9 0x2c1c30b47378702 0x25e6083896a92d3)) (q (w 0x1a2a1ecc72d07b1 0x4f4289472d9496 0x101c09e85149497 0x2a6e20e8c2494f3) (w 0xe7a583c36d1429 0x148c280471d8e3a 0x24cc1cf4b258286 0x2eae18b86909663))))) (q (q (q (q (w 0x227434a894f1661 0x2fa61668491091e 0x6e43ea86cb0ff1 0x148c39846cb8376) (w 0x1cc640d86770c86 0x306c522851d0a01 0x197a5fbc14317ce 0x6ec5984bf9862e)) (q (w 0x1a5440d894f1807 0xa944e84c15984e 0x112429f861b1036 0x305444e848f0ab6) (w 0x3056067889f059a 0x228429e8be90ab5 0x2fa644982cd182a 0x25ba60ac13d147d))) (q (q (w 0x190c2f686170b36 0x1a2c5fc869092df 0x306e21e85ce97f3 0x15162a185450795) (w 0x2dfa612c6a70f01 0x309e5fc8b7f8986 0x179a614c5d90cf9 0xfdc30b45e78efe)) (q (w 0xffc30c4c3587f6 0x7422c4c378c36 0x173a61cc3d309ce 0x10c42294c3b8aca) (w 0x743524435886a 0x1d0c22b8453009a 0x138427380c5094e 0x17b420d85ce8e87)))) (q (q (q (w 0x190455b868e987b 0x30a63218c28987f 0x31060bb84230a29 0x310e1b1838b04b9) (w 0xbe2622c62d0ba1 0xd8c623c35f0612 0xff420089bc9893 0x31360b2835e9897)) (q (w 0x313e28a80db0961 0xf14294841b0e8a 0x156c2758ba698a3 0x225c4478b7518a7) (w 0x13ac4b74c558782 0x25be166848f17d2 0x1b2e0d786cb1071 0x28222eec5dd1141))) (q (q (w 0x17744454c578802 0x227c628896e8bbb 0x123c629496f859a 0x128c4314c59859a) (w 0x1464294889318b7 0xb344b7889b18b2 0x315444f496f913e 0x14642968bc298ab)) (q (w 0x25bc44f864318aa 0x13ac6154bc39142 0x151a62ac4930ab6 0x224c2518c550d96) (w 0x196c1df889f1786 0x25be450896f0782 0x1c3628c852d0e19 0x1cc625186cb0e61)))))) (q (q (q (q (q (w 0x2f8a5e1c115074d 0x226444483d10216 0x13825f1c6650cce 0x2f8c3fc4c5587a2) (w 0x124c2ad84eb09ee 0x14b43cf4be3819e 0x1e7e4b788a117c6 0x42c3328be51131)) (q (w 0x33c27584f70ff2 0x1e4085896a97c7 0x6bc3ea87f91072 0x156c2a381bb0372) (w 0xefc333888917c6 0x25bc06784930782 0x6e4533479f8f3e 0x12c24b7c55b09f2))) (q (q (w 0x10ec287851502ea 0x226c2ec867f12de 0x227c321852918a2 0x25be16683c51142) (w 0x2fa439886cf09f1 0xb341e2896f1126 0x2f9c50f85dd1142 0x177644f879f113a)) (q (w 0x2f9c50f870d18a5 0x21fa367c8a10c86 0x2cc444e470d81ba 0x1a544a786cf092a) (w 0x1b2c3a846cf913e 0x177436788930946 0x1776450889f0f3e 0xe6c40d867b15b9)))) (q (q (q (w 0x1a544a7897b176e 0x125459846cf89d6 0x253c45086cf0ab6 0x33c3cf889d0d2a) (w 0x14b43a646cf8bba 0x1cc63678695129e 0x1b3c3988c030a8d 0x1e7c44e8695129e)) (q (w 0x177406783c1077e 0x1b3e15981d28bbb 0x18fa398c24f0c01 0x1cc42e745c98b92) (w 0x123c16647318baa 0x28223a6c55b0926 0x1b3a3a8c3bf0b56 0x25ec1cf86e30c8e))) (q (q (w 0x2a742d385a51566 0x25b442a888d112a 0x1a544a789e312aa 0x22742ad86cf89d6) (w 0x17745fc85f5088a 0x1e7e21683c5113e 0xb3243fc5f517f1 0x12544c1479f8f3e)) (q (w 0x1d342ad889d08d6 0xf042ee8bf90bae 0x109c28a479f8f3e 0x12c400680db111b) (w 0xd945cc496f9766 0x253c4bd839b0c82 0x13ac2ee89838d2a 0x19044bd479f8f3e))))) (q (q (q (q (w 0x2a763a684eb1856 0x20e44a781b51661 0x22745fb8ab38d2a 0x128c365881b153a) (w 0x215444a879f1126 0x16ac3af46cb913e 0x1e7e2f589bd17da 0x14ac449851918b5)) (q (w 0x2a7644f85dd0d96 0x1a544a78c191661 0x258e239896295bb 0x226c3cf8add1139) (w 0x155c40d8893153a 0x279429e85410a56 0x225c44786cb0a32 0x1b2e44f85dd089a))) (q (q (w 0x1a544a78c3f12f5 0x1d3427585dd153b 0x125433289f68e9b 0x1b2c067855b08d6) (w 0x13ac54e474d8e9a 0x19423a6c5dd0e9a 0x226c3cd8863093e 0xac418189bd0daa)) (q (w 0xe6c2cd821b168e 0x13c44bd8675073e 0x6cc0da87f90faa 0x187c33b8855112a) (w 0x253c4f189550a32 0x224c36585570d2a 0x1e6e2ee874d0a56 0x12945e98bc30a05)))) (q (q (q (w 0x20e45fb8143093e 0x22545f38a450f36 0x206c28c83eb10aa 0x1d3429588930a82) (w 0x127e2ee86cb019e 0xf2a2eec5eb16b5 0x3082298c5350a62 0x14d62e785d50892)) (q (w 0x145424e840715d9 0x292c1f346cb8a26 0x110c49c474d893a 0x17b430b479b8986) (w 0x2156627850e8fab 0x22562f98a810d21 0x2f4249cc1630a25 0xe2c34849f78836))) (q (q (w 0x36417c4a4b8be6 0x912540c35b06be 0x1892576c69f0dba 0x1982598c9e30f2a) (w 0x9bc1654317862e 0xf041e282cc9787 0x2f8e5ba89bc97a3 0x1f525f2c4a318a9)) (q (w 0x1f1c5f247d596ea 0x52428e8aac8f8f 0x2fa613d868e97cb 0x143a5f6c1050331) (w 0xf2a5fbc449087e 0x5cc1af4c038886 0x30861bd839a9833 0x2152615c5f70d19))))))) (q (q (q (q (q (q (w 0x30fe54d8535078a 0x313e4c484bd10a9 0x314e23083f905ed 0x215262ac4bd1311) (w 0x9d412c4c59882e 0xaec36886f298b7 0x131c26089888577 0x31761e28c588de7)) (q (w 0x145261fc41d187d 0xb543134c5f8a62 0x17c45fc46498c92 0x16c2324c618796) (w 0x3152631c4210baa 0xf6c2304c558986 0x168c0f7858498cb 0x31a6552866e98cf))) (q (q (w 0x1192635c6230641 0x104c5e04c6d880e 0x31be21084648827 0x31c625681750a2d) (w 0x2b52639c43f0c2d 0x2dfc1e5447f88fe 0x1e9256ac5eb1896 0x10fc3d64c75822e)) (q (w 0x31ce6398a088f5b 0xd8a3d6c7ad16c1 0xd4c2894c7785ea 0x12a4347863f18f3) (w 0x1bdc1724c7b8ca6 0x31fe11985c498fb 0x11a2640c2d10c55 0x12ac2894c8387c2)))) (q (q (q (w 0x321e24e8938990b 0x24e2644c2430b89 0xf1443f4939895a 0x322e10f820c90ff) (w 0xf2a646c4450795 0xf142fe42138426 0x32461ee8466991f 0x1382649c4a309c5)) (q (w 0x190c4fe4c958946 0x32664d4835c992f 0x27ac23383f909f1 0x2244447889717a2) (w 0x128c5ec4c9b893e 0x1bc4bc4bd9820e 0x20e43fc8c9b12f3 0x27ac2ad81af0372))) (q (q (w 0x225c24f889117a2 0x291c2744c9b911e 0x26a41b04c9d89fe 0x282430b84210b96) (w 0x3274251889f16d2 0xf7408387831116 0x119c20383cd07f6 0x22445e889eb08ca)) (q (w 0xb344478897093e 0x20e43fc89790ff2 0x6340c781af0372 0x146429f852d1126) (w 0x31624bcc1bb1936 0x25e451d4b698a52 0x28ee4f28c6092f3 0x22742758bd91565))))) (q (q (q (q (w 0x119c03784f70ff2 0x22445e889eb07f2 0x28ec4478897093e 0x25e4447889717a2) (w 0x10b43674a3b913e 0x2062216c89d059a 0x10b41df86cf87f2 0x22445e889eb1476)) (q (w 0x224c4478897093e 0x279443f442d913e 0x25e44478897059a 0xfe462588189477) (w 0x10b451d8ab3877e 0x127c4488bd113d6 0x10b64bc888f112e 0x227c28c8add1125))) (q (q (w 0x10b42ad85411036 0x223c44b8bd113d6 0x22744bc849f1122 0x174405b8bc29477) (w 0xfec30d875f08ce 0x2f8c2f585ab0b62 0x27ac216855b13ca 0x223c44b897917a2)) (q (w 0x2b7624f88911476 0xfec30e82a515ed 0x28ec56e8bd99032 0x10b42ad89e50a7a) (w 0x127c4488bd113d6 0x10b64bc888f112e 0x22743328c0d1131 0x24ca51dc42d09d6)))) (q (q (q (w 0x1ed41cf8839036a 0x253c24386671112 0x206c44e88930d2a 0x28ec4bc855b0a82) (w 0x225c5e889eb085a 0x28ee24f8891111e 0x95c0bd80db0b91 0x19041ad835d0d1a)) (q (w 0xc843388ab705a2 0x1b1435589550e26 0x20e43da81170d92 0x1726444881b1126) (w 0x1b3e1df8ad50d9d 0x172408b87831115 0x172644488931072 0x6cc3fc84f10bb9))) (q (q (w 0x150428c86670b92 0x27ac367859b0ab6 0x2f8c1fd8b6f080e 0x33c447889717a2) (w 0x127c448842d1476 0xefc51d8bd912f2 0x2f444f5842d019e 0x223c44b849f1122)) (q (w 0x156c2758982819f 0x27ac4bc80cf0a56 0x2244447889717a2 0x4145da40cf893e) (w 0x127e32a868c885b 0x1a322e4c0dd0961 0x192c2f045dd84f2 0x110403546cf8c9a)))))) (q (q (q (q (q (w 0xd406b81ca8883 0x206e128835e8f07 0xa320acc15910b5 0xdac50a48398466) (w 0x223e12983629117 0x22e2448c36b0739 0x169c2f048938702 0x56c0ac45e18b4a)) (q (w 0x56e5f789ac82b3 0x207244bc25706c5 0x1ab45a84979835a 0xa9c154869e8d5b) (w 0x14fc29d83ca9307 0x28ee1b3839a8a77 0x2b7615382a903a5 0xd8a5e8c1730a2d))) (q (q (w 0x2fbe1af8bd98612 0x216a62cc61308cd 0x31864578013001e 0x322e01882971915) (w 0xa72630c00918c1 0xe343484c9b8b1a 0x327e04882a0993b 0xa82650c25306bd)) (q (w 0xafc14f4ca38c2a 0x5b408c81a8994b 0x328e2c68ca2994f 0x12ba654c09f08d1) (w 0x8441514cab897a 0xe41514cad9632 0x165630f8594995f 0x143a658c41d189d)))) (q (q (q (w 0xa72659c51501b6 0xe3c3474cb584be 0x294e0838a52996f 0x144a65cc36d192d) (w 0x119a65dc4c3097a 0x18fc3354cbd814e 0x10ec2144cbf8ace 0x330e65e84691983)) (q (w 0x175c2cd86191169 0x141452384e0998b 0x18fc262878a948f 0x5bc0b5885a998f) (w 0x174421f84249993 0x22bc6304ccb8baa 0x333617a835c98c3 0x333e2c583fb0b6d))) (q (q (w 0xab4596c59d1659 0x334e2cb821099a3 0x84266ac0370255 0x15946114cd7844a) (w 0x80c14e45659876 0xd7c06c835a9847 0x336613b861a9877 0x336e0a1854d0335)) (q (w 0x337631784c10cbd 0x1b2a66fca1d0a25 0x1eb2365cb271572 0x12142304c5798ae) (w 0x1d963b2862499c3 0x29d2671c30d05f1 0x1702672c1db057e 0x1ddc30485850506))))) (q (q (q (q (w 0xe5a673ca7f12fa 0x33ae13b8ce98612 0xe7a676c36b1611 0x3540e74a019402) (w 0x145425f8c0299df 0x33c61fb8c038a2e 0x1bf2660ccc108cd 0x255433846fd86d6)) (q (w 0x33d61288c4899e7 0x1ab615c86ad1359 0x33de0e681cb0545 0x33e61d683af16d9) (w 0x173a67dc10b0df9 0x119262dc5d518b6 0x1752678c46919e2 0x7b45574cfd883a))) (q (q (w 0x157c31241ed83ea 0x340616f862899ff 0x1a7a681c5d70ba5 0x2ae43144d058dba) (w 0x341e16f831e8c53 0x34261d5856d155d 0xc5a685c377105d 0x9ec30043178d0e)) (q (w 0x249c55e892e8d0f 0x343646487eb113a 0x343e0b680d70351 0xd8a621cc4306b9) (w 0x1c4c16889611072 0x20e6156899b1736 0x344625884bf0a29 0x340954d138f66)))) (q (q (q (w 0x2a9433f4d15800a 0x2cae1ee8b2a954b 0x121450483fb08cd 0x14bc60e8cde9a2f) (w 0x6a260ecb3b0782 0x12145274d1980de 0xb4c1b883489a37 0xdc60858a0085a7)) (q (w 0x6cc3f08b910556 0x34762a489d3036a 0x1a4268fc0a31511 0x26f421445f98bf2) (w 0x190c2cd843f13ba 0x25cc339867516b6 0x1c5c5ca89550912 0x2e34278839f19a2))) (q (q (w 0x2ddc3338669120e 0x1f8415581b31722 0x34862a489d3036a 0x19cc09886410221) (w 0x27ac2ab855909e2 0x347c4aa86b90966 0xe7c5c687170cca 0x27cc68e810b03e6)) (q (w 0x2ddc4fa80071a42 0xaac0d98b9111aa 0x15244e981b50fc2 0x1a941ec84e48223) (w 0x4cc039862307ea 0x13c414689fd0cea 0x1ae4483823306ca 0xd744b08a0b12aa)))))))) (q (q (q (q (q (q (q (w 0x1c4c38b866506c6 0x2e6c1cf8b8d05a2 0x347408581f303e2 0x2e44469886b0a9e) (w 0x6d43f082ab0366 0x2702039c54913a6 0x6a4199806f03d2 0x1cc455812305e2)) (q (w 0x15240da87e11466 0x1702039c0bd13a6 0x175c481823f0abe 0x166c2448b5b137a) (w 0x325c33a8b9513ba 0x241c5c684f119a2 0x15245bb86670cd2 0xb7c332890687b3))) (q (q (w 0x42c0f98b9b171a 0x25541ec89f31a3a 0x224438987171506 0x2dc40398b8b06d6) (w 0x1f845c882ab0222 0x6bc0da81b3104a 0x2dc2039c54913a6 0x4464e981250246)) (q (w 0x27921ecc6431211 0xb7c67643f587b6 0x12244b4861c9a3b 0x2e34334833a92d3) (w 0x166c4b48b9519a2 0x1c5c4aa84f10cea 0x1f845c882ab073e 0x274c03981b50366)))) (q (q (q (w 0x1ce140854916ee 0x182c34b85e50d3d 0x11d401e80e701c6 0xcee07481330262) (w 0x179600284210d31 0x25a638b89551691 0x6cc5c88d21873e 0x15240da87e10556)) (q (w 0x293a691c59b13a6 0xf46164d2587f6 0x4cc19d83b501c6 0x2b645d680e90262) (w 0x21ac47e857d16ae 0x274023854911a6 0x8dc684433b89e2 0xf459b85c30b7e))) (q (q (w 0x4c409980e701c6 0x1a645ab840715b2 0x16742d18903172a 0x21ac19d8b8d0bca) (w 0x1cc04e8047000a 0x348c0d7882516ee 0x1ae43898a8309e2 0x25545a4871914fe)) (q (w 0x1f84155839f0e2e 0x6cc5c88549036a 0x1a2c4ee403d93a6 0x29b4023c5d70d9e) (w 0x155c5ca85a70b4a 0x19cc320803d0912 0x1c644aa8a7f1692 0xaac278839f0e2e))))) (q (q (q (q (w 0x6d40d987e11722 0x1524469886b11fa 0xf65bb89d30502 0x32fa039c3f9149d) (w 0x1904332863f0b9a 0x13c464b89fd120e 0x6cc5c8838111aa 0x15244e981af104a)) (q (w 0xf44f38b7708ca 0xa8c2a489d30a9e 0x1c4c4fd832303d2 0x4444f980fb176e) (w 0xdc6778b7101ae 0x279c5bb8b8f08ce 0x209446a854f007a 0xcee2a489d3035e))) (q (q (w 0xf1429e843f17f1 0x2e2c1b182530852 0x68423289071a3a 0x27cc07d833b13ba) (w 0x119c01b8cef0222 0x209446a854f13ce 0x2e3c2a489d3035e 0x27f219dcb77007a)) (q (w 0x2e2c31f836b0c82 0xefc21482530b9a 0x19943df8a4f09e2 0x2dc467780d70676) (w 0x209446a80370222 0x11940d98b91035e 0x279c5bb8b8f08ce 0x153c2a489d3007a)))) (q (q (q (w 0x7a435987128223 0xcee1b58cfb0736 0x156c663855f120d 0x1c4c2578a830b8a) (w 0x1d6c1cf83c5087a 0x94c15289030852 0xa8c150823306ae 0x347c1ee8039171a)) (q (w 0xcec5c58a3302d6 0x6cc5c881af104a 0x2ddc232840708ce 0x279c08881a9027a) (w 0xf45c7854f0a92 0x1a443d6433b93a6 0x89c21e843f059e 0x94c12483330852))) (q (q (w 0xa8c150835706aa 0x28cc68f83dd0072 0xed60d4846708ca 0xed441288371715) (w 0x2ddc0da833b1156 0x279c08881af13ea 0xf45c7854f0a92 0x2c4c2e845a793a6)) (q (w 0x156c2a389bd059e 0xfe42ae8429053e 0x34942c483bf0782 0x7a41048b8d149e) (w 0xd3411982a31632 0x169c38989771282 0x2e2c0be836b000e 0x4f419d88ab076a)))))) (q (q (q (q (q (w 0x6d44fa81110352 0xf3423281af104a 0x279c5bb8b8f08ce 0x153c2a489d3007a) (w 0xa8c1988d148223 0x44403080630352 0x2e3c2a789e708ca 0x6cc2a48b77007a)) (q (w 0x13c4596411193a6 0x22ac1048b8d0677 0xf45c781e906e2 0x2e5415c81b31722) (w 0x1f845bb81110912 0xed64e98549036a 0x182c2d28641008d 0x255453f8b490ce6))) (q (q (w 0x13c41cf87170e32 0xa8413782cf042a 0x2e5415c83b50546 0x44423584890aae) (w 0x6d40d987e11722 0x234c01e8b8f13ce 0x274c2a488fd10d6 0x2aba01ecb770a9e)) (q (w 0x189a023c06500ce 0x10fc2ea40658abe 0x2243e741118ba2 0x1dc3ef43b580f6) (w 0x115a1dac3b51086 0x11cc30645a787a2 0x1bb637682908d67 0x2862469c08912d5)))) (q (q (q (w 0x45c27149dd83e6 0x27ce20d8b5493cf 0x22f442181411045 0x213c0a0882e93eb) (w 0x17bc2e84a199192 0x2cb608b8bb494db 0x6362ad818d0a8d 0xd7a59bcbb71029)) (q (w 0x1a1e08885d10d0e 0x91612286a30dc9 0x246400780090e45 0x3c004885e96ab) (w 0x186c45a4b719186 0x2e3623584731717 0xa723a9c75308a9 0x3c00481cd0396))) (q (q (w 0x1646004b8f83ce 0x2dc25cac29f053a 0x1a4445c4b718026 0xd7a5d6c5190a46) (w 0x30ec5ca4bb582de 0x2e3e0098b8e9803 0x924600cc0106bd 0x240078710985b)) (q (w 0x212642480131092 0x331e34684c70cbd 0xc9c1ad4cfb8d22 0x349e55286709a47) (w 0x2a82679c59d19e5 0x34a630c861d088a 0x34ae08c816b0351 0xa8412580a10399))))) (q (q (q (q (w 0x145a696c2bf053a 0x199c2584d2f81ba 0x34ce2b48cca9a63 0xa7269ac30f06b5) (w 0x292a69bc2270442 0x17ce1c585f3198e 0x12ba663c38b1501 0x2ce432f4d39897e)) (q (w 0x2fa65f4868a9673 0x34ee151824d158d 0xd7a69ec5f719c9 0x34d269fc249162a) (w 0x88414d4307860e 0x2ce432e4221844e 0x19765ba861c844f 0x3a259cc5eb0c31))) (q (q (w 0x102c22940e98212 0x34d620584548213 0x28404a809b002d 0x1fa415e87d29a83) (w 0xa641b14d439222 0x145c4b884269a8b 0x352659e88f89a8f 0x1fb26a5c6431251)) (q (w 0x22c26a6c7ef0c86 0x11242fe4d4f8abe 0x354e1298cca9aa3 0x32fa6aac2530ba9) (w 0x16643354d578cca 0xefc1e085469ab3 0x94c33285669ab7 0x333406d8c3b0c7e)))) (q (q (q (w 0x17644264567802a 0x1a346a8868e9abb 0x34e26afc3131aa3 0xa82284c63f0a12) (w 0x80464f4d618416 0x124424a83ca9ac7 0xbc01a82a08923 0xb0c15f8848892b)) (q (w 0x359e1268a6c9acb 0x35a604780930e21 0xab46b5c59d0c11 0xee45ba87509adb) (w 0x2eac57f47518782 0x27943484bab8bd6 0x152c20588569adf 0x35c6030817890af))) (q (q (w 0x1a326b9cb750ab5 0x102c4224d758bd6 0x35e620585029aef 0x160a6bdc1690a25) (w 0x176439c47658eca 0x35f611f85c08e73 0x1192507c4f1141d 0x2642324d7f883a)) (q (w 0x7841ca4d818916 0x25fc5f843938726 0x13c43fe43958abe 0x360e27887f892ff) (w 0x16e26c2c4f10ff5 0x13c43fb4d8787fe 0x78c13d8a749b13 0xf041e2849a9b17))))))) (q (q (q (q (q (q (w 0x5b40b881ca9b1b 0x3646205892a9b1f 0x364e150805b0539 0x365624484990769) (w 0x365e11582250541 0x24ea68bc3bf1a2d 0x6a26ccc3bf0852 0x366e09182f11a8a)) (q (w 0x21a26cec09b14e5 0x33ba6cfc1cb19f2 0x36861ae835f04a2 0xf2a6d1c0891151) (w 0x47442d4da58cb2 0xecc2b541198232 0x15a62ba85688ad7 0x1e0a37dc2790df5))) (q (q (w 0x131c18b47838762 0x110602b8440862f 0x334a2ffc5790bfd 0x25c6b44cd38072) (w 0x46608f81189ad3 0x1d8a5edc65317b5 0x4c3e947638a9a 0x279e2a889e68fa7)) (q (w 0x34f2649c5491925 0x152c5e44d3d83c6 0x3c62a580f09793 0x1d22592c54d1649) (w 0x152c56647498aa6 0x268e2a689a2959b 0x2fd2559c3fd1565 0x7246844bf58aa2)))) (q (q (q (w 0x17ce0f085f29a13 0x2eca3c6c0150f19 0x15245fe4da793f2 0x1f1e2a587c697fb) (w 0x912601cb3b1805 0xf2460e4245838a 0x30e62a78c38983b 0x13d2514c3bf1451)) (q (w 0xee43cf44f58aa6 0x291e2a48a468f3f 0x31ea2f0c56f0bc1 0x15c4367452f8a5e) (w 0x7b60e181ec8d9f 0x294a43bc56f10ed 0x23846a14a538aa2 0x25be4fc896e98f7))) (q (q (w 0x4b23d3c5530f4d 0x1092094c129000e 0x4b62e785d100c6 0x32523e9c1e70fa5) (w 0xbd42b34c958a92 0x159e0f18ce485eb 0x218a672c00d19e9 0xefc3cf48638a96)) (q (w 0x330e0538cc28f3f 0x22a67ac2750bf9 0x1d7a045c69d0d6a 0x10a235ac5930c72) (w 0x2dc26a1c0610a16 0x1c0bc4b719186 0x2a644664da9800a 0x2b660378ad89533))))) (q (q (q (q (w 0x2ea26d5c55f0b09 0x10746784ba9800a 0xe42c78cd69b5b 0x36be13a825e8b1f) (w 0x36ba6d8c5cb00c6 0x2a826d7c29d1b26 0x346c5b64db3877e 0x15e430c4d1b96ba)) (q (w 0xf444924db58aee 0x19a41074db791f6 0x7fc53a4db983ba 0x36cc2db4dbb8412) (w 0x36f66cc8a4e9b67 0x18c34c4dbf9986 0x370e02f8b949b83 0x156a6e2c59d1249))) (q (q (w 0xf041e284bf0936 0x371e04c84668937 0x17442e7806304b1 0x3de26580f684b3) (w 0x33da6e4c0a31655 0x291a6e5c123024a 0x27c3884a478946 0x2945614dcd814a)) (q (w 0x374620e893a9b9f 0x374e2e881110c01 0x33da6eac59d1245 0x4941994dd78026) (w 0x48c0d44dd9840e 0x377620585c49bb7 0x5ea667cccf16dd 0x93414e4ddf81a6)))) (q (q (q (w 0x2c944ed86809bc3 0x1b6225806c93b7 0xd726f1c0590155 0x83c199487b90f6) (w 0x1a42107c00701a6 0x128c3124de58bee 0x17dc1138c2a9bcf 0x30ae2958690844f)) (q (w 0x2ff60a1852317f9 0x37a648c86431239 0x4c4ef864316a9 0x37ae6f48009001e) (w 0x7426f6c2530ba1 0x15d4004800f0026 0x37c617487d29bdf 0x23e26f9c0130395))) (q (q (w 0x24b26fac7ed08e6 0x241a6fbc92f0c86 0x1c3a6fcc8310a46 0x2bbc23446d58daa) (w 0x1e4c428470f814a 0x18fc332875a95df 0xd7c030817a9bf7 0xeb42304dfd9876)) (q (w 0x37fe2ac8c5398a6 0xd72700c59d0ce1 0x320a697c1751a5e 0x28f44594c83814a) (w 0x3002701c5d70bb2 0xeec3984e0584a6 0x11a398c3b3075e 0x6240c380e301ce)))))) (q (q (q (q (q (w 0x38e3338aee808f 0xd7a073c4230f65 0x2d420c3cdf10712 0xa7a0c4cb4d1582) (w 0x61c1b147b3858a 0x2b0604882a2830f 0x1c42577c0d306c5 0x7846af4e0780b2)) (q (w 0x38262788c929abf 0x354467d8c8f0cbd 0x382e2858dfc991f 0x33ea703c02f1c0d) (w 0x1742706cc8f04f2 0x1f3a707cdd304f2 0x36cc6944e11855e 0x16c03184649b67))) (q (q (w 0x38560ba8b949c27 0x1d0a70bc3d11085 0x42c4c3474387a2 0xb7c190498789e2) (w 0xc1c69b8dee9c33 0x38761c3835c9c37 0x387e4b389cf08b1 0x388661486651021)) (q (w 0x1f2a711c3810739 0x253c71182af036a 0x389628c8e210f76 0x2d74713c9e11721) (w 0xa7c11985c3080e 0x2a0c0538e23054a 0x1eec3d887f9129e 0x20044048e211c4a)))) (q (q (q (w 0x17642a887f30a32 0x1fc42968b909c43 0x389a710c80d1c42 0x203a712c8011012) (w 0xf6c5cb87511c42 0x14a429583cb1026 0x20247128b910a4e 0x31dc3354e219002)) (q (w 0x8cc11f87fd0f1a 0x1f2c1c082ab0dd2 0x28c04b87f90fee 0x1fcc409806f014e) (w 0x2c12712c80d0aa2 0x1f2c2ec83810572 0x389468b81b5101e 0x142c20e841f101a))) (q (q (w 0x14b43f88e210a32 0x200440485270796 0x1fcc29588130a52 0x17644064b058aa2) (w 0x175c30b85d3101e 0x8cc38a8a1f0d06 0xe0415586e9073a 0xfec03780970f96)) (q (w 0x2d7423084650ff2 0x14b43f88519160a 0x200440485270796 0x1fcc29588130a52) (w 0x2c162ab8b910aa2 0x2c145c8c54f1005 0x3c00987f6960b 0x388640480091012))))) (q (q (q (q (w 0x4c00780090e51 0x240e64e259222 0x244344e278026 0x38a64788013001e) (w 0x38ae47981f31151 0x268c716c1411049 0x157c4804e2f8336 0x38b60aa8e2c9c63)) (q (w 0x38ce451823f1165 0x14018825f053d 0x52c0aa88149c6b 0x38e60a1881e9c6f) (w 0x38ee3fe81071079 0x38f608b81070ff5 0x38fe0f981051015 0x34d64598d351151))) (q (q (w 0x1c7a720c00f002d 0x243400780130012 0x2d560098b549c87 0x1bbe14686ef08a9) (w 0x158a722c48d0c39 0x22422c45638aa6 0x45c1914e4787a2 0xab457a8d6c9c93)) (q (w 0x158e1e8856295eb 0x1802725c2ad0739 0x2240ce4e4d8896 0x196e262865a9c9f) (w 0x3946155807714d5 0x247a680c4a31a01 0x115c22a83d10816 0x39562ec8d7c9ca7)))) (q (q (q (w 0x276e1c0852313b5 0x1eca72bc4c509f1 0x82c2cc4e59812a 0x397610082a09cb7) (w 0x91a558c37b1561 0x108c2ea404b8096 0xa2c025828e9cbf 0x7ee01181fa8097)) (q (w 0x3986338867b0c11 0x2a22731c4ad161d 0x1bc6364e658126 0x2a5654a867e98db) (w 0x399e04c809513dd 0x1702539c08d14e5 0x27c14f4e698eee 0x39b620e8cb29cd7))) (q (q (w 0x2b1a737c4ad0a2d 0x81c1504e71814a 0x39d620e81369ce7 0x2a0c1a68a790b89) (w 0x54434b4a7992ee 0x39de20e897282a3 0x186a2f3c6d30bcd 0x10642e946d38932)) (q (w 0x187273dc5ed1cf3 0x106c2e94e7d8932 0x10744e94e7f8bda 0xa9424a4e8193de) (w 0x8cc152829e9d07 0x3a1e23e8a289d0b 0xa6a5b4c3c516d1 0xc7a744c06f03d2)))))))))) (q (q (q (q (q (w 0x44c34b4e8b83d2 0x3a3e2d68b389d1b 0x335a748cc371439 0x1b145534cd78062) (w 0x3a4e4f5855a954f 0x2c2a74ac6d90d3d 0x14ac4e94b0b8612 0x3a664a7839a9d2f)) (q (w 0xf2a1b9c3730d3d 0x3a6e30d8a7d0892 0x3a7614881970649 0x1a7c0a6c14d02a1) (w 0xdd40f881eb02a3 0xd3c1a482d31d3a 0x1a5435887050de2 0xdd60868e8c85a7))) (q (q (w 0x3a36041807d0d45 0x186a74ec6530d1d 0x8fc4dc4e9f8bd6 0x130e2618e9a9373) (w 0x142274dc4eb0ab5 0x1872284c63f01b6 0x17c6784ea18912 0xd22751c5d515c2)) (q (w 0x157c3154ea5847e 0x32d66c98cb49d4f 0x284c4cd4ea983fe 0x125e24b8b329427) (w 0x19c433a84bb0ca1 0x194661285e88977 0x17a2612c40708c5 0x171435384330f02)))) (q (q (q (w 0x2c9c2e247819afa 0x19ba6bec55f17ce 0xf2a1f6c58307da 0x25545e34eab8b62) (w 0x16fc3bd8775129e 0x31b663685c29d5b 0x3abe41886431065 0x2b12758c07b0519)) (q (w 0x1be41734eb38946 0xe141c48c6085cf 0x31361288c4c8df3 0xd741b18271072d) (w 0x1a7435f81569d6b 0x1afe05282a082af 0x3ade1d283a909d1 0x7a414382a1019d))) (q (q (w 0xb9a75cc2a500de 0x3582173c1c7018e 0xf342314d61814a 0x3af615a839e9d77) (w 0x45c508ca1107cd 0xe0e36a83829d7f 0x55a36ac3811045 0xd8a760c07f010a)) (q (w 0x3b0e129835f19d2 0xa8a560c2531581 0x1bc5fa4ec5814a 0x3b2603b87cc9d8f) (w 0x2c92022c4030089 0x25b455d4ecb8946 0x92415e829e9577 0x368e6d1883a9d9b))))) (q (w 0x3b3e71e810b0fe5 0x393a536c24f14d9 0xab450a4e4f820e 0x79c0078e269da3) (w 0x39e62f88e789c4f 0x3b4e009800f02f5 0x76ac0770fd5 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(30,1785951),(32,16617053857904989653505839888341221385),(34,1049431081818857606),(35,3166841946425577600608726120151796729356886022),(37,747805852612901954708832616486),(50,13651113095330943262770),(54,1067447680156934282),(57,126458401448070),(69,1582191371073917348503010435743750),(103,11677712430),(113,1135007722015465502),(115,1058466323049701515),(116,3122240455364105195389047207106953556619509767),(120,12322906983029065515087),(121,65289853400927223210492040),(123,1103480874954039442),(124,121508719665298),(132,100949253964441708053258310),(136,129207784546474),(140,716156463526002742),(148,100066162573463),(150,8707921672962785788108),(154,113813011087441),(155,114363102478471),(166,117570471193471488694116358),(168,16616688732437931716369072554770653190),(171,1825580289944514897476308764278790),(172,6715331001493094449206),(173,4612172457768705810480),(195,68915671624569631903293594),(196,37783101309053563100954672),(198,76170370389031857075880091),(200,1950088878576943126),(224,80273610948643),(229,873790146729820294),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(233,14905419600110310195234),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(243,107214464712872),(246,2089335797133173826439968242941962),(252,10846928735012546469894),(253,10847144907794660253719),(254,10847144912192706764806),(262,819750800968704134),(263,569508035411287266775788642451),(264,1035927981128999046),(265,626470506145563411690359947458),(270,15975348768584749072392),(272,833262149740863630),(275,9335142504910625865901),(290,163425616307353245215308726278),(291,10994736881380184383498),(300,8707921672960638042284),(301,1053944579064430763),(302,1053937981860438154),(303,1053944578930204810),(304,1053944579064422538),(310,126034501461787381667807244),(349,2271877479334687806636249575604240),(358,112163609231406),(361,170157800717126471842226497721177003540511),(370,11289668611578937106450),(371,282270278373146871828672757766),(378,9003105586046356021395),(379,8486439136441897910466),(380,1089971177462849682),(381,1089973376486105234),(386,15385107008019447037972),(387,102816753819818),(395,134706416558269),(412,12416630957),(413,62129319575577),(414,21475221521),(419,7505387856700126030729720984199195),(423,423370803921633306),(440,30239791300633),(441,960671695881713977011655163933),(442,117570471175457090184601610),(449,2515266397298923014271456770277404),(457,138551150198940),(458,4243233078744483151910),(465,80273610948675),(467,2028466290842674116885172300431366),(474,927828394320977935),(475,14794739153262386675778),(492,1135026960717471834),(497,113263121064070),(498,596757225119620152176533700742),(499,157233854013466),(500,126457663250566),(502,113652235435006656753975369),(506,76473081513329574081519810),(516,423388948615282714),(518,132506990280809),(521,60154260313955814260865013033078472780),(522,12175328519691929477130),(530,981897982156300426),(531,1053955576194228362),(532,1053962173263995018),(533,1053962173398212746),(534,3468235611326772355086),(538,12322848430735546228806),(544,111611974123661),(572,247613398288011824690650169360),(575,8892357580805304344770),(576,8412670175645416308881),(579,3547423),(584,1026937277300359313),(586,96768768532615),(587,1085497268072161425),(589,8855410050012246818960),(591,1139544312226742453),(595,12470512453668838203410),(599,119860996235410),(600,133055135768722),(601,133055538421906),(602,21475860539),(605,13873626950668336824372),(609,72846193342493847952310448),(612,95668115595310),(616,851278747542053002),(622,522480785069367346),(634,4169319985712931749905),(644,9003105606939358675099),(663,9335147000265996673211),(664,8412710713539151020189),(666,9298240006267967611082),(669,1026942224498704541),(674,9335079443521531822237),(688,194621209362531),(689,3800385104238740717582),(690,76171292834334579537576138),(691,1085497268004839597),(692,1859767),(693,16242262243),(711,128106460790951),(714,124807925784691),(719,9335151509363786055874),(723,12322888963682015502350),(724,13282160193960348811304),(729,3022942),(730,131957033582760),(731,128108541313192),(732,131957033337000),(740,133055135768755),(750,1139544858761240749),(752,309519165997612314212440637474),(753,68727262085179),(754,1058472370161959051),(755,2271899778577775211286597128749090),(756,13429788193594314162220),(761,1139543762403811501),(764,1139531665762648237),(765,1135039063399416012),(766,1080994218401956012),(767,1135037413930541228),(768,1135039063399170220),(784,37783211930970660580843549),(788,1878064824006098994),(804,13651153627726985224245),(808,2515296122368525333366585419956258),(813,138554908754137),(814,8892375604000108069040),(815,134706416484532),(816,1135041812513849524),(817,16443482301),(835,76171182131347188388020378),(842,3539038),(843,14351864145614343323654),(844,1035941727305842822),(845,14499438098204019736582),(846,14647012050793696149510),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,2621617),(853,3449143),(854,4612194984014522048529),(855,3514655),(856,3547451),(857,13577312602188029493265),(858,15235178663),(859,3547409),(860,3449113),(861,3514649),(862,3547417),(863,932341891634348167),(864,3514653),(865,3547421),(866,3383583),(869,1032518465439651539981880352866),(870,15906570445),(871,309520375071023889232731373602),(872,14499591230488700059682),(873,132506990280849),(874,927827293534535741),(875,14499591248083033849922),(876,3186983),(877,990912328437547147),(878,3186987),(880,14647165200672710262850),(881,14942313105852063088706),(883,80273610948709),(884,270242369075757070),(885,32342381569822541354450958),(886,423364206314962958),(887,232756908816962640674497576974),(888,3547439),(889,1103511116020621519),(890,3186995),(892,6973711533059362496566),(893,130307833077937),(894,265742617134997526),(896,25569501213),(897,71032878431570647573921986),(898,3547447),(899,1058466322848465038),(900,3416379),(901,3039547),(902,1053958323832209555),(903,932356185352691847),(904,711649014735487006),(910,62129386946608),(911,1035908187906162790),(912,1612350795918622790),(913,1089951383434608754),(914,1080944184179867760),(915,702641815480746012),(916,1053922586415644778),(917,15052993570294320398402),(918,9335151511563212128460),(920,1135039063264878779),(923,68727262085149),(924,4612194984016132948048),(927,247615513981974117185715519494),(929,3813882065134531191873953667629440000544227362),(930,129207314825421),(932,1288072926217846801),(934,10552528522481978761247),(936,9298244509318174769353),(937,12802463769505168965646),(939,3514715),(941,15705358563),(942,16443400371),(943,16242229475),(945,12765561280205473407007),(946,35063091988392191936053318),(947,932332543839166510),(948,134706416476306),(949,134706416525492),(952,1634868794391068720),(953,78618302996522),(955,3481963),(960,33067857343278268256500813882572209388418291269666),(961,116009685147786),(964,48383209693215),(965,119311240331423),(966,70729798241776068778418319),(968,11142315338119445266446),(969,1134993975368638494),(970,3449203),(973,1026942225639678146),(975,626470808782878213465190285513),(978,1288079525166702614),(979,3357676760020258701343),(982,623994626214575619725585899720),(983,623994626214575619725585907912),(985,1085463728873414798),(986,1288079524898267165),(988,29059162141),(990,1058442130840871051),(991,8486322025257252348046),(992,986402128519168139),(993,1396179110094872614),(994,2170465435547780508135207559380998),(995,517970588104065103),(996,7785480286),(1001,1026919683100868776),(1002,72846451646456523369586882),(1019,684627416971264024),(1036,8634058125577939419334),(1037,846779546028163211),(1051,21475319837),(1052,56522964173095614076338190),(1060,810742502202261534),(1066,1089992070801293514),(1067,481935193277063182),(1069,819735405792378934),(1071,837749804301860922),(1073,481935743771099215),(1074,1085489020191482032),(1076,927821796849270862),(1078,981864992377716826),(1080,1715935237286715480),(1081,64080595611984007657504902),(1083,259998541189180248672323338274),(1085,70729097265498520043225259),(1087,1139543762806735053),(1089,29058629680),(1091,1135006073687965820),(1093,51681006321693),(1094,70730278001249820706291850),(1095,1058448728716075162),(1096,175925820260381),(1097,1135007165749575709),(1098,1139539913106604205),(1099,1058448728715903115),(1129,423381798836494358),(1177,95667176218673),(1178,196819561537603),(1179,196819561537571),(1180,1094495670428213395),(1181,113813011112078),(1182,1612398074985767010),(1183,170427993702431),(1184,3383655),(1185,2941249),(1186,2629919),(1187,1445707159513022486),(1188,2810177),(1189,626470808524592267935048097930),(1190,846779546229465235),(1191,3547457),(1192,3547184),(1193,2351152),(1194,3449209),(1195,3088705),(1196,7785480240),(1197,4612194984015461744688),(1198,3088753),(1199,21475762193),(1200,3383599),(1201,1657386792259280913),(1202,1693417239149863000),(1203,3506270),(1204,21542797337),(1205,51679127060494),(1206,3383390),(1207,73148646153823889913397452),(1208,120410617782426),(1209,132505044336775),(1210,4280153588489935061062),(1211,3383611),(1212,819742553087066140),(1213,7785398360),(1214,3481959),(1215,102264782659642),(1216,522479686094930008),(1217,14315123789751940145186),(1218,26391433527310),(1219,57178295943193),(1220,1058466873409683663),(1221,15839617219),(1222,68916778559838786648817806),(1223,3383667),(1224,1058448728514674830),(1225,11142297321521979711530),(1226,103366643630123),(1227,34156139261147557071765518),(1228,1094478076094898346),(1229,21475762223),(1230,26391433527334),(1231,1080949679992578107),(1232,1441271737995706427),(1233,1288079525166702606),(1234,13577587343757813801040),(1235,11142315338119512449038),(1236,8965991420966902775942),(1237,113812742217870),(1238,175930249535536),(1239,508966138500808752),(1240,4612194984016065790000),(1241,1085496714558021771),(1242,139104596893867),(1243,1445688469694529562),(1244,481918149437308975),(1245,68723436568618),(1246,1139543212648366288),(1247,7490080713748104462364),(1248,25841073528846),(1249,1026940025743884441),(1250,1139543212648317130),(1251,3468258128225397555214),(1252,6715330993791345016878),(1253,76168193357941247314985006),(1254,3481935),(1255,3514703),(1256,563013181447208989),(1257,14631026783),(1258,707150362641645626),(1259,3383643),(1260,2580767),(1261,4612208486017445126173),(1262,3800452647788931833870),(1263,1134987379708313724),(1264,8412710713539755106498),(1265,3440734),(1266,1139536064882999490),(1267,1540279456575709215),(1268,3481903),(1269,1026937277300465858),(1270,138549069316191),(1271,13825720415),(1272,878304192523108507),(1273,129207314784410),(1274,7600896314770914394139),(1275,1139539913509396685),(1276,14765744323),(1277,3383607),(1278,7785349180),(1279,2629943),(1280,30239791300630),(1281,16980418780),(1282,3449175),(1283,2810143),(1284,9298244509318241714380),(1285,3383639),(1286,3088727),(1287,522469239324860441),(1288,247725469376659478),(1289,7584071727),(1290,6308724784),(1291,932332544376094859),(1292,8855274911783164182555),(1293,990908480214335647),(1294,9335079443522806939842),(1295,3416445),(1296,32438948700186),(1297,270248416591085594),(1298,932341340804694166),(1299,932341891634380959),(1300,8486488676587890385090),(1301,16980418748),(1302,990912325216264334),(1303,846779546229497995),(1304,986391133402873998),(1305,842260551895662682),(1306,1058448728581857446),(1307,788217356300238987),(1308,842269348257251467),(1309,21475319861),(1310,1062978718233223343),(1311,103366643630131),(1312,139102919475354),(1313,3383631),(1314,3416411),(1315,4243161012902765838362),(1316,1135022013384884302),(1317,1139539913106481325),(1318,62871780463815627174445190),(1319,126457260597382),(1320,15369224287),(1321,396355252196155406),(1322,76473561182725833756418252),(1323,990912328639307915),(1324,13087522911),(1325,1040432130981970062),(1326,1035947768780996691),(1327,138548934582331),(1328,68725785362461),(1329,1035930179346415677),(1330,1089973374874959933),(1331,1135002774078464046),(1332,1612350795918393382),(1333,423364755332448270),(1334,1085496717980688557),(1335,8633787858466026315806),(1336,8929278060856559296542),(1337,842269899086766219),(1338,8892393619499202773160),(1339,8486340030308973068315),(1340,1022604971449958754996294475818),(1341,846779546565255338),(1342,132505715417264),(1343,3481969),(1344,8929070911221921120426),(1345,3383659),(1346,37783175123059703584325706),(1347,4612194984016065790032),(1348,1040445877024571527),(1349,463901001343180814),(1350,596758434119240261596547211430),(1351,76171219020309195453202601),(1352,846779546565034131),(1353,833263249520951440),(1354,68727262249020),(1355,68727262117948),(1356,9297996746458153828381),(1357,76171182131347190535807180),(1358,139102985633880),(1359,8929287095548503801968),(1360,1135037413930401964),(1361,102816753819802),(1362,1697925786780926012),(1363,2351164),(1364,517946946456313882),(1365,8633918497494601515146),(1366,2028448957264014187361744988487686),(1367,2028404384168011861222355525255174),(1368,15089999657227509891106),(1369,9335137988668561154249),(1370,6862832853051513225232),(1371,2621629),(1372,3416435),(1373,6308618257),(1374,4612167936026263822350),(1375,2028448958170856148560897942634506),(1376,8670811983992216232071),(1377,936862532081139847),(1378,1666400589322010674),(1379,8633913992245169733770),(1380,32989308600346),(1381,94012271190042),(1382,104576695564619044209549341),(1383,68723436503066),(1384,990912328639144095),(1385,914333540640047243),(1386,76473450479740094625972418),(1387,1711436585595797564),(1388,87421509361679),(1389,13208332681418425950255),(1390,14905419600110645796898),(1391,129207784136843),(1392,129207784038539),(1393,563013181715734583),(1394,24764096529),(1395,508966138500743185),(1396,206715770167384),(1397,1139543212648317098),(1398,2028384577127457100133599765872650),(1399,842270998262898835),(1400,517946396431851546),(1401,1058448728581857422),(1402,62129655570479),(1403,770096),(1404,139104597278781),(1405,4381495706021261461097490666356870),(1406,62266542601573591473905690),(1407,1139544862318485724),(1408,9335110971469111836861),(1409,76472970792326687528386754),(1410,121506236194840),(1411,68725785452592),(1412,32989040230422),(1413,139102986346675),(1414,21476286524),(1415,990912328639144083),(1416,139104060407989),(1417,130303873360014),(1418,103915594293390),(1419,1139531663749259406),(1420,96218677321870),(1421,1053937981860438159),(1422,788221204657979531),(1423,8633913992245169840270),(1424,11585073225236054728730),(1425,7157994304219489812526),(1426,12765709898993713274909),(1427,3416427),(1428,4929140579312767979750745491980422),(1429,1085481323139809415),(1430,423368604898287630),(1431,13355960682153647882282),(1432,522480785271013458),(1433,1085497268072218825),(1434,986391134678106271),(1435,1441238752647159838),(1436,1139543212648366256),(1437,14698438810),(1438,1135020363647705166),(1439,132505916866767),(1440,1139543211574493391),(1441,1058466323049865370),(1442,1040455772025438313),(1443,131953073455153),(1444,25233784857),(1445,131951059410991),(1446,14020088508102268911676),(1447,932336942758183047),(1448,13577366650333239574576),(1449,3449191),(1450,8929251051358054056050),(1451,114363102093451),(1452,1026942225773822146),(1453,132506990542936),(1454,936862535503962271),(1455,1080963428250878096),(1456,8892393619499203035336),(1457,851282596235452572),(1458,25233883161),(1459,206716575571993),(1460,133055605498061),(1461,1914089222441615402),(1462,932356186829086879),(1463,132505044336838),(1464,837768498281513018),(1465,16616688732438838669006218255830958086),(1466,1085492868750647490),(1467,14631419999),(1468,15369617503),(1469,927821796849270879),(1470,1094477526070542490),(1471,139104060383445),(1472,13826023519),(1473,128656685744223),(1474,113259362115600),(1475,113261375381550),(1476,131955220676703),(1477,8707800051580771631158),(1478,71333338764784021524627473),(1479,8412526042313250930856),(1480,113259898986520),(1481,8486186851289478258712),(1482,7158129430352400441490),(1483,1058466322915647686),(1484,139104597270716),(1485,30239925600278),(1486,6715263390866586460175),(1487,6715398548333900587023),(1488,6973675491067398676618),(1489,157232243359769),(1490,2842911),(1491,68727195025496),(1492,981886983818403975),(1493,1139543212648267957),(1494,71333560152741101678542877),(1495,120960977158227),(1496,120960976576539),(1497,70730278001252019864174786),(1498,846779545692659851),(1499,21475860509),(1500,990912328639324365),(1501,113813011087375),(1502,986391685037965471),(1503,8670992143371883397274),(1504,13356005721448725102666),(1505,797232803033186448),(1506,132505110650929),(1507,1693529397926690904),(1508,104576031414278396255133725),(1509,76171219020335037466517712),(1510,134702725243050),(1511,10551960980964509982742),(1512,986403780672577695),(1513,51679127093270),(1514,102815746965565),(1515,423381797762678801),(1516,851283146058317978),(1517,1139544312226996437),(1518,1035925232752582790),(1519,423388396711567382),(1520,6980091992),(1521,76473450479742294387491010),(1522,136128400889713847613745612530154444308486),(1523,3407966),(1524,139104597278893),(1525,563013732344250460),(1526,10551960978765486702617),(1527,102816485294234),(1528,3473502),(1529,1058466323251216591),(1530,157233854013454),(1531,130306826453197),(1532,1139543762471190740),(1533,139104530301141),(1534,4612203982414395187225),(1535,3514711),(1536,7158183480145401471146),(1537,8412701700842472407194),(1538,819742553490473094),(1539,6715330999843223093382),(1540,770108),(1541,132505111232621),(1542,62129319952472),(1543,51680737902614),(1544,579425459663903088503338655944),(1545,51680737902617),(1546,103366642786331),(1547,1657439569421631592),(1548,986391685037899935),(1549,1062978719844114637),(1550,1139531116543705242),(1551,1139544860908806301),(1552,21475860533),(1553,1040428282691272873),(1554,936862535235256395),(1555,1139543762471190745),(1556,14020088509202183315548),(1557,139104060399804),(1558,7158183480145401471149),(1559,21476384816),(1560,29059686448),(1561,990912328102273183),(1562,132506990485703),(1563,132506990485680),(1564,12619077197076688879623),(1565,103366643761299),(1566,1085496717980950733),(1567,76171255940846431783051471),(1568,1058466873409495179),(1569,76473192009122789901680778),(1570,1103515515208163498),(1571,73146911988722182323912850),(1572,8929066404872709161106),(1573,1139543212648243401),(1574,846779546028187787),(1575,73148683047312037668053194),(1576,133056679338189),(1577,1035947225267167434),(1578,1058466323519676623),(1579,5111763977949803476796947828408523),(1580,8892398110452433166478),(1581,8670987639222433071242),(1582,1089992070801252557),(1583,68916852301775236653883546),(1584,819754099772031030),(1585,1058470171206344843),(1586,1040445877025063113),(1587,1612345298024587305),(1588,209464750571608),(1589,11437508310083813433366),(1590,109415461452963107158966287),(1591,1058460275534053515),(1592,1094495119531794579),(1593,9298244509318241714379),(1594,1288079525166899231),(1595,1094477525197996179),(1596,8117553796212002873523),(1597,4746529559774594979481672800354320),(1598,14757656497436332810258),(1599,1630397080533745738),(1600,1666430276136091730),(1601,1040445326933483655),(1602,990912328840200339),(1603,990912325082046547),(1604,13355924648406880313355),(1605,100067437764751),(1606,8744783628215627874498),(1607,76473487395749536770457772),(1608,936862535436583047),(1609,1540294300586934294),(1610,1540294300586934342),(1611,68727194976316),(1612,73449401725068866288173190),(1613,1049465718582927530),(1614,1139540462862295197),(1615,792729752825897095),(1616,1058449279075868826),(1617,8892380109248801398926),(1618,1085463729074946190),(1619,986375739837407374),(1620,932356186829086859),(1621,119861331779730),(1622,8486322025257252274310),(1623,896312544523829383),(1624,8929282598548832723151),(1625,120960977551507),(1626,8633913992795529773222),(1627,1139544860908757149),(1628,68727194976315),(1629,120411087610010),(1630,936862535235526815),(1631,73753109108662251763974322),(1632,70730204160228680669446282),(1633,70730204160225930347012234),(1634,6715407537944660877366),(1635,76473487157030168680571050),(1636,6899902026121131114550),(1637,8670987648019868237962),(1638,1094478076094660755),(1639,1085495617194115240),(1640,62129319903279),(1641,109413622153383),(1642,896316391606640786),(1643,1049465169229701263),(1644,1085497266528559277),(1645,1288079523287638030),(1646,16443400372),(1647,76472970792326687394119834),(1648,1085481323207401670),(1649,1103514961828012178),(1650,8929066404873044705419),(1651,1052283189531956009201350492207),(1652,1135011021960085660),(1653,1135011021960126620),(1654,265742617940303894),(1655,873796744135131270),(1656,68916852324294334302339214),(1657,231454983200871),(1658,1080994218401956011),(1659,7158124910807975280774),(1660,113812541137055),(1661,1139543762470928564),(1662,1058470171944542378),(1663,13651113095330943262802),(1664,13651113095329869160503),(1665,129206173646957),(1666,11031603344631304355874),(1667,1396179110363324454),(1668,29922832695026112912244742),(1669,8855139785649448001595),(1670,623994323982922527993578258446),(1671,986404327542382734),(1672,8929210536005851103378),(1673,73148092670419289255329931),(1674,100065759912075),(1675,9298244509316563935374),(1676,87421510402063),(1677,72846267066411499455242374),(1678,517946396431851542),(1679,1040445877024710791),(1680,6979715097),(1681,846779546699489450),(1682,128108541304966),(1683,563013732344332348),(1684,9298244509318241452204),(1685,842260551761551502),(1686,72844938756707060769087634),(1687,986399381686542483),(1688,116562394013842),(1689,71032804599555056316268682),(1690,6774904225824438227951665614864398),(1691,101716571013289),(1692,121510666330258),(1693,6862977020473640075402),(1694,1139543212312354989),(1695,842269349196808334),(1696,788217355763310608),(1697,1053963822531436699),(1698,6899884020519520125071),(1699,8634062630277010899082),(1700,1135040160829710414),(1701,1089999761073676394),(1702,1135040156668960784),(1703,8486321992267675230262),(1704,9335151511563211866284),(1705,71032730812578761746538634),(1706,1058470170803527855),(1707,73753441168069977045385394),(1708,8929269091047075922086),(1709,1135028616763613340),(1710,8633787863964255625246),(1711,9335133493863080468661),(1712,1040445325188653191),(1713,792729753027223687),(1714,8892141388779454971934),(1715,1085496717980590253),(1716,932325396946477086),(1717,1657386792527913008),(1718,1657386792527913007),(1719,9335115476166841483452),(1720,7490215850328657715346),(1721,8892357585203820658882),(1722,1139544862318485692),(1723,8043492043707663343646),(1724,104576031423286146071388186),(1725,990912328639144093),(1726,4243233078744483184682),(1727,1058466322915647630),(1728,113813010899089),(1729,95667712892974),(1730,100065759404086),(1731,131957033410728),(1732,684627416971264089),(1733,8892366575357960495272),(1734,1080981022584717456),(1735,8080547694432385982598),(1736,9298212923638247186507),(1737,96768768655499),(1738,1085482419764977679),(1739,128104850071694),(1740,8634058125027780444298),(1741,56524034363536646295732371),(1742,842269899086880907),(1743,52896666536813259746492494),(1744,58639839069350577686372486),(1745,7600878300365559554063),(1746,76473598022154291630325941),(1747,8634067138824709456076),(1748,837756402579759239),(1749,13208386729564038815782),(1750,71032804604059206437519502),(1751,8744810635517526139046),(1752,130305752514731),(1753,623994626325274099663716581544),(1754,16175112368),(1755,1135033563760001095),(1756,824258249289425030),(1757,72846488521905530851418279),(1758,579425459663898580501503492230),(1759,4746653365566657063391271668760710),(1760,8486434613047034208390),(1761,7158129430351393734795),(1762,1135033558256984169),(1763,936862535235526801),(1764,1085481323139948679),(1765,58639654547857848767987850),(1766,7637740263321761865758),(1767,936862533691826311),(1768,1058466322848489614),(1769,9298240006267967209642),(1770,1089997561312190569),(1771,4624869764775942602002249773301894),(1772,6789226075725204021383),(1773,824246153319178382),(1774,13355924648408021327914),(1775,8043492070650799120522),(1776,1058442681200779430),(1777,7600770212331275804806),(1778,1139543211641372845),(1779,1666395641519816795),(1780,138554707320949),(1781,9298248983227028275317),(1782,1062978719843836079),(1783,124806650757288),(1784,8412557571359201657000),(1785,564559297457987292910505246854),(1786,8929151952371149840465),(1787,1135040163111411824),(1788,8929206002164486258781),(1789,1099011915446370482),(1790,65893947393870761792094364),(1791,126458401513674),(1792,206715971575911),(1793,500184299868763656465291255862),(1794,8670843516337842946223),(1795,5829869268257387700254),(1796,1540294300586418198),(1797,547230857286301562250231775387),(1798,76473487395749536770457777),(1799,9298240006267967250602),(1800,5829819707764255350814),(1801,114363102224523),(1802,66195846802871445708161179),(1803,927828391569711134),(1804,1396179110363324438),(1805,8375664084311025746090),(1806,1139513522210095258),(1807,423381800648753166),(1808,810742502202212376),(1809,175930249445405),(1810,1053941280395296874),(1811,1026919682631098536),(1812,927840490828922958),(1813,8486430115490425069607),(1814,981870484633411611),(1815,86446239585475346231975950),(1816,8486484121854260568154),(1817,8633913996085943459883),(1818,70729023428980979902242951),(1819,711654509138894875),(1820,6862891406993494630427),(1821,837756402310529047),(1822,100065758928919),(1823,69518842685763405895426071),(1824,564555065922452710034360025104),(1825,1035926881885814886),(1826,1085495067438088337),(1827,100949106390482520904163359),(1828,170427993604127),(1829,175929444237359),(1830,1135039063398908045),(1831,10551960991960700018713),(1832,423364205576634385),(1833,827014676889007141743850283022),(1834,109412398870107956040917039),(1835,134704738664600),(1836,1085463728873529489),(1837,8560329705973257461895),(1838,792729753027199111),(1839,1058470171944239243),(1840,113652604410425475460472880),(1841,1094495670428459155),(1842,1040445877024596103),(1843,96216999387231),(1844,1914089222441812010),(1845,932341891634380939),(1846,1058466873409659027),(1847,1094495119531524243),(1848,70729798237268071574225031),(1849,824255500577259655),(1850,1058466322915647623),(1851,1085496717511090311),(1852,1139539912234213546),(1853,1085496716705767594),(1854,132506721845393),(1855,1085496717511073962),(1856,129206240657503),(1857,96217401974833),(1858,96216797290539),(1859,1035948324711669954),(1860,792729753093464079),(1861,170435509936178),(1862,122406174417886809864421391),(1863,9335137998015349260457),(1864,626470506366924345523415040176),(1865,8412706208291061620930),(1866,10884029392041627942946),(1867,139103053267039),(1868,3547196),(1869,14765654105),(1870,1139544311153205436),(1871,1139543212648169648),(1872,132506722099376),(1873,581900735574761486513669161099),(1874,11585037196439035723823),(1875,13651108587333000773682),(1876,70729023460506727251017897),(1877,72846377841457033391915177),(1878,72845454963763661155008586),(1879,1135040157474267164),(1880,11142189231282564972561),(1881,1666400589322084402),(1882,9298001285247925452954),(1883,188022797131798),(1884,51680335159311),(1885,936862535503691847),(1886,21475172369),(1887,30239925461018),(1888,14955417426364607916704153666395979791),(1889,76170997447705630625464474),(1890,932341341542989959),(1891,157239759790111),(1892,5756032695184325312527),(1893,12765709912188456787997),(1894,842269349196734606),(1895,819742003801022487),(1896,62128715694127),(1897,564566551012904980684949651611),(1898,8855085735302731653135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577981,get4 s2577981 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577981 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d5243dc87b06b5 0xe044974b559232 0x1640bd4ed7905e 0x20bc0a189049db3) (w 0x3b7634b877c9db7 0x3b7e7138ed306c5 0x140c27f80c90d2d 0x113e0438081089e)) (q (w 0x3b862b9856f0cdd 0x2ab2771c1171155 0x1abc66d4ee5829e 0x14003817a9dcf) (w 0xe6c4cd8ed69dd3 0x3b7e3e98ede9dd7 0x390600480131c81 0x5fe002800702fd))) (q (q (w 0x1f5a776c1551145 0xdac3e64eef8556 0xb242d88e449de3 0x3bd608d87109de7) (w 0x21224cac9950b85 0x23da77bc389070a 0x1c9277cc8f50bb2 0x3bee00780090026)) (q (w 0x3bf630c827b1a51 0x1412231c06f08c5 0x389a77fc1530822 0x3c0e1158f0184de) (w 0x13d2782c1f31b55 0x232227ac40b0286 0x213a783c8c51c02 0x8fc4934e119c22)))) (q (q (q (w 0x268c4294f099192 0x175c4cb4f0b919a 0x2443649978466 0x3bea786c013001e) (w 0xf444904efb922a 0x3c3647f8f0c9e1f 0x1f62720c7e51c81 0x122430d4f1180ee)) (q (w 0x3c5677c88fa9e27 0x3c5e47d8ef90d05 0x96278cc41d18b5 0x30742e442598bd6) (w 0x5a429b8d7b06ba 0x3c2e78589088b93 0x3c6e46681551211 0x3c764978ba71259))) (q (q (w 0x3c7e466823f1255 0x37ca790c2570ba9 0x37ce00781e70012 0x34a22eec5dd1aa1) (w 0x50c45f4f238b5a 0x16cc3594f25903e 0x37dc03245b3855e 0x352a032c92d124e)) (q (w 0x179462d4d4b8bb2 0x2092793c669083a 0x1752794cbcf0f4a 0x14d442a4f2b839a) (w 0x350a796c3c50836 0x9f40364d43887a 0x9f613e8e4c80db 0x381a6e6c0a71b99))))) (q (q (q (q (w 0xc7476741a7834e 0x1d461e187509c0f 0x357a2d3c54f0b4d 0x152c0844d5f861e) (w 0x15362a68efe8213 0x1f52514c3bb1451 0x3544a647d5878e 0x391e2a78e46929b)) (q (w 0x29d2726c3bb1d0d 0x14e452a4a759b6a 0x89e0f0822694ab 0x2bb224dc4bd0935) (w 0x5ac6cd4aed838a 0x83e06c820e9b37 0x179a596c5511659 0x153c72745e78ae2))) (q (q (w 0x15c62b886509c9f 0xf92328cb3b18bd 0x152472943e59b6a 0x2dce0e38b728a93) (w 0x17222a9c55311a5 0x382c1af45c9871a 0x317e2a58e1e91a7 0x69a227c54b089d)) (q (w 0xeec3ea41a781a6 0x152e2a58d788fab 0x56a52ac65314a9 0x36d4261415b86da) (w 0x30f661e8f2c8987 0x344a3a1c54f0e85 0x48c0e64d7980ba 0x1944904e0b824a)))) (q (q (q (w 0x12fc1e2888c80cb 0x2d92446cd470962 0x369270fc80f1bee 0x79450e868f10fe) (w 0x3a1e137825c9ca7 0x35e2614ca1f1851 0x385c4254d79801a 0x3b3e27887ca9c2f)) (q (w 0x363277fc52b0ab5 0x1dac32f855b0de6 0xcca796c52b1732 0x37126dcc3091b72) (w 0x2402797cbe1174e 0x139c6498f3187a2 0x3cd623585a69e67 0x169a79bc5d91ad5))) (q (q (w 0x9ec6e94f3988e6 0x3cf6278880c9e77 0x25766b5895d12c9 0x190c2ec8aa512c9) (w 0x226c45088991b06 0x73a44dc89f113a 0x190c4ae4aa585e2 0x1cc46004d838bb2)) (q (w 0xc63e473184a6 0x2f847978dd498fb 0x3cfe278880a9e5f 0x232446284f11b05) (w 0x231c3fe88cd1196 0x36ce6d98a749b07 0x23ec6db807914a5 0x294e42987ef1026)))))) (q (q (q (q (q (w 0x3c727a0c09f0bc9 0x11dc3714f2f9e5e 0x362e6c58db28dc7 0x1b8a029c05315d9) (w 0xa54232447588ea 0x1a622380688dc7 0xddc223c1410695 0xebc054846895db)) (q (w 0x3d0e00583ad0022 0x25721a4c2330691 0x3d1632086910bae 0xa2a7a3c1cd1ba5) (w 0x5c428a428b855a 0xcbc1b14f49883e 0x48c6cd83329e97 0x11ac75d4d9b85e2))) (q (q (w 0x366c51c87249d77 0x3d3667c8cf69b37 0x1ba207cc0f90275 0xbc40e64f4f86ca) (w 0x3bd27a8c35f06ba 0x5743934ef5823e 0x253c4cd4f5382d6 0x397e12a8e5e9eab)) (q (w 0x3d5e12982f106c5 0xe7a7acc5370a25 0x7fc00940b38166 0x3d760918a249eb7) (w 0xcf27afc41d0d31 0x132c0c94f61929e 0xf4447c405580aa 0x36e65518db89ec7)))) (q (q (q (w 0x73a753c4a31d4d 0x94c1b185d5075e 0x3d8c4914f579eae 0x2f1a7b1cc9309ce) (w 0xaac4d34f658e26 0x89a7b3c80d0f96 0x3da612c8aeb04e2 0x2d827b2c7a11ec9)) (q (w 0x11841df83c7087e 0x7fc14e4f6b9032 0x17bc2b34f6d8586 0x2bac13882588acf) (w 0x18c0068d129edf 0x3dc659d8c191ea2 0x310a40dc81b1ea1 0x1a247484f73839e))) (q (q (w 0xf241e087ac9d23 0x3c7c597892a9eeb 0x64a597c9251262 0x27e47954f1f871e) (w 0x8945ee861c9e57 0x34c06c820f0666 0x18402c8698841f 0x3de622e84249eef)) (q (w 0x3dee426854b1085 0x1eca7bec55f1bb9 0x6bc0be4f7f8132 0x208c51088bc9f03) (w 0x12a44f54f838a9e 0x3e1e2a8884c9f0b 0x3e2620e8c03172d 0x1dc672a85d90ee1))))) (q (q (q (q (w 0x395600380051119 0x161a7c5c49b0961 0x74c2d1867509aa 0x8f411a86a303da) (w 0x25dc4a08955069a 0x1c4c38b82d905c6 0xdac15588911446 0x8f64db8890846b)) (q (w 0xa8415182a50466 0x8d45c382070142 0x23e4479882306d6 0x23bc46788bd10ce) (w 0x6d45c280190a9e 0x19a4333813d02be 0x2e247b48d4885c7 0xdac278833b13fa))) (q (q (w 0x23cc41188030556 0x2842a78b87117a 0x6a472a81b3035e 0x6d45c2812505c6) (w 0xb8e33486670ad2 0x2d941198aeb1a91 0x1c5c4b08955051a 0xcec5c4833d0e26)) (q (w 0xaac2a788f31006 0x1bc05081b3170e 0xb8c0b98a311caa 0x2e142b486670cd2) (w 0x249a171c1b5024a 0x161e48f880d0676 0x2314406c33b0ff9 0xcec44e49779192)))) (q (q (q (w 0x352619d8812913b 0x1f2c3f882351021 0xcec3ff87f5100e 0x1fac11a892c9ed3) (w 0x21f44718913105e 0x203446442359ed2 0x8fc11e4235846a 0x8d4462882b14c6)) (q (w 0x226444e87f8846b 0x8d65a38587046a 0xc24406c30f0665 0x2dfc5cc827b0722) (w 0xe427c84c51eea 0x12246a184670ab6 0x3c9c11a8dc912e6 0x6bc0d981b50032))) (q (q (w 0x28c0d48173027a 0x199c3348569024a 0xe44796423585c6 0x25cc61f82cf03ba) (w 0xa8469d8ac7083a 0x15a43338235040e 0x28c0d481af02e6 0x1409281b505c6)) (q (w 0x6e419d87f2846b 0xf843af42e38aa2 0x1420e870718b6 0x22767a2868e9133) (w 0xe7269dc5550809 0x2054365836b0e2a 0x3a5c171883d1b52 0xab42ce877110a6))))))) (q (q (q (q (q (q (w 0x21442af883d109e 0x2f1a171cf870aa2 0x2cfc4a7895509d6 0x171474b877b0eea) (w 0x122459584070f5a 0x8fc2af82e312e6 0x154441e88511096 0x15a45288f271f0e)) (q (w 0x13244f786670cd2 0x101c3754771846a 0x157c17182ab12e6 0x214442587cf047e) (w 0x3c647c38551107a 0x13243b8806f0126 0x15a411a89ef000a 0x2e62171c6690cce))) (q (q (w 0x36a461f86f30316 0x35fc6d6897313d6 0x81c0528ac7083a 0x142b4866705c6) (w 0x8d44f78a510016 0x133c26a876485c7 0x1764375c95d099f 0xd9426a889c8ecb)) (q (w 0x253c4a0839d0e42 0x11ac4d2878f0f0a 0x1fcc0de89c30ab6 0x294474b85510676) (w 0x29c4264884f055a 0x1d944f644d58aa2 0x167453884d501c6 0x213c4258851055a)))) (q (q (q (w 0x199c7c3800b0aa2 0x13244f786691c9a 0x175c7564765846a 0x3a5c59f84eb184e) (w 0x27bc4b984070912 0x160c26d86248ee3 0x19bc3d08941131e 0x38c639859b099e)) (q (w 0x212c4288a710ee2 0x19a43338f870aa2 0x1d944f7848912e6 0xf0466f4765846a) (w 0x2fe41aa838719ba 0x294474b86910d16 0x167453886ea8ee3 0x212c42880e30bb2))) (q (q (w 0x19a43338551109e 0x2c67a877113da 0x19a472686671f0e 0x81c15082a51d8a) (w 0x27bc3b280a505c6 0xe1c72946eb846a 0x2cac16187af0012 0xa8412486eb0912)) (q (w 0x1d9410380a51d8a 0x2c33386691c9a 0xb8c11a89ef14a2 0x2a6c1aa8b988dd7) (w 0x15a43b2c41d0baa 0x11f44f58c030de6 0x10744b981370906 0x29444f782e30dd6))))) (q (q (q (q (w 0x39c211ac00b046a 0xe0464b42e3840e 0x22845338c968dd7 0x27ac09b4775913e) (w 0x297c511477b8016 0x8d611a803c913b 0x167e1df85f10b3d 0x13924aeca99103d)) (q (w 0x1396278839f1292 0xd8a4a4c0a71e99 0x297c54b4a2384a2 0x39841cc495d92ba) (w 0x25044a787850f42 0x167438e43998eda 0x257c77887d89283 0x2a144274a998736))) (q (q (w 0x1c425e3c84b10a2 0x15444254c038aa2 0x39862a8884e99bb 0x1e8426d898f19fd) (w 0x136e267896512ea 0x16744288a710f26 0x296426a49758aa2 0x13564e989ef16d2)) (q (w 0x259267fc2f11885 0x38c67384cf0f52 0x16742a8885114e2 0x132426a89ed0bb2) (w 0x33747308f870cce 0x1b2c3d18b4889ab 0x1b2e333855110a2 0x1eac40a894f106d)))) (q (q (q (w 0x15443658b4902c6 0x2c5c32c8f5a8d97 0x12ac07784cd158e 0x270c2ad89eb08ba) (w 0x296441e86cb0fe6 0x3e1c4f78b6914a2 0x3a5c6598e610b3a 0x33742a88a7113a6)) (q (w 0x8d460184d50cce 0xd8c67a877081df 0x2da452c817505e2 0x199c07789d313de) (w 0x136a077c2351806 0x15444288a7101c6 0x199c7c380ef0b3a 0x32ca077ce6119ba))) (q (q (w 0x3bc20e8c3f1d2e 0x199c3af82351806 0x1cb2077c9ef13a6 0x2da474b8a570ed2) (w 0x135600689d313de 0x136e00681771a25 0x145a365c9751f0d 0x107c7bb87719a22)) (q (w 0x3bc33389d3001a 0x1802077c9ef046a 0x29fc60b49758a56 0x259420387a918a6) (w 0x16742ec84eb150a 0xeb41d7846092cb 0x339e1b687d8950b 0x78413d876b1731)))))) (q (q (q (q (q (w 0x17f2688c52b184e 0x14ac6138d111962 0x253c4484cb196d2 0xcec3c787f10ffa) (w 0x33da4d2c933134a 0x1f044d280a7145a 0x6d40d781b3046a 0x156c23580ef13f2)) (q (w 0x269629586671962 0x11746878cf71ee5 0x5cc28a8513083e 0x344e295855b13f2) (w 0x1c7a642c16d1909 0x8d468989a50f82 0x156c4f58c850366 0x280c4fc86671962))) (q (q (w 0x3e224d2c0ef0a56 0x293c4d28f5f0346 0x8d4658855b0906 0x14ac50180ef0cce) (w 0x156c4f58c850e4a 0x27e433382351962 0x3bc2958f491406 0xf1421f8854934b)) (q (w 0x1dc40b88b7a9a27 0xcec4014e719966 0xae474bc54f11e6 0x3bc60da8b851d5b) (w 0x27e46138d131386 0x14ac4d28b891406 0x182a793c66701de 0x2fe42eb8f4595ca)))) (q (q (q (w 0x6d45c28d8d0572 0x2e24793855b08d6 0x199c077852b134a 0x1c8c3218964934b) (w 0x277c39287290e3e 0x3c9e11f86e892cb 0x360c2c38a5f1136 0x1bc3c68d0d1266)) (q (w 0x3d740d981af036a 0x8d44b2816d145a 0x199c3af89a5187e 0x2a1a44dc0ef1e92) (w 0x1c94394871f1b12 0x1174516493393be 0x11ac0d989331966 0x8d47a4889b0ab6))) (q (q (w 0x1d7c4d28c3f01de 0x133c438489b8cce 0x176433e859d0abe 0x1ca438f87230c86) (w 0x3c9a438c9df0e4a 0x13c46c1877514be 0x2c145a3878d0b0e 0x6a40d981b500de)) (q (w 0x3bc091816d1eba 0x199c3af89a5187e 0x1dc22c3c89b0a5a 0x161c4388171083e) (w 0x269461f80ef046a 0x226c28c86670ebe 0x3bc0d98ef08b0f 0x3be01e85871712))))) (q (q (q (q (w 0x107c5ab86670ee1 0x3bc24482351806 0x8b4107458793a6 0x29f410985b71976) (w 0x119c52680b71c8a 0x34478f8012841f 0x58c12f8f591eda 0x399c03581bf0b92)) (q (w 0x34440398467041e 0x2cfc4e18ad50cce 0x294452c82350a56 0x274c07784891452) (w 0x315a107c587001a 0x28a45288dff1d02 0x25722e4c9d30912 0x14b428c88510f26))) (q (q (w 0x9ec13a88d30aa2 0x338405b8f131b66 0x345c69285b10152 0xf2c29689ed1412) (w 0x29642e48b3f0a4e 0x29444e984891452 0x349405b865c90e3 0x21c47af8b970152)) (q (w 0x296424482350cce 0x149c2c3800d14a2 0x3bc10785c9167e 0x133c634487193a6) (w 0x2144538836d0d02 0x27b42a8883d01c6 0x9240768e26899f 0x133c178836301be)))) (q (q (q (w 0x141c28581bf0236 0x34942d88e6719c2 0x8d45048d170b36 0x14b428c858719ba) (w 0x172459f85270796 0x12245148a59041e 0x274c438866714a2 0xa5432e40ed81de)) (q (w 0x3d7c5cb85d51a4a 0x21c42b480ed1d02 0x83c2e48b3f0a4e 0x274c0778489046a) (w 0x31ca076ca5114b2 0x1eba08dc7ad0aee 0xcca107ca090aee 0x13e453e8bdd1526))) (q (q (w 0x144c65d84b101ba 0x119c65e81a3034a 0x27e44e180731a22 0x14ac5018b3f036a) (w 0x199c7268489046a 0x31ca267c0ef01da 0x314c20e811b0802 0xd8c321895c8b0f)) (q (w 0x73c4ef8723039a 0xcf46738b2e8f5b 0x1e844a78a830736 0x13c45a487750f56) (w 0x68c20387ad0f1a 0xee468b8ce1197a 0x2f2c107859b1a4a 0x6bc3338e4d046a)))))))) (q (q (q (q (q (q (q (w 0x6cc58287c1036a 0x133c2c38b3f0a32 0x83e077848901da 0x93c7b88db9072d) (w 0x17540d181a518b6 0x1d7c20e8f5f1a36 0x28242bb820e8eeb 0x6cc0d787c10eea)) (q (w 0x199c7268489046a 0x3b626780ef01da 0xf2107c2530595 0x15e430b40ed81da) (w 0x12f44b744cf8aee 0x199c43f8ad51766 0x2ddc077852b13f2 0x208a3bac0ed16f2))) (q (q (w 0x153c47c88fb0dd6 0x199c3ba84eb0dd7 0x1dd607689ef035e 0x13c44f781af0dd5) (w 0x4400a8b7a8dd7 0x2c1433386ea8f5b 0x156c29589ef0366 0x1dd60768b770eea)) (q (w 0x6cc438c6eb1721 0x8fc53c489b93de 0x23e445e87130abe 0xaac2a7839d11e6) (w 0xd941518363170e 0x6a460e8331065e 0x17403181711706 0x32147388b7b0846)))) (q (q (q (w 0x2dd42938499170a 0x8d43d68b790eea 0x27bc0778b770cce 0x3b4333889b01da) (w 0x20f465c885081db 0x2d5c28840ef8aa2 0x2d5c28a4235883e 0x2746374775883e)) (q (w 0x1cbc2b084128f5b 0x149423a86e10ec2 0x287c53f8f1716a2 0x1c642d2864b1506) (w 0x26bc4fe87130e2a 0xe0415c895f192e 0x200c4118b8509e2 0x13ec0d981af036a))) (q (q (w 0x233c4778b8916ee 0x153c47d8ef91706 0x11d62a88e108827 0x3b22b0c5511079) (w 0x2ee45d940ed8cd2 0x1d8615c8b9a8b4b 0x20ea469c59d15cd 0x24ce076855115c6)) (q (w 0x257607685511075 0x6fa4b2c55110a1 0x172660185c91cca 0x166423a859b135d) (w 0xf8405280310992 0x17642b58a891cca 0x33724d2cf871cc2 0x172473089a50d96))))) (q (q (q (q (w 0x13ac60180ef1af6 0x29445b489f91386 0x3be4f78a5713da 0x15842a8893310a1) (w 0x172458780ee8b93 0x351438640ef93da 0x36c06e859908ce 0x2f1a499c3f90802)) (q (w 0x101c49985870aa2 0x12f4258885509f2 0x270c27585c901de 0x29444f78b6913f2) (w 0x3be7c3856b13da 0x24ce4f78e81189d 0x394c1c783871b51 0x16642d585ad0012))) (q (q (w 0x19ac54483e10062 0x32c4688856b01da 0x29444fc893301de 0x2c824d2c51313de) (w 0x1bfc347870906ca 0xb7c26e83210c82 0x15842a88e0710a2 0x4f44d28c03161e)) (q (w 0x1dd44e1895d0a26 0x2da44fc893301de 0x356237fc9ef14a2 0xfe453e84671916) (w 0x1bfc25e84f90802 0x24cc2b580ef1962 0x29444fc80ed1386 0x3be2ad89ef16d2)))) (q (q (q (w 0x11d42cd8e5b0991 0x39842ec8b510c0e 0x27b432189648dff 0x26962ac80ee9267) (w 0xbe45e6830b0999 0x19fc119836506b6 0x1e1c5418a1f0b86 0x116c60186ff0f0a)) (q (w 0x295c2878b0f080e 0x27ac245846b01da 0x17642b589f914a2 0x3bc2448e611f0e) (w 0x136c60149af93de 0x136a52bc3e108b6 0x77417c4a79883e 0x16641198d8706b6))) (q (q (w 0x1bc0188475051a 0x3b464184690992 0x2652543c4890916 0xd9454384070a1a) (w 0x1bc45418a1f0cfe 0x1bfc3c787850f0e 0x26bc2558a571806 0x29444f5848b08d6)) (q (w 0x3e1c2ec856b13f2 0x29e407784891cc2 0x1b2c73046ff93de 0x1b2e4f780ef0912) (w 0x33744d286ff0b91 0x1b2e49989ed0d96 0xa3430582331a05 0x1e643cb86f114fe)))))) (q (q (q (q (q (w 0x1bfc31289648dff 0x1bc05284c908ea 0x310452b81d10e0e 0x3984245846b0b92) (w 0x3a0465980ef0912 0x15744f78989093a 0x24cc3658c3f0ebe 0x27b44f780ef0912)) (q (w 0x1bfe2a887ce8d97 0x13223c3c2b90e39 0x11d615284750e1e 0x1d860dc8e070ec1) (w 0x334266864109b9 0x214416f876102f2 0x39844ae85610aa2 0x32c424586ff13d6))) (q (q (w 0x27e436580ef0912 0x1d8628989ef14a2 0x19641c580771091 0x132434586911382) (w 0x7a4102820b0bae 0x166c53f85990c16 0xae44af871d0e32 0x116c3b08b0f1806)) (q (w 0x27ac730846b0a1e 0x29444fc848b0dfe 0x122436584d50ad6 0x130433589ef01de) (w 0x27ac23e80ed0e5a 0x27e436580ef0912 0x18aa102c9ef14a2 0x157416f8b210e16)))) (q (q (q (w 0x5e42a88adf10a2 0x135609e895d0ac2 0x310460184751e89 0x175c1b2818b09aa) (w 0x145424e868b0d1e 0x3a044c486f31966 0x1224730846b040a 0x1bfc4fc8a5113d6)) (q (w 0x1b2c4f780ef0916 0x2bd473040ef93a6 0x32cc09b8c02840b 0xc8a23ac9ef0eea) (w 0x8cc14e81e91c0e 0x13243828a830b86 0xa9410287ab0f42 0x270c2ec89b115d2))) (q (q (w 0x161c72684071cc2 0x27e4332847519ba 0x257452889ef01de 0x156427589ed1f0e) (w 0x19944698cdc840b 0x156c235848b0dfe 0x2cfc73085d901de 0x3e1c4f689ef040a)) (q (w 0x13560dd8814840b 0x1b2e15c8ae516a1 0x1bfc4ae8a8b0991 0x6fc49c8c028e17) (w 0x2dc037870b014a 0x84c1fc8a7d131a 0x39344e18cdd0eea 0x27e450189ef0cca))))) (q (q (q (q (w 0x1c2e102855b01de 0x1a3c65f818b1741 0x199425486531976 0x253c4af86fe8ec3) (w 0x1e5e7308ae90f56 0x1e5c04c8cd10991 0x1c2c1fc8e61131a 0x337472687610796)) (q (w 0x156c27586650eea 0x3bc50189f901da 0x27aa385c9ef040a 0x12243b0c47d14aa) (w 0x280c4f7870b0eeb 0x81607789f9040a 0x3a044c48f8508e9 0x27e410289ef14a2))) (q (q (w 0x2052077c9d301de 0x816077852d0aa2 0xd8c2cc82d11d15 0x8cc33885c90b36) (w 0x1c1454189550b86 0x19f43dd87b10f6e 0x101c2858e610bb2 0x11842b58f870ea2)) (q (w 0x19ac49983db172e 0x27b44ae851901da 0xf2c4f789e10a56 0x3bc293852914a2) (w 0xa54054447594b2 0x17261c08b4c8aa3 0x27b428c83810d05 0x1c2e077852b040a)))) (q (q (q (w 0x3bc295870113d9 0xe044f64701840a 0x1e5e10280ef0a56 0xafc60182ef0fa5) (w 0x18fc54584c9014a 0x1bfc3cb86810c82 0x1c2c2eb861b016e 0x2dbc283841f0e02)) (q (w 0x345c1fd85b100de 0x27b44ae85191796 0xf2c4f789e10a56 0x3bc293852914a2) (w 0x19943ad8cdd14b2 0x1c042e444c988ea 0x14647c384c91cc2 0x814077852b13da))) (q (q (w 0x318c2a885d48993 0x31c40ad85608aa3 0x18dc28b8b571806 0x175c15280b70aa2) (w 0x27b428c8c3507ca 0xfec3bd8d7f0a56 0x149c29483cb172e 0x11d433284c9083a)) (q (w 0x27bc52c80ef13c2 0x1ee43b6415b94a2 0x2a6c2ce855d0b06 0x2e5c1e6815b1cc2) (w 0x14a43328cdd0992 0x29444f0852b13da 0x8144f78a5901de 0x37f42ea40ef88ea))))))) (q (q (q (q (q (q (w 0x3be07789d282b7 0x1f5c4448abd1145 0x6d407688b91166 0x3b5c4fe420581de) (w 0x11d607781af1bee 0x132615c84731281 0x20a2074c00101d1 0x154648e8de90e6e)) (q (w 0x15861e284a91b4d 0x2e045ac8a1b01dd 0xcea37fcb7916ee 0x200c5c2833b8572) (w 0x3bc0d981b50826 0x1bfa209c54f1712 0x2de45c08b590ac2 0x3ab45c4470196ee))) (q (q (w 0xb4431f85c716b6 0x144c09e81731f06 0x13143328b850a1e 0x6bc0d981b50952) (w 0x3bc2ad86ff09d6 0x2ddc5bc8b8116b2 0x153c47d47018e02 0xf1425e8da68e17)) (q (w 0x2e045ac855b0dfe 0x22a237fcb7916ee 0x5cc2a788f915fa 0x12f40d78513027a) (w 0x2ddc07780ed0ab6 0x1db627888028e6f 0x1bfc62887370795 0x2ddc5c08b590e02)))) (q (q (q (w 0x75c7a346ff96f2 0x1cde54286fe8e03 0x18fc283866505ed 0xe04584855105a2) (w 0x2474414810b09e2 0x2d642ba857b115e 0x2c1401e8eff0e6e 0x3b42ad81af0366)) (q (w 0x25da2a8c6ff01de 0xb4458f8b47113a 0x32fc52780390b0e 0x5cc0d184670cca) (w 0x2a140768513027a 0xf462a81b5035e 0x13e426284bd0dfe 0x161e2a880ef0366))) (q (q (w 0x7640b98ae316e1 0x216c0eb81d513be 0x347c64285130e46 0x13e425e823501da) (w 0x161c2a880ef0366 0xf437f8a8516b2 0x2d642c380ed0cd6 0x8d601e86ff150a)) (q (w 0xc240ec83e1197d 0x5cc0d1839108ce 0x1cb466f868f0bee 0x2dfc25e84c5190a) (w 0x6cc27c83c518aa 0x14ac4fc8f49035e 0x1bfc07780ed046a 0x1e2a11ac03d0aa2))))) (q (q (q (q (w 0x3bc2a882350792 0xc260d18464846b 0x2a5a0c4c2b90311 0x161e1c085518c86) (w 0x1a0c33e83811d5d 0x1bfe15c89408cfb 0x2d6a380c1d10e01 0x34b42ff873789e2)) (q (w 0x6cc11a8b050772 0x25a419e477b81de 0x12b43c1877b170e 0x2e1468a81a11a8e) (w 0x6cc58280ed036a 0x2f2c2cd803d01de 0x261a3bdc2350786 0x153c01d88a903d2))) (q (q (w 0x5b40b881a316f6 0x38aa3c5c0ef01da 0x1e5e5c389c10a9e 0x12b43dccb7b0142) (w 0x199407780ed1a8e 0x28dc3cb489d80de 0x1e2c0d4806f113a 0x166c1fd84030ef6)) (q (w 0x6d45c283c31796 0x6cc582866501da 0x19ac01e823501de 0x3b411a84130ea2) (w 0xaac1508b868807 0x10142cd8d21054a 0x4ac66a80350052 0x172c39b402981da)))) (q (q (q (w 0x10a3bdc0ed0f7e 0x10e30e84050452 0x10c155859b1a41 0xfa428b877b170e) (w 0x6940148007095a 0x2e1401e82350342 0x199407781b3036a 0x11c360871a8053)) (q (w 0xe045db86fd03de 0x208c45e88f30216 0x23bc46788a911f6 0x2dec0e3854f0032) (w 0x4f40b981711f06 0x3b40da8b85035e 0x3bc0d98b050a32 0x2b8431b85168d83))) (q (q (w 0x6a403787b90846 0x3bc0da8b850d82 0x1cda360c66501da 0x37c18c863f0b8e) (w 0x16c42b3801305de 0x6a428b8043015a 0x340b684ad07d2 0x199401486c1000e)) (q (w 0xf40da82350786 0x3bc0d98b050aaa 0x199474b40298806 0x6d4021cb850572) (w 0x2e24177c0ef0366 0xa644d80290633 0x156c2008a090825 0x153c41143e9877e)))))) (q (q (q (q (q (w 0x172c31d83628807 0x3bc0b985150a26 0x33b416e86a48827 0x8e440180e90216) (w 0x21dc395806704da 0x219c45488bd11e6 0x1494209854f119e 0x19342eb82a50d06)) (q (w 0x19d430b861d0c96 0x10045c489fd1dc2 0x19942ad82ef09d6 0x2e1411a83eb07d2) (w 0xf407681b3036a 0x1c5450f83810052 0x2edc38b86b912aa 0x3bc38581af0806))) (q (q (w 0x37444780ac8053 0xa6014889a80cf 0x42c1b8858109c9 0x153c45488f31006) (w 0xa9438b89550cea 0x1cb41b28a7d0736 0x369c24e862f1732 0x13ac29583bf01da)) (q (w 0x2b545c440e98cca 0xefc1dc80e905de 0x3a607781b30786 0x11cc45483711005) (w 0x257c38c8a7f0c16 0x16645c481e90572 0x19ac2eb85eb0b8e 0x3a442a8c2712de)))) (q (q (q (w 0x6d45c283c1077e 0x14ac07680ef0366 0xa477f83f90802 0x19d2014c03d046a) (w 0x287c4aa86830bc2 0x192c32687150e2e 0x3a627889fd176e 0xe6a11cc54f11f1)) (q (w 0x3bc0d98b0512d2 0x20ac54587cc84db 0x9b41c08a67103a 0x345c2cd806f014e) (w 0x6bc1e18bcb0ea2 0xf429580ed036a 0x9b611a80ef0052 0x145c16584ad03a9))) (q (q (w 0x30d41f281a30bde 0x1eb45ae83db07f6 0xee420e8b971afe 0x372401e81b50782) (w 0xb7611a80ef0052 0x1fbc4508a8b1249 0x9b403780a71172 0x8d416e87511a2e)) (q (w 0x3b407781b50052 0x2892136c03d0a56 0x142c67b8cbf01aa 0x2d741ee841f0a0e) (w 0x3bc07680a7197a 0xa401e82350772 0xb7667781a881ab 0x141c28583dd197e))))) (q (q (q (q (w 0x3bc076893b08ce 0xa401e82350772 0xb440858b9a86e3 0x1c9c074872487d3) (w 0x18fc25683a30382 0x2d1c1b880a307d2 0x6bc54b864101aa 0x9b45828519036a)) (q (w 0xa4332875b0f82 0x35607781b3007a 0xe0476b833b1055 0x22d219dc0ef035e) (w 0x229442c881d01d2 0x146407681af01aa 0x9b407781b3160a 0xe0419d87cc81ab))) (q (q (w 0x3a607781b5035e 0x4dc0d18e6f03a1 0x10746bf8a9b0f5a 0xa411a83bf01de) (w 0x3a406a433b807a 0x3bc0d98b050cca 0xf4295826d0676 0x24bc15c8d4881ab)) (q (w 0x9b406a87ef124a 0x199407781b50366 0x1c7a06ac03d0a56 0x1d9c00b885b1516) (w 0x28c0d18513095a 0x156c1fc898d00de 0xee433280d51e92 0xf411a83c30782)))) (q (q (q (w 0x3b407781b50052 0x176479e867281ab 0x2332074c67d1a96 0x22840858d1d1072) (w 0x3b445c88331262 0x387c07480ef035e 0x1c5438b8a1f12aa 0x142c0378b47073e)) (q (w 0x32f423084670ea2 0xa411a83db172e 0x14ac28c81b5035e 0x3bc0d98b05007a) (w 0x3a607680d50cd6 0x25843fc8f670ff9 0xe7c50087130216 0x1c346588b47040a))) (q (q (w 0x72c645851314fa 0x6cc0da859903d2 0x1bc2b5840101da 0x26340d1809d0146) (w 0xee41e183c107f2 0x2e5c65e866b01de 0x354074855b07f2 0x3bc014803d046a)) (q (w 0x153c454402981da 0x258c3f440d581da 0x42c68e88bc81d3 0x83a102c0d50a9e) (w 0x174430b822b04de 0x76c669420f8c36 0xa211acac704be 0x11ac37f426d8aae))))))))) (q (q (q (q (q (q (q (q (w 0x11ac365433b8052 0xcec48f43718052 0xae438e8dc506e2 0x27aa1d1c02908d6) (w 0x122423e8a551406 0x52c57843e98052 0x139619d87e48827 0x14960b5816f0e49)) (q (w 0x3ba2b3c2511959 0xdc449445e1835e 0xae43ec464d8fda 0x29fc33f8b5106da) (w 0x19cc3d187a9143e 0x1764014846b0c86 0x6261c081888cfb 0x1a9648a88e50795))) (q (q (w 0xf413685611135 0xa45bc8b8116ea 0xbe45698b7a8d83 0x5cc1c38e550ee2) (w 0x6cc2018b91040a 0x32143b48b99035e 0x158411c86c10b4a 0xa407780ed16ea)) (q (w 0x2de45c0826d007a 0x6d41b88b848ac3 0x15845c48b8301de 0x27f43328f3e8b4b) (w 0x1a2c348864106ca 0x29fc30585d717f2 0x257c19d82b90e32 0x6cc0da8b851b1a)))) (q (q (q (w 0x15845c4846b01de 0x9b401485a50e16 0x12a43208d568677 0x2c2423a89fd05a2) (w 0x203c08584f10702 0x3bc0d781b3105e 0x3b445a88e5007a 0x11f424184890d4a)) (q (w 0xcec22680291492 0xb7c0b988c888eb 0x190426084dd19be 0x11d41f4872d125a) (w 0x245447288b50d4a 0x9b401e80ef01da 0xcec241848908fa 0x2b8c46344758052))) (q (q (w 0xcec245864d0cfa 0x1f9a26ec4750052 0xdc4303859d0cca 0xdc6014846b0bb2) (w 0xdc43f486650745 0x6bc54c871914fe 0xa419d848b01de 0x2b8c326437188ea)) (q (w 0xcec24584dd12fe 0x22ca26ec4750052 0x13743268d850cfa 0xa419d848b01da) (w 0x3bc0d9837108ea 0xb7c332893086e3 0x11d415c83a31736 0xa4466848b0fde))))) (q (q (q (q (w 0xdc445c810b0676 0x6cc1b8881301da 0x1394486437181de 0xe8e25486650796) (w 0x1c741158e5d168d 0xa4235859b1b0e 0xe8c2b58d5889bb 0x6cc095878309ba)) (q (w 0x117422d81a91a1e 0xdc40b985130a2a 0x3bc0768f4913f2 0x122423e826d007a) (w 0xa419d84830916 0x135c70c437188ea 0x19cc3fd88110ffa 0x27ec4aa80ed16ca))) (q (q (w 0x5cc54c87130e2e 0x130466f81af0366 0x1cb44f583e90c82 0x11d41b88a0313f2) (w 0x11f4244848b0906 0xa4077826d0676 0x12a4266433b807a 0x15641778b8916ea)) (q (w 0x3845bc89f90052 0x1c5c32086b90262 0x3540858bb70bc6 0x1c2c2f0840309e2) (w 0x9b45bb854f117a 0x38637580d59722 0x263c09e8baf1589 0xe6c3f887131442)))) (q (q (q (w 0xb7c077836d035e 0x1ff440880ed0ff6 0x2ddc06a80e11026 0x10c5c440d584da) (w 0x2de42548b750922 0x5cc59d826d0a26 0x35401480ef16ee 0x12a45f9404390e2)) (q (w 0x15941d985750e06 0xcec01e841d1536 0x10c241848908fa 0x28c0d440d58052) (w 0x28c1f0870681c3 0x2d647a48cb30e02 0x2a6c1d985750ebe 0x3bc06a803d083a))) (q (q (w 0x120c244847d0676 0x2bca021c0290086 0x10a06ac2531c1e 0x4b2021c0ef0366) (w 0x194c5ba40ed8bd6 0x280c4fc802915fe 0xc64021833b0a56 0x2bfc7c5426d96ee)) (q (w 0x2ddc295833b0ed2 0x19c51642ef8086 0x310428982ef000e 0x6d4201820502e6) (w 0x14ac19d80ef035e 0x2e4411c804316ee 0x19e07781b304da 0xe416782a11131)))))) (q (q (q (q (q (w 0xe4438381dd03b2 0x1bcc2548b990346 0x3d24501817313d6 0x1454287889513f2) (w 0x107429585e11966 0x19c244848b007a 0x3bc014833b0086 0x204a01ecc090053)) (q (w 0x4144a34043837a 0x2c1a033c0290736 0x7cc37640ef8052 0x110c43242058052) (w 0x9b60f783228473 0x1fba177cd5d109d 0x29142a543198376 0xdc603d80168677))) (q (q (w 0x25b21d1c59d12c5 0xa946da43e98052 0x110e16282a08807 0x212a22ec5eb186d) (w 0x38dc1a544758e42 0x12460148a1488fb 0x3b42266c6d511f5 0x11cc0c444d78052)) (q (w 0x1f9c0f987d689bb 0xbb412487d289cb 0x15860ed8f228a9f 0xd722b2cc4d1931) (w 0x327a2a7c35f0a9e 0x7345ca45a58416 0x2dc22f0c16502c2 0x3972163c2c70592)))) (q (q (q (w 0x365c2dc45e38586 0x5840e6835a8c9b 0x159662685651352 0x3002329c2510399) (w 0x19f61cd82a506ca 0x1a960f98e3f1095 0x22d235cc0291425 0x278a360c92103e6)) (q (w 0x6d43eb46cb8052 0x1e415c8a6a8dab 0xa457b46eb8052 0x19f633e839e8ddb) (w 0x2132204c0290811 0x17ac6b746fd9aee 0x1d4c27f46ff9456 0x3a22385c0290816))) (q (q (w 0xe7c0ce8323054a 0xa44a784870e0a 0x66601481988e37 0x13820cec0290339) (w 0xa40cd44e18052 0x67e014819e8337 0x1402281c0290a05 0xa427f45018052)) (q (w 0x139e01484e689ff 0x138a274c02909d1 0xa428244e38052 0x115601484548a0b) (w 0x114a22bc02908ad 0xa422c44538052 0x1cde01489c688b3 0x29aa3a9c02912d5))))) (q (q (q (q (w 0xa453047678052 0x1e0e0148ba68ef7 0x303a3c5c029179d 0xa460947978052) (w 0x188601486208f47 0x1f223d4c02912f5 0xa434a47ad8052 0x1ee60148be68d2b)) (q (w 0x2fc23e0c02912cd 0xa450747c98052 0xd3e014834e8ff3 0x10d241cc02917a5) (w 0xa406744358052 0x1ce60148738819f 0x2cc21cac0290729 0xa444548658052))) (q (q (w 0x222e014898090e3 0x34d244ac02917d9 0xa437748998052 0x226e0148bea8ddf) (w 0x256a44ec0291c5d 0xa416948a18052 0x233e0148d7c85a7 0x3ae2469c02913b9)) (q (w 0xa4728491d8052 0x24e60148bd69267 0x3032216c0290859 0xa479749478052) (w 0x25760148f1c92b7 0x3cca2d9c0290b65 0xa479449618052 0x259e0148be092cb)))) (q (q (q (w 0x2aea4b4c0291d6d 0xa47b1496b8052 0x25de0148bde92db 0xa8a014c0291539) (w 0xbc419581cf005e 0x260677387c092f7 0x30424c3c7570f81 0x122430d82f7087e)) (q (w 0x265614f80ce931b 0x21424d2c06f00f6 0x2ffc27349af97ea 0x38f4703883a9383) (w 0xecc2ba8b74938f 0x2c6058845893a7 0x2cea4eeca0709d1 0xc410849e393e2))) (q (q (w 0x291428049ed853e 0x335c14f49ef8d8e 0x1e9471c4a01853a 0x1e40ce4a078332) (w 0x56e129815a941f 0x1fb2509c0770339 0x1b143c54a15836a 0x25140cd4a218e26)) (q (w 0x119a51bc1411122 0x2e41674a49811e 0x295e15c87ec94a3 0x66a068c0d10325) (w 0x340934a598282 0x3245564a61800a 0x17dc66c44b7896e 0x4c405f819894cf))))))) (q (q (q (q (q (q (w 0x4f40cf40bf81fa 0x2a1e243869494d7 0x5bc44b4a8b833e 0x2a660aa8906912f) (w 0x370a54dca1f0f71 0x253c34a4a9d801a 0x2af615284909577 0x1242569c23f069d)) (q (w 0x13ac0144ae386ca 0x2b9e1c08e4a95cb 0x2e5a578c43b1ef1 0x26421fec3fd07f2) (w 0x2a8c19f4af5840e 0x3b1404f81ce95ef 0x2bbe1788aee95fb 0x3a82582ccc108d1))) (q (q (w 0x2d922d8c98d0b62 0x38243218b07941a 0x2c7e1298cac9613 0x94458c8d3f001d) (w 0x2cbe6f883629643 0x1a1a598c55708cd 0x1022343c5d10bde 0x16b410944098946)) (q (w 0xefc1e2848f0faa 0x2d267558be28fab 0x33a5a6c4a30a09 0x3b742f44b5d8586) (w 0x2de621e842496ef 0x8440158cd30809 0x3c0048dd6880b 0x2ec02b806c801f)))) (q (q (q (w 0x1b8c12e405788ca 0x1b61378e130852 0x97c002809f1b81 0x146e046e384b6) (w 0x206258dc25d1636 0x203a1faca8507ea 0x27b414e4b7b8366 0x2e061ad88c893db)) (q (w 0x2e0e1528a27168d 0x3460b180d10a25 0x33a5c2cb95019d 0x2dc2334b878546) (w 0x20625c4c61b186a 0x1d5c2a54b9187f6 0x2e9e3be85e89737 0x2dde121823b16ed))) (q (q (w 0x136e12e806309b5 0x2ebe31f85691aad 0x21fa5dcc52b12dd 0x19a445a4bc78a7a) (w 0x2f4e4c880ce979f 0x27925ebc98b11c1 0x2cce2ad86851666 0x14ac4f285570f3d)) (q (w 0x4400a80168f3f 0x96e26d825a97bb 0x115226dc40708b1 0x66a5efc55b08d6) (w 0x128c2804be180ee 0x2f9e15286ec97c7 0x1d4a5f5c4a309d1 0xd9401e4bed80de))))) (q (q (q (q (w 0x259450388be97e3 0x17ac4c58d6e92cb 0x173c21d812c9317 0x19f6129867c9807) (w 0x16d2604c06116f1 0x41c2714c0d8456 0xae43054c0f89e2 0x310615c86ec9827)) (q (w 0x20e2626cbff09d1 0x1abc0cd4c4f822e 0x318e0448c578f82 0x128c314c6290f71) (w 0x14142a68ee498d3 0xf3c522851f0a36 0x1e9c3dc886307a6 0x15b4432451b8816))) (q (q (w 0x7242e2451f8ae6 0xe9428d454d838a 0x153425187a70a3e 0x146e20587b9164e) (w 0x13a228fc089033d 0x67e282819f08a2 0x186a2a6c9cd0f91 0x19f406747a7891a)) (q (w 0x2dae5b587c898df 0x1872642c9450331 0xcc1f14c8b8b5a 0x32663bb87c887c7) (w 0xc8a54ac5d91529 0x25f43e44c9f923a 0x32e606e82f89963 0x1a82660c1bd138d)))) (q (q (q (w 0xc8c17f8cd78186 0x253c382839b063e 0x1bb434a82b70566 0x1a8617f86a099b3) (w 0x106e2f8841b1479 0x38022f8c20b1d89 0x117c2cc4cdd8c82 0x1a3222fc2a10c3a)) (q (w 0x11a2673c387179a 0xfdc1f14ced8b2e 0x80c64582a10b32 0x166c4ac43e38b5a) (w 0xfde30d8617054a 0x25661b282ab0921 0x2eda5b5c40b16d5 0x7cc4ce4d039576))) (q (q (w 0x2e540b580aa9a1b 0x2e3a688c29f153a 0x141268ec389070a 0x22cc690c4a30816) (w 0x22dc696c8ab1152 0x213469088509a6b 0x2d02690c843108a 0x35162958ae595ca)) (q (w 0x2cfc27583e91ec9 0x2a6c3414d498912 0x14b440e83811537 0x351445c8d490a32) (w 0x1dec40e4d458bae 0xa9445c8d490a5a 0x35262448d450c36 0x2dfc20086650425)))))) (q (q (q (q (q (w 0x35242958b41184e 0x2a144578d450c2e 0x19945b042138912 0x162c4c64401984e) (w 0x35162448a850c22 0x18746a4c3651579 0x20642628d450d1e 0x2acc20085f50796)) (q (w 0x122454288af167e 0x2ca41ad44018426 0x21c44514ab3950a 0xa940368ab31653) (w 0xfec344866b07ca 0x206461a83db07ba 0x150429e89e5103a 0x2a1445784010a72))) (q (q (w 0x2e421f2c2130912 0x162c3d74401877e 0x333a3d7c4011032 0x1ebc11c843d0456) (w 0x263211cc4891796 0x124445b82a50cca 0x207429183810aa2 0x22ac54284f90372)) (q (w 0xf9411c8b3f1172 0xefc24488af0426 0x1ebc5044239878a 0x122410983e50472) (w 0x10f46084213915e 0x10f4230423985ee 0x1ebe037819a87cb 0x8cc11f8b951111)))) (q (q (q (w 0xdac438834d054a 0x229c45186950d62 0x22321a6c13d1166 0x2ace0038005089a) (w 0x3c25c8cae91161 0x11b439540f18a9a 0x30a445a472b88e2 0x287463987471172)) (q (w 0x116c1ed858b09ce 0x146445388af079a 0x2cc44598665116e 0x6a407d81191b0a) (w 0x116e21e84270a16 0x207445c8b4b0ef5 0x27240d7852b0426 0x109c226845b012e))) (q (q (w 0x6cc68a445b887a 0x116c02e81a91393 0xd4677445b8a16 0x22aa608c991111e) (w 0x22e4505852b1926 0xdac41b8c970e26 0x22dc6c281af103a 0x19943df4c298cca)) (q (w 0x2b42667c25119ca 0x19945d78dbf0cc6 0x35c3358baf814e 0x30446d08cef10b6) (w 0x332451280a7199e 0x116c6784d45914e 0x22e26a5c8a7115e 0x22ac6cc8b0913ca))))) (q (q (q (q (w 0x2c2645388af1a96 0xa846abc94f1619 0x330c64985970e9e 0x36145848ad11156) (w 0x35c5d788b71a8a 0x216c67783650ff6 0x333c6d08c110232 0x229c6648a2501f6)) (q (w 0x365c1674119814e 0x15ac2cc4b098c2a 0x2fec4f54baf8cca 0x84c45a89b11172) (w 0x2ebc458866b1b0a 0x304445986fb1612 0xa9451288a7115e 0x22d2109c0a70172))) (q (q (w 0x26c66c289470912 0x2c244d885991161 0x2e41098ac70b9a 0x373c762846904de) (w 0x2d3c08e8037092a 0x47600280a7144a 0x166430a8d971b0d 0x1c0028f808427)) (q (w 0x26c60538991023a 0x207411ec36b0479 0xa9445189b102be 0x3b1415089910466) (w 0x26c6053811d027a 0x2a0406a863906b5 0xb3c0f08a4b162a 0x2bcc05c85570912)))) (q (q (q (w 0xe465e820104a6 0x1c1c7c080a71362 0x1c00289b10072 0x2c4206ac0a7023a) (w 0x2c5c6308e350df6 0x26c60028ac70402 0x12243eb86ad1169 0x11ac4d888b9036a)) (q (w 0x11a465e8b050a16 0x144518ac70072 0x35445980a7023a 0x12240c488b48d5b) (w 0x35bc5d688b908d6 0x22bc05c86fb0fae 0x57440e8d99114e 0x22cc05382a11156))) (q (q (w 0x330c01c8ec506aa 0x1ab406a800502e6 0x46c45a40b9823a 0x1d543bb85c30bb2) (w 0x1a445d685031172 0x119411c843f080e 0x8cc1aa80b900da 0xf8401c8ec50542)) (q (w 0x22ac6618d99103a 0x22cc356817302ba 0x1408e813d01aa 0xa8a05cc0a7114e) (w 0x3560538cad0b2e 0x119406a80630469 0x335208ec0a708ce 0x3402f8a170366)))))))) (q (q (q (q (q (q (w 0x46405380d5046a 0x352c10841898172 0x10a40ed8d8f145a 0x18c12f885b158e) (w 0x624234843b114e 0x2e408c811d014e 0x10a422d8a2c846b 0x272450b423990b6)) (q (w 0x8d4656823900c2 0x4740c484690876 0x47605c8119014e 0x184c5898b1914a1) (w 0xa8c65685930ba2 0x29c06a8a27197a 0x8f20c4c0b9023a 0x12243eb88b50572))) (q (q (w 0x4f40ac881d036a 0x62411981191146 0x52c4db41598172 0x22ac15c836b1122) (w 0x1f5c40e8989116a 0x6d40d785570912 0x56451280d71146 0x95442d82330232)) (q (w 0x56605c811d0312 0x52c11ac36b1591 0x22ac0d7881d0473 0x62411981591afe) (w 0x2e408c88a3023a 0x261c69a40b9814e 0x84433285931996 0x2b2c05c82a31632)))) (q (q (q (w 0x34451836b0296 0x60c27f41199156 0x1af452281311a6a 0x128c704874f0e8e) (w 0x1fec33288b71b0a 0x22ac45988a90816 0x139c3208b06823b 0x1fec4538d85197e)) (q (w 0x304408e88b107a2 0x6a407d8cef01ae 0x229c08c8cc90366 0x46600680b91152) (w 0x15341528b8d08a5 0x1efc1e885cb01de 0x1f5c4518c291162 0x6d407d88b91822))) (q (q (w 0x6a42958d47080e 0x28b46538d0f0a2e 0x229c006811902da 0x2a7208cc0b91152) (w 0x229c1b58c07157a 0x566451811910b6 0x5646648ccf1471 0x47208cc11910b6)) (q (w 0x47645486651566 0x139c1ae8c310e9d 0x22346a38d850c76 0x4220acc007000a) (w 0x1af44e681330162 0x3614273874f0e96 0x564455840b0ff6 0x22cc08e88b107a2))))) (q (q (q (q (w 0x1445488a71822 0x2ca424a82a501f6 0x6d424a87d7054a 0x46405c81a90366) (w 0x47640e81a10163 0xdac0acc2b90921 0xe4434841839146 0x60c45a85eb1756)) (q (w 0x60e40e852b162e 0x22e40778e851591 0x5f41b5834d0306 0x46400380051146) (w 0x1f5c40e80b1027a 0xad410e417d836a 0x34a4023859b007e 0x13743ac88b50d86))) (q (q (w 0x22e429183810a96 0x22cc42c88a5115a 0x170c2eb8bac807f 0x102c4eb8a830a96) (w 0x190443b8670808f 0x146428e85210d1e 0x60e17e8859114a 0x157c2eb849f116d)) (q (w 0x32640c4c5c50b86 0xd542058c61007e 0xa7c45982330492 0xfe458813d15e6) (w 0x18444f285550809 0xe1c673868f0df6 0x22bc63082cf179a 0x34ec4f24211914e)))) (q (q (q (w 0xafc58b8c0d0aae 0xa4c45388af0422 0x152c44187588423 0x84445c85230702) (w 0xe82108c2a51166 0xf441b285891286 0x354c2ae86b506b6 0xfc15282930422)) (q (w 0x80401580391162 0x1445481e90416 0x1fec3eb813d0032 0x60c5cd403f9156) (w 0xe840c4837d0ef2 0x11c3d087130816 0xf342cd8bae8307 0x22dc6c28a470cea))) (q (q (w 0x2eb419d41898cca 0xf3408485d70e66 0x22d401d84730c16 0x60c78082c30452) (w 0x388c45c81891162 0x11c38987850f42 0xd5415288b30816 0xa8c15089910466)) (q (w 0x5f40b988ab007e 0x4740da81b30fae 0x22bc08c80b1027a 0xfe40e80b91152) (w 0x27043e040478346 0x19aa08cc3d10163 0x2aec41b411d8c3e 0x2a8426e8b8a82fb)))))) (q (q (q (q (q (w 0x155c29585291172 0x25ba0c1c8b30a32 0x60c619855b0876 0x3741b18249052a) (w 0x216c4548d470956 0x5f445180a10136 0xfc04a87d7008e 0x2d20c1c0b9103a)) (q (w 0x14140a481850082 0x147429086b7148a 0x1154385873b0e66 0x146443140418816) (w 0x128c020846b0ab6 0x22b445981831156 0x1bc4548859114a 0x1f5c0d987fb017a))) (q (q (w 0x28442d881d012a 0x187c05c803f0136 0x28d46ab87988083 0x354c2ae86b50c56) (w 0x2d616884fb0946 0x33ac34386b50539 0x22ac289852b072e 0xd9417580dd016a)) (q (w 0x1041298ca1111e 0x11c40e817d1146 0xfc04d80a110b6 0x12b46a340418172) (w 0x19d45c88cc48293 0x1cd459389550b86 0x22ac20584590e66 0xa541e888b30292)))) (q (q (q (w 0x22c46c2823304a6 0x1bc454866518ee 0xf3c2378be48307 0x226469a88631872) (w 0x13ec251840b192a 0x22a442c88a5115a 0x1d5c5ff89cf116e 0x2e320c2c8b30f82)) (q (w 0xd8c21f8455052a 0x30cc06e896f080e 0x6144558d471976 0x1f5c03780b91152) (w 0x26c42d80bd012a 0x1f044e784eb0142 0x2d456888aa830b 0x3284447836501ba))) (q (q (w 0x22dc0208555030a 0x6cc0be88a30306 0x26c050885b008e 0xfe05c881d007e) (w 0xfa020c2b901dd 0x5f440e403f835e 0x152a05ac8a3008f 0xc0455740b9930e)) (q (w 0x4c410c801b04ce 0x674099839f017e 0x60e1b68a9a8263 0x28f20c2c6431135) (w 0x271c3b341898bd6 0x143c6b885128403 0x19042ee8c008423 0x1b2c2af87950c4e))))) (w 0x1d7c03085d5124e 0x266439282d1125a 0x8244908c3b06b6 0x18610388e51036)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,68915929865478614002499726),(9,1026919682631073939),(11,657604719695413264),(20,16980344920),(30,60),(31,100067303481398),(32,68727060520977),(33,138548196900888),(34,1049431081818857606),(35,100066027593782),(37,747805852612901954708832616486),(41,247610677356250354299502420008),(42,606657118029074885454175879307),(43,586846450401634976841080094856),(48,5132043897769143028216695224590448),(50,916151800327122249307646722098),(51,270246216292581401),(52,941338093692231818),(54,70730204164734479723012267),(57,126458401448070),(69,1582191371073917348503010435743750),(88,5906153494),(89,175927296401423),(90,102266796474422),(92,481935743771074586),(95,10552798666438119464979),(103,1425454),(104,8117553784115227156620),(106,62569253788949747051257990),(112,932332544376094855),(113,1135007722015465502),(115,1058466323049701515),(116,111229809129352856005836879),(118,76473450479738995181469900),(119,8389091376),(120,481941791085035599),(121,65289853400927223210492040),(123,1103480874954039442),(124,547234786332095277797200773256),(132,12322906976431257542726),(136,129207784546474),(140,56630755057686),(141,76171219020333936612565192),(142,15436529779),(148,100066162573463),(150,8707921672962785788108),(152,3568508561317665567577734183756767806363975690),(154,113813011087441),(155,114363102478471),(164,73450877604216796861325450),(166,117570471193471488694116358),(168,16616688732437931716369072554770653190),(171,1825580289944514897476308764278790),(172,7583793169),(173,581900130816564151434351984796),(190,483357),(191,981886983952621703),(193,68726725247035),(194,68727195140188),(195,68915671624569631903293594),(196,9335137998013403193519),(198,76170370389031857075880091),(200,1950088878576943126),(204,157232243359766),(205,157232243359758),(206,157232243326990),(207,7018560560291902945999783310082070),(211,85222285762590),(224,80273610948643),(229,873790146729820294),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(233,14905419600110310195234),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(243,107214464712872),(246,2089335797133173826439968242941962),(252,10846928735012546469894),(253,10847144907794660253719),(254,10847144912192706764806),(256,6715326495137506517006),(258,463901001343385614),(262,819750800968704134),(263,72846488553454369890590864),(264,66499000698567076326113426),(265,571996610170284746407102693518),(272,833262149740863630),(275,1139543762806472877),(282,32438411829274),(284,50031738830877),(290,163425616307353245215308726278),(291,10994736881380184383498),(300,76473450479738993033724076),(301,8929278094396429271211),(302,1053937981860438154),(303,1053944578930204810),(304,1053944579064422538),(310,1396172513025007638),(318,138554573168781),(325,1360149213027319846),(349,2271877479334687806636249575604240),(355,8892168412026620747834),(358,112163609231406),(361,20771215838525594552040946039781605407),(366,58639506901844915670564998),(369,70729798237272470224715911),(370,11289668611578937106450),(371,282270278373146871828672757766),(375,8855491084563197567006),(378,9003105586046356021395),(379,8486439136441897910466),(380,1089971177462849682),(381,1089973376486105234),(386,15385107008019447037972),(387,102816753819818),(388,936862535503831195),(395,134706416558269),(396,138549002207248),(412,12416630957),(414,21475221521),(419,7505387856700126030729720984199195),(420,1414224295265525810),(423,32438948806682),(440,44131105699797614385815567),(441,960671695881713977011655163933),(442,117570471175457090184601610),(449,2515266397298923014271456770277404),(457,138551150198940),(458,517972787932479526),(460,1616860993286897712),(465,1657386792192172049),(467,2028466290842674116885172300431366),(474,927828394320977935),(475,14794739153262386675778),(492,1135026960717471834),(497,72846304045470238884880553),(498,995409880751382726),(499,157233854013466),(500,413),(502,113652235435006656753975369),(506,5132029055486136968685132136964300),(507,132506990542964),(510,1058466323519627465),(512,8634125685069975249097),(513,16175112241),(516,63228093358106),(518,132506990280809),(521,517963988886544413),(522,12175328519691929477130),(525,9335110967619747274927),(530,981897982156300426),(531,1053955576194228362),(532,1053962173263995018),(533,1053962173398212746),(534,247725469376651278),(538,1504253408134668358),(544,111611974123661),(545,1085463728604979342),(547,11584825526706189361181),(551,64640729236572871077548868048787881999),(553,1504246261309063238),(554,1504246261309063182),(555,1504246261309030414),(556,1504245711217672206),(558,1139543212648112304),(559,596757225156504630374375481510),(561,936862535504150543),(570,108207347069414087638695966),(572,247613398288011824690650169360),(574,94906506713487256108621874),(575,8892357580805304344770),(576,8412670175645416308881),(579,3547423),(584,491568),(587,1085497268072161425),(589,1080981022718935184),(595,12470512453668838203410),(599,119860996235410),(600,133055135768722),(601,133055538421906),(602,21475860539),(603,16617236416925606785221221818539524102),(605,13873626950668336824372),(609,8892326058356624605360),(612,62129319829521),(614,1135020366264647741),(615,16175112400),(616,851278747542053002),(618,86871149625372),(619,7583793199),(621,1504313881274138638),(624,188022394601542),(625,188022394601494),(626,8486322008206566809616),(627,188022394503190),(628,188021991850006),(634,34156102417216046910119953),(639,1558296054712647754),(640,1558296054712647706),(641,1558296054712582170),(642,1558295504352788506),(644,9003105606939358675099),(653,4612203991214515150879),(655,10551893420373029634070),(658,8855279415932480438384),(663,9335147000265996673211),(664,8412710713539151020189),(666,9298240006267967611082),(669,1026942224498704541),(674,9335079443521531822237),(676,100953940049925979601756174),(677,12765628834750780792858),(678,335),(679,73450656103665879947215002),(680,68727195009084),(681,43433863667734),(688,9298244509318174343337),(689,3800385104238740717582),(690,73449401725068867697614982),(691,69520134529876093897367686),(692,1859767),(693,16242262243),(696,307042983687456028022492430370),(707,68727195009053),(711,128106460790951),(714,124807925784691),(719,9335151508814030282946),(722,1040428282691068039),(723,1504258905759932430),(724,13282160193960348811304),(728,596757829582484920745732735145),(729,508963937799495697),(730,131957033582760),(731,128108541313192),(732,131957033337000),(740,14020088508102268911645),(752,58639802126322834567553158),(753,1085463728806281351),(754,1058472370161959051),(755,277331515939561726010775109666),(756,13429788193594314162220),(760,1040445325121503367),(761,1139543762403811501),(764,1139531665762648237),(765,1135039063399416012),(766,1080994218401956012),(767,1135037413930541228),(768,1135039063399170220),(784,4612208486017445355549),(788,63779392602162),(804,13651153627726985224245),(806,1080992017096761486),(808,8412701696994047139994),(809,7158178969948368552070),(813,138554908754137),(814,8892375604000108069040),(815,134706416484532),(816,1135041812513849524),(817,16443482301),(830,1441281086395474095),(842,432),(843,14351864145614343323654),(844,1035941727305842822),(845,14499438098204019736582),(846,14647012050793696149510),(847,14315123789751604543522),(848,2312442301262406305528384630046738),(849,14942159955973048975366),(850,69519064483545852848431127),(851,15089887040847405711394),(852,2621617),(853,3449143),(855,3514655),(856,3547451),(857,13577312602188029493265),(858,15235178663),(860,925743),(861,3514649),(862,3547417),(863,932341891634348167),(864,8855473083357954695207),(866,3383583),(869,420),(870,15906570445),(871,309520375071023889232731373602),(872,14499591230488700059682),(873,132506990280849),(874,100066228879376),(875,14499591248083033849922),(876,3186983),(877,990912328437547147),(878,3186987),(880,14647165200672710262850),(881,8634112168222302503083),(883,80273610948709),(884,270242369075757070),(885,508950190682718225),(886,48),(887,24181431311148993462222862),(888,3547439),(889,1103511116020621519),(890,3186995),(892,6973711533059362496566),(893,130307833077937),(894,8634058098081557733406),(895,9335137998013269033148),(896,76171182131329593450250374),(897,71032878431570647573921986),(898,3547447),(899,1058466322848465038),(900,3416379),(902,1053958323832209555),(903,932356185352691847),(904,711649014735487006),(909,15975668591229441138710),(910,62129386946608),(911,1035908187906162790),(912,1612350795918622790),(913,1089951383434608754),(914,1080944184179867760),(915,702641815480746012),(916,1053922586415644778),(917,123314603015258981840576578),(918,9335151511563212128460),(920,76171182131326297667141807),(923,270242368001851406),(924,563012083009781840),(927,247615513981974117185715519494),(929,465561775529117575924051360210525262200866),(930,129207314825421),(932,1288072926217846801),(934,10552528522481978761247),(936,1135039612953878729),(937,2080555022),(939,3514715),(941,15705358563),(942,16443400371),(943,16242229475),(944,626471110977435130873062744258),(945,12765561280205473407007),(946,4949502225542595383057993164087451),(948,134706416476306),(949,134706416525492),(950,113259898937422),(952,1089991519904153746),(953,78618302996522),(954,76473524262212789299962050),(955,3481963),(957,8389001245),(960,33067857343278268256500813882572209388418291269666),(961,8389550168),(963,62129386946577),(964,48383209693215),(965,1288061931101593622),(966,70729798241776068778418319),(968,11142315338119445266446),(969,1134993975368638494),(970,3449203),(971,3691397142),(973,1026942225639678146),(975,626470808782878218963620839618),(977,3691397145),(978,1288079525166702614),(979,1085497266461343889),(980,950360),(982,950376),(983,157239759593498),(985,1085463728873414798),(986,1288079524898267165),(988,416),(990,1058442130840871051),(992,428),(993,1396179110094872614),(994,2170465435547780508135207559380998),(995,517970588104065103),(996,424),(1001,1026919683100868776),(1002,76473450479740093820584105),(1019,684627416971264024),(1020,63777177788441),(1030,6973693518111768363158),(1036,8634058125577939419334),(1037,58639839069354977142194310),(1051,21475319837),(1052,2080587798),(1060,810742502202261534),(1066,1089992070801293514),(1067,481935193277063182),(1069,819735405792378934),(1071,837749804301860922),(1073,481935743771099215),(1074,63779392733266),(1076,927821796849270862),(1078,981864992377716826),(1080,3959816221),(1081,64080595611984007657504902),(1083,259998541189180248672323338274),(1085,8633923006042299809964),(1087,1139543762806735053),(1089,29058629680),(1091,1135006073687965820),(1093,63779258556504),(1094,73148646149313139567640714),(1095,1058448728716075162),(1097,1135007165749575709),(1098,1288059732078313497),(1099,1058448728715944075),(1102,10552519480646496935950),(1104,563012083009585200),(1127,517972787932512298),(1129,463901001410535438),(1166,3288653839),(1177,25840603807761),(1178,196819561537603),(1179,196819561537571),(1180,43432789852177),(1181,113813011112078),(1182,1612398074985767010),(1183,170427993702431),(1184,62129319837744),(1186,2629919),(1187,7584145496),(1188,7637740263871517638790),(1189,626470808524592267935048097930),(1190,103366643605651),(1191,3547457),(1192,3547184),(1193,2351152),(1194,3449209),(1195,3088705),(1196,12683960337),(1197,1135040163112337496),(1198,1135040163111370840),(1199,21475762193),(1200,103371644061172647422713878),(1201,1657386792259280913),(1202,10552519497145680912406),(1203,852056),(1204,22951780374),(1205,385041),(1206,103372086837123639960862742),(1207,73148646153823889913397452),(1208,120410617782426),(1209,132505044336775),(1210,8855504630003004965036),(1211,50031738740758),(1212,819742553087066140),(1213,480377259277109102104450097290),(1214,3481959),(1215,102264782659642),(1216,50029859676174),(1217,14315123789751940145186),(1218,26391433527310),(1219,347),(1221,9335137998015148130492),(1222,596757829582484920746135535792),(1223,3383667),(1224,1058448728514674830),(1225,11142297321521979711530),(1226,96768432914478),(1227,71635164107590728847581198),(1229,21475762223),(1230,26391433527334),(1231,1080949679992578107),(1232,1441271737995706427),(1233,1288079525166702606),(1234,792726998207307791),(1235,11142315338119512449038),(1236,8965991420966902775942),(1237,113812742217870),(1238,175930249535536),(1239,10552627568140756639758),(1241,1085496714558021771),(1242,139104596893867),(1244,481918149437308975),(1245,68723436568618),(1246,1139543212648366288),(1247,7490080713748104462364),(1249,1026940025743884441),(1250,1139543212648317130),(1251,100066162573335),(1252,100066229674123),(1253,76168193357941247314985006),(1254,3481935),(1255,3514703),(1256,563013181447208989),(1257,132506386596049),(1258,707150362641645626),(1260,2580767),(1261,4612208486017445126173),(1262,157785422086166),(1263,1134987379708313724),(1264,8412710713539755106498),(1265,986395533261389980),(1266,1139536064882999490),(1267,1540279456575709215),(1268,3481903),(1269,1026937277300465858),(1270,8486322025807343861928),(1271,1292583676697788442),(1272,878304192523108507),(1273,129207314784410),(1274,7600896314770914394139),(1275,1139539913509396685),(1276,14765744323),(1277,3383607),(1278,7785349180),(1279,2629943),(1280,8597218666330316988586),(1281,16980418780),(1282,3449175),(1283,10552375365460568563734),(1284,9298244509318241714380),(1285,3383639),(1286,3088727),(1287,1288072926217814033),(1288,247725469376659478),(1289,1288055334031769617),(1290,133051578204176),(1291,932332544376094859),(1292,8855274911783164182555),(1293,990908480214335647),(1294,9335079443522806939842),(1295,3416445),(1296,1445687918059560982),(1297,842270998598467723),(1298,932341340804694166),(1299,932341891634380959),(1300,1035948324778795213),(1301,16980418748),(1302,990912325216264334),(1303,846779546229497995),(1304,986391133402873998),(1305,842260551895662682),(1306,1058448728581857446),(1307,265738768374538254),(1308,842269348257251467),(1309,21475319861),(1310,1062978718233223343),(1311,103366643630131),(1312,139102919475354),(1313,3383631),(1314,3416411),(1316,936862535235281035),(1317,1139539913106481325),(1318,62871780463815627174445190),(1319,126457260597382),(1321,623991300635229710408712421464),(1322,9335147007963584700620),(1323,1089950282312196145),(1324,1288061931101593614),(1325,1040432130981970062),(1326,1035947768780996691),(1327,138548934582331),(1328,86871620378763),(1329,1035930179346415677),(1330,1089973374874959933),(1331,1139543210836074669),(1332,1612350795918393382),(1333,1288114707659669518),(1334,1085496717980688557),(1335,8633787858466026315806),(1336,8929278060856559296542),(1337,842269899086766219),(1338,1085497268004847784),(1339,8486340030308973068315),(1340,1089991520239968395),(1341,846779546565255338),(1342,132505715417264),(1343,3481969),(1344,8929070911221921120426),(1346,13960339651),(1347,287),(1348,1040445877024571527),(1349,17044175241230),(1350,596758434119240261596547211430),(1351,76171219020309195453202601),(1352,846779546565034131),(1353,833263249520951440),(1354,563013732679901244),(1355,68727262117948),(1356,8929205979070312210459),(1358,873795096478441611),(1359,8929287095548503801968),(1360,1135037413930401964),(1361,102816753819802),(1362,7158178974346951868550),(1363,2351164),(1364,517946946456313882),(1365,8633918497494601515146),(1366,2028448957264014187361744988487686),(1368,15089999657227509891106),(1370,6862832853051513225232),(1371,2621629),(1372,3416435),(1373,321),(1374,1450044),(1375,2028448958170856148560897942634506),(1376,8670811983992216232071),(1377,936862532081139847),(1378,1666400589322010674),(1379,8633913992245169733770),(1380,32989308600346),(1382,104576695564619044209549341),(1383,68723436503066),(1384,990912328639144095),(1385,481917599077490714),(1386,76473450479740094625972418),(1387,1711436585595797564),(1388,87421509361679),(1389,13208332681418425950255),(1390,14905419600110645796898),(1391,129207784136843),(1392,129207784038539),(1393,1548336),(1394,1139543211641626831),(1395,1441220607818981405),(1396,206715770167384),(1397,1139543212648317098),(1398,11585118260681968443421),(1399,842273747041968275),(1400,981899631356141706),(1401,1058448728581857422),(1402,8670811988390866698375),(1403,842274846419402904),(1404,139104597278781),(1405,4381495706021261461097490666356870),(1406,512565815771121345115649622159),(1407,1139544862318485724),(1408,9335110971469111836861),(1409,76472970792326687528386754),(1410,8634058125027579117706),(1413,139102986346675),(1414,21476286524),(1415,990912328639144083),(1416,139104060407989),(1418,103915594293390),(1420,96218677321870),(1421,8634112168221497196715),(1422,788221204657979531),(1423,71032878246906568029356166),(1424,68915671611061580860604555),(1425,7157994304219489812526),(1426,12765709898993713274909),(1427,3416427),(1429,1085481323139809415),(1430,30239925461006),(1431,68915671624570731549229210),(1432,121509928026254),(1433,626471715477224915536656859330),(1434,986391134678106271),(1435,1441238752647159838),(1436,1139543212648366256),(1437,14698438810),(1438,1135020363647705166),(1439,132505916866767),(1440,1139543211574493391),(1441,1058466323049865370),(1442,1040455772025438313),(1443,131953073455153),(1444,626470506330030852427186978985),(1445,131951059410991),(1446,1558308699096301594),(1447,932336942758183047),(1448,13577366650333239574576),(1449,3449191),(1450,1089970077414260850),(1451,114363102093451),(1452,1026942225773822146),(1453,132506990542936),(1454,132503030800430),(1455,1080963428250878096),(1456,8892393619499203035336),(1457,851282596235452572),(1458,25233883161),(1459,206716575571993),(1460,133055605498061),(1461,486447589735653418),(1462,932356186829086879),(1463,132505044336838),(1464,837768498281513018),(1465,2028404386284037923462673126735878),(1466,1085492868750647490),(1467,168798665395774055638519414805783537401862),(1468,995415378242396298),(1469,131952066560024),(1470,1094477526070542490),(1471,139104060383445),(1472,8855283929978474725434),(1473,8855369493972610318385),(1474,7158129427602614665262),(1475,93469629595694),(1476,8892393607403165786257),(1479,8412526042313250930856),(1480,13872987471407020179510),(1481,8486186851289478258712),(1482,7158129430352400441490),(1483,1058466322915647686),(1484,139104597270716),(1486,6715263390866586460175),(1487,6715398548333900587023),(1488,6973675491067398676618),(1489,157232243359769),(1490,2842911),(1491,14315231909132372639788),(1492,981886983818403975),(1493,1139543212648267957),(1495,1053969871657287846),(1496,120960976576539),(1497,70730278001252019864174786),(1498,846779545692659851),(1499,21475860509),(1500,76473487368719694279852236),(1501,113813011087375),(1502,986391685037965471),(1503,8670992143371883397274),(1504,13356005721448725102666),(1505,797232803033186448),(1506,132505110650929),(1507,139104463233229),(1508,104576031414278396255133725),(1509,76171219020335037466517712),(1510,134702725243050),(1511,131956898398262),(1512,986403780672577695),(1513,1058448727910498350),(1514,102815746965565),(1515,15839289450),(1516,851283146058317978),(1517,1139544312226996437),(1518,107212048482320),(1519,12323415951908559994894),(1520,1288055334031802385),(1521,1558308699163549722),(1523,177),(1524,139104597278893),(1525,1540294300586786838),(1526,9596821526),(1527,102816485294234),(1528,189),(1529,1058466323251216591),(1530,157233854013454),(1531,130306826453197),(1532,1139543762471190740),(1533,139104530301141),(1534,4612203982414395187225),(1535,3514711),(1536,7158183480145401471146),(1537,8707921672962785812686),(1538,819742553490473094),(1540,995415378242396315),(1541,132505111232621),(1542,131957033582769),(1543,188021991530521),(1545,1657386792527724561),(1546,103366642786331),(1547,1657439569421631592),(1548,986391685037899935),(1549,1062978719844114637),(1550,1139531116543705242),(1551,1139544860908806301),(1552,21475860533),(1553,1040428282691272873),(1554,936862535235256395),(1555,1139543762471190745),(1557,139104060399804),(1558,7158183480145401471149),(1559,21476384816),(1560,29059686448),(1561,990912328102273183),(1562,132506990485703),(1563,132506990485680),(1565,103366643761299),(1566,9298249013467222335693),(1567,76171255940846431783051471),(1568,925713),(1569,76473192009122789901680778),(1570,1103515515208163498),(1571,73146911988722182323912850),(1572,8929066404872709161106),(1573,1139543212648243401),(1574,235850747658262),(1575,3691241498),(1576,133056679338189),(1577,1035947225267167434),(1578,1058466323519676623),(1579,2080587790),(1580,8892398110452433166478),(1581,8670987639222433071242),(1582,1089992070801252557),(1583,409871001766641678),(1585,43433863667738),(1586,1040445877025063113),(1587,1612345298024587305),(1588,63779392675890),(1589,11437508310083813433366),(1590,109415461452963107158966287),(1591,1441281086395473966),(1592,1094495119531794579),(1593,9298244509318241714379),(1594,1288079525166899231),(1595,1094477525197996179),(1596,8117553796212002873523),(1597,4746529559774594979481672800354320),(1598,1338782651207984607975840436797446),(1599,1630397080533745738),(1600,1666430276136091730),(1601,1040445326933483655),(1602,176473696845846),(1603,990912325082046547),(1604,13355924648406880313355),(1605,1085494517749383337),(1606,8744783628215627874498),(1607,76473487395749536770457772),(1608,936862535436583047),(1609,1540294300586934294),(1610,1540294300586934342),(1611,68727194976316),(1612,363),(1613,1049465718582927530),(1614,1139540462862295197),(1615,1396146124343132175),(1616,1058449279075868826),(1617,8892380109248801398926),(1618,1085463729074946190),(1620,932356186829086859),(1621,119861331779730),(1622,8486322025257252274310),(1623,896312544523829383),(1624,359),(1625,120960977551507),(1626,8633913992795529773222),(1627,1139544860908757149),(1628,1089987120515678387),(1630,936862535235526815),(1632,100066162515991),(1633,70730204160225930347012234),(1635,76473487157030168680571050),(1637,8670987648019868237962),(1638,1094478076094660755),(1640,62129319903279),(1641,109413622153383),(1643,2312442300355490579888528234397719),(1644,34458555273569442103345186),(1645,1288079523287638030),(1646,206724628619367),(1647,76472970792326687394119834),(1648,1085481323207401670),(1649,1103514961828012178),(1650,8929066404873044705419),(1651,1139540460647653546),(1652,1135011021960085660),(1654,1040445326933418126),(1655,873796744135131270),(1656,68916852324294334302339214),(1657,231454983200871),(1658,1080994218401956011),(1659,7158124910807975280774),(1660,113812541137055),(1661,1139543762470928564),(1662,1058470171944542378),(1663,626468388938756412872705859722),(1664,13651113095329869160503),(1665,1024029),(1666,11031603344631304355874),(1667,1396179110363324454),(1668,29922832695026112912244742),(1669,8855139785649448001595),(1670,463901001410535466),(1671,986404327542382734),(1672,4178656755611262944001057986052230),(1673,1090001416717295821),(1674,100065759912075),(1675,9298244509316563935374),(1676,87421510402063),(1677,72846267066411499455242374),(1678,68915745429563624255717533),(1679,1040445877024710791),(1680,856727655831627959770401718298),(1681,846779546699489450),(1682,128108541304966),(1683,563013732344332348),(1684,9298244509318241452204),(1685,842260551761551502),(1686,856725237389638863760793190426),(1687,986399381686542483),(1688,116562394013842),(1689,71032804599555056316268682),(1691,101716571013289),(1692,121510666330258),(1694,1139543212312354989),(1695,842269349196808334),(1696,788217355763310608),(1697,128657693171867),(1699,8634062630277010899082),(1700,1548465),(1702,1135040156668960784),(1703,8486321992267675230262),(1704,9335151511563211866284),(1705,71032730812578761746538634),(1706,1058470170803527855),(1709,1135028616763613340),(1711,1139542662825058485),(1712,1040445325188653191),(1713,792729753027223687),(1714,8892141388779454971934),(1715,1085496717980590253),(1716,932325396946477086),(1717,1657386792527913008),(1718,1657386792527913007),(1719,9335115476166841483452),(1721,8892357585203820658882),(1722,1139544862318485692),(1724,8929210522808490254475),(1725,990912328639144093),(1727,1058466322915647630),(1728,113813010899089),(1730,100065759404086),(1731,131957033410728),(1732,684627416971264089),(1733,76171219020333935337275560),(1735,8080547694432385982598),(1736,9298212923638247186507),(1737,96768768655499),(1738,1085482419764977679),(1739,128104850071694),(1740,8634058125027780444298),(1741,4868241350068433632791428345151600),(1742,842269899086880907),(1743,52896666536813259746492494),(1744,58639839069350577686372486),(1745,7600878300365559554063),(1746,76473598022154291630325941),(1747,8634067138824709456076),(1748,837756402579759239),(1749,13208386729564038815782),(1750,71032804604059206437519502),(1751,8744810635517526139046),(1752,130305752514731),(1753,76171219020333934464827560),(1754,16175112368),(1755,1135033563760001095),(1756,467997858884264306003884032134),(1757,72846488521905530851418279),(1758,579425459663898580501503492230),(1759,4746653365566657063391271668760710),(1763,936862535235526801),(1764,1085481323139948679),(1765,58639654547857848767987850),(1766,932341339932188702),(1768,1058466322848489614),(1769,9298240006267967209642),(1770,1089997561312190569),(1772,6789226075725204021383),(1773,824246153319178382),(1774,13355924648408021327914),(1775,8043492070650799120522),(1776,1058442681200779430),(1777,7600770212331275804806),(1778,1139543211641372845),(1779,1666395641519816795),(1781,9298248983227028275317),(1782,1062978719843836079),(1783,124806650757288),(1784,8412557571359201657000),(1785,1026919682631073959),(1786,8929151952371149840465),(1787,1135040163111411824),(1788,8929206002164486258781),(1789,1099011915446370482),(1790,65893947393870761792094364),(1792,206715971575911),(1793,500184299868763656465291255862),(1794,8670843516337842946223),(1796,1540294300586418198),(1797,7158160953350030549130),(1798,76473487395749536770457777),(1799,9298240006267967250602),(1800,8855148803289835233310),(1801,114363102224523),(1802,66195846802871445708161179),(1803,1035941174596657182),(1804,1396179110363324438),(1805,8375664084311025746090),(1806,1139513522210095258),(1807,13873086583592694513776),(1808,810742502202212376),(1809,175930249445405),(1810,1053941280395296874),(1811,1026919682631098536),(1812,927840490828922958),(1814,981870484633411611),(1816,8486484121854260568154),(1817,8633913996085943459883),(1818,70729023428980979902242951),(1819,711654509138894875),(1821,837756402310529047),(1822,100065758928919),(1824,810742502202146832),(1825,1035926881885814886),(1827,12322888955435275378719),(1828,170427993604127),(1829,175929444237359),(1830,126458535731405),(1831,1288072927291629593),(1833,626470808782806145974608036021),(1835,134704738664600),(1836,1085463728873529489),(1838,792729753027199111),(1839,1058470171944280203),(1841,1094495670428459155),(1844,1914089222441812010),(1845,932341891634380939),(1846,1058466873409659027),(1849,824255500577259655),(1850,1058466322915647623),(1851,1085496717511090311),(1852,1139539912234213546),(1853,1085496716705767594),(1854,132506721845393),(1855,1085496717511073962),(1857,96217401974833),(1859,1053939631262097546),(1862,122406174417886809864421391),(1863,9335137998015349260457),(1864,626470506071744914045481230512),(1865,8412706208291061620930),(1866,10884029392041627942946),(1868,3547196),(1869,14765654105),(1870,1139544311153205436),(1871,1139543212648169648),(1872,132506722099376),(1873,581900735574761486513669161099),(1874,11585037196439035723823),(1875,13651108587333000847410),(1876,70729023460506727251017897),(1877,72846377841457033391915177),(1880,11142189231282564972561),(1881,1666400589322084402),(1882,9298001285247925452954),(1885,932356183070220359),(1886,21475172369),(1887,30239925461018),(1888,14955417426364607916704153666395979791),(1889,76170997447705630625464474),(1890,932341341542989959),(1891,157239759790111),(1892,5756032695184325312527),(1893,12765709912188456787997),(1894,842269349196734606),(1895,83572548116496),(1897,564566551012904980684949651611),(1898,8855085735302731653135),(1900,8043492070650799079567),(1901,8855419025868774957083),(1903,564566551271195428713596698780),(1905,981884780364947479),(1908,981871590655615111),(1909,1441290435331063855),(1910,6863008500583537827867),(1911,819734300642910255),(1913,1085481323140030609),(1914,6752197464743073595422),(1915,6973711525362110013470),(1917,1080962878159519856),(1918,9298244509318241558704),(1921,1049464069583937707),(1922,108203104088588605979025455),(1923,13873032533796472127546),(1924,8855491099955487432747),(1925,86447494243346119557873678),(1926,981883686357368922),(1927,1080990361922953287),(1928,6862837345655286128655),(1930,9298240005716868702286),(1932,71032730817082911062605962),(1933,9298140900131283918875),(1936,1058470170803527819),(1938,8043618171433854951451),(1941,581900130890490747562029564038),(1942,626470808745984725866184605840),(1944,1035947767103086663),(1946,1504317181419708430),(1947,13577366650333239762992),(1948,12322934004626023915534),(1949,76171182140359338062487722),(1951,126454038577241),(1952,1058472370162229387),(1953,932352336927637648),(1957,842273747041992855),(1959,851206721006551054),(1960,58639839069354975732777094),(1961,6899798441129537486876),(1962,29059063855),(1963,581900129672843494267743715462),(1964,1139531116342124698),(1968,29058523153),(1970,226515570262104),(1973,72846414743955678869184710),(1974,1085468127255675049),(1975,76473450479738993235148974),(1977,5132029044302060292531397067882630),(1979,1035941724151701638),(1981,856725236946700783730016108570),(1982,109412029908202684592807978),(1983,1085481321395208337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577981 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2414251855f10c9 0x199c3208175125a 0x9444938d510e4a 0x248403082530492) (w 0x81c472881b0412 0xe1c1c58efa80c3 0x2192030c1ff00c2 0x1c942af80df093a)) (q (w 0xd8c4478251124e 0x137c43242199242 0x249c2af83951072 0x86409e83551ba6) (w 0x24b46fb8d9b109e 0xc3c18a86670ad2 0x7a448a8df11df6 0x2484030820703fe))) (q (q (w 0x260448242198412 0x239458a8e1500de 0xe24417827104ee 0x8641038525109e) (w 0x8f61968362843b 0x86610c8271043a 0x86410388e51035 0x5840b28724843b)) (q (w 0x924196835a84e3 0x102449643018432 0x5d448285230cce 0xc046f88a2f0e4a) (w 0x18449781ff122a 0x9c4417813d0432 0x206a030c207043a 0xa7402c82a515c6)))) (q (q (q (w 0x1403088e50546 0x9dc77d421984a2 0x876187829d1a6e 0x192138cd230665) (w 0x1b2c64783018f2a 0xb4451a829d06a2 0x383418086ca8677 0x213c2b188f68603)) (q (w 0x284052813d080e 0x94c65085d500de 0x1d7c49083011322 0x76c19d82a515c6) (w 0x1744180433b85a2 0x92414e827704f2 0x19a43af833b1df6 0xba416880610cce))) (q (q (w 0x86610c82f10e4a 0x864199821d04e1 0xcdc77d421d80c2 0x357c6474301866a) (w 0x203c278895d066b 0x94c1248bf10602 0x199c10c8333043a 0x4c41cd406180c2)) (q (w 0x12435d86af0e26 0x1d4c3e083e91072 0x244c43e88e3109e 0x1c942928a228263) (w 0x8660308123024a 0x2e541528c850739 0x4f4427836511ca 0x2bbc07d821906c6))))) (q (q (q (q (w 0x1cdc427421980c2 0x25ec03782a50136 0x86419582a3053a 0x18407d88e506ca) (w 0x864197835a8433 0x2af4150421980c2 0x2fb403083650662 0x944705884f01f6)) (q (w 0x87610c806111ca 0x48440784f10261 0xcbc1ae80d30e4a 0x23941288e0b01f6) (w 0x18610c821d00c2 0x128c3648a05181d 0x24ac291882c8263 0x87664c85c48433))) (q (q (w 0x20544128763103d 0xcbe4d088be8603 0xcbc18081430a05 0x1a543dc894f148a) (w 0xcee4d788b68603 0xd3648281551191 0x311a1e7c4390bcd 0x144a202c89704ae)) (q (w 0x18c4317835d0cc6 0x9ec34485fe88b7 0x6460c88694892b 0x189c24fcab90f71) (w 0x147615f80ce89bb 0x29a2290c2d1063d 0x17dc53a44d989b2 0xb7c1a7452583b6)))) (q (q (q (w 0xf7e1ef8598869f 0x308a2aac9d915d9 0x27fc25a45638586 0x2aec25a45dd9c32) (w 0x17fe1b381d28bcf 0x1a7a317ca871345 0x65c1ba834b06ce 0x1a543588b730f2e)) (q (w 0x108412a85d48697 0x1a1e0de87ec8cc7 0x11fc50e86f315fd 0x107475146ad890a) (w 0x5d43868d468d6f 0x8ac4de46bb801a 0x29c19d46c39d3e 0xa7c10f89908e17))) (q (q (w 0x3754306473384a6 0x1cde06c8ed88e6b 0x2ed239dc05d15e1 0x22422c474784ae) (w 0x1d560de87e08e97 0x1d6608b89dd17e9 0x1f4a261c79b0985 0x3db414e8767857e)) (q (w 0x1acc3e7477985d2 0x3a9c47946b3909e 0x1e6e47688f911ea 0x2faa3dfc2ad16a1) (w 0x9cc12e489187a2 0x14f421440bb8176 0xe2c2fc42738a56 0x2d1c24845f98a7a)))))) (q (q (q (q (q (w 0x212c53884dc9133 0x2d2c37644dd90a2 0x238e1c087cc9137 0x23424a1ca8714b1) (w 0x11cc22b495d950a 0x262608584e692f7 0x1c0e4f58c910e05 0x6324ccc0391609)) (q (w 0x6360398a4f0782 0x372c7a0825514b5 0x3dda4d7c0a719f2 0x3aa45c749b1800a) (w 0xeb41d78468936f 0x11a421d84669383 0x15562aa878a8877 0x1a3a4ebc0771d9d))) (q (q (w 0x122426749d99cae 0x2286450885293ff 0x3172511c6b91259 0xd5470a4a2f8a66) (w 0x29460f08cc6948f 0x35ca52dceab0cb9 0x21fa538c3cb14fa 0x29442fe45338a66)) (q (w 0xe2c5aa487f99ea 0x2a0e0498b2a94fb 0x2932543c94d0351 0x48477a4a499492) (w 0x2a6e0b78f52949b 0x2a7252ac3c514a9 0xffc2004a9d8022 0x167e1e3859e8803)))) (q (q (q (w 0x33fa224c4491a25 0x340a44aaf801a 0x130e6da84c28293 0x2d82559c4cf1795) (w 0x28ac6b74acb899e 0x2bb64fb8c3c9457 0x1f52577c1df1691 0x79c00747d5878e)) (q (w 0x17ee43f85fa801f 0x36fa43fc0051491 0x12345c44a49814e 0x12de1d484b695e3) (w 0xf8a583c16f1641 0x3420243e38586 0x2c260e28b76880b 0x1c0a589c57b1665))) (q (q (w 0xeec2cf47038016 0x1f561dd87d48b3f 0x35e235bc0110d6d 0x26c5834b1782ee) (w 0xc060ca8300960f 0x2a82590c089019d 0x116c31f4b2984f6 0x2cce0528e5c88b7)) (q (w 0x2d261c583871bdd 0x1d8659f87610ab5 0xb9e024801f05cd 0x2d8649d8c8d08c9) (w 0x2dce2fe86670891 0x115a5bbc91d14d1 0x21222a4c5491e62 0x29a25c4ce4100f2))))) (q (q (q (q (w 0x2e2e427884b1c2e 0x1faa5c6ceb31089 0x15342a44b9580f6 0x136e1e884da8a93) (w 0x1cca1c9c1af0725 0x2c2c3e94b9b95c2 0x2e6e5cd8d52975b 0x14062808ba50335)) (q (w 0x185a300c6010259 0x17b4601861b1e06 0x41445545ed8222 0xe342b24ba5900a) (w 0x23b40aa88bc8acb 0x9344f64bb59086 0x2274792819a9797 0x2f960a1881c913b))) (q (q (w 0x212a5f5cd911211 0x17b40764c039c02 0x213c15c87ce8bdb 0x213c04488f6980f) (w 0x207c1c088cc9823 0x195465b4a5f94be 0x1d9e16187669853 0xa8a61cc3d109c1)) (q (w 0x12247094afd95fa 0x5ac01c8d9e987b 0x36c430c4c479322 0x289e0538af3144e) (w 0x84e2e682930425 0x84c15185930ba1 0x328c5b68a270c26 0x24c2513c0a7197a)))) (q (q (q (w 0x3c3c47b4c5d9bf2 0x22c4085880a98c3 0x11f2642cc3909c6 0x1a4223ec81506d6) (w 0x15162a283cb0bea 0x271c646c4f10231 0x301c2484c998fe6 0x32de25187f8994f)) (q (w 0x22ca5c8cd851721 0x22d440e87d709ea 0x32ee0028b0489eb 0x115265fc1b9101d) (w 0x157c3904cc58816 0x1cdc1ad4cc787a2 0x1745bc473786be 0x50c71b881e9993))) (q (q (w 0x662667ce2d117e 0xdac41149ef93de 0x22a43a487d699ab 0x20e43e081170d5e) (w 0x33fe155887099d7 0x2bba689c4f11ec9 0x1f62577c5eb17f6 0x3bb44554d238376)) (q (w 0x34ee663871e9a6b 0x1cb24c0c0891301 0x35161df83c10cbe 0x11d26a5cb651009) (w 0x304a23ac84f1c2e 0x182c76a4c1388e6 0x1f243578a7f0336 0x33c5a384dd0f82))))))) (q (q (q (q (q (q (w 0x2ecc334848b1c2a 0x292c32085f902e6 0xb442fb82790bae 0xd6c3ae835f027a) (w 0xef41c5869104ea 0x1dac2ad846b0cbe 0x24823aec1e117d2 0x24b448289271d4e)) (q (w 0x2ecc156860a9767 0x1b2c3e4879514fe 0x17e46168669059a 0xd6c16882790bae) (w 0x17dc5258d4504ea 0x197c1de838b0d22 0x2fa43b5855b08d6 0xc22166c75d03c2))) (q (q (w 0x6d45c1860b08d6 0x1e5453f817b1766 0x350c36587c91362 0xd6c61d835f05a2) (w 0x15041c585d704ea 0x33ec16686690a56 0xc262f9838b03c2 0x17ce1c581e119f5)) (q (w 0x17e634a8f55019d 0x17e449684091209 0xd6c28c832d053a 0x9e413a835f027a) (w 0xe2c166852b0be6 0x240c663890084eb 0x102460a8628859b 0x89c13a45f38946)))) (q (q (q (w 0x1fca13ac6670716 0xebc2ea475d89e2 0x19f45d9c2530766 0x20e460a879697d3) (w 0x27ec63584e2985b 0x10dc2df4d459416 0x150c74e4d57885e 0x231c2af88c49ab3)) (q (w 0x353e6a788b29abb 0xa8c65680391975 0x14cc56a4cbb814e 0x31541fe83ca9abf) (w 0x31565ab8a1687fb 0xb2a6b7c9cf08b1 0x91a6b8ce9f0d86 0x26a44474d778dca))) (q (q (w 0x1d6603787589af3 0x3b62f58c1b01d9 0x306e24584891695 0x265e2e789970ba9) (w 0x24f2022c22f0089 0x494070493d8b36 0x2bd60528af49afb 0x24926c1cbe70541)) (q (w 0x36362e188cf0bb2 0x81c6c8c0a51b05 0x36c61038d829b37 0xa0c2eb840d0b09) (w 0x25cc20388cf0b7e 0xaac3f687e70abe 0x25f437682a51696 0x33c33487c90eee))))) (q (q (q (q (w 0x35f2206c6671b36 0x3d843f44dbf82e6 0x366c0678695081a 0xde40f6804a881b) (w 0x2d2c1be86e50fce 0x1f3435183e11132 0x1f8c3ed87d112e6 0x1bc03b807d0e0e)) (q (w 0x1abc378819b021e 0xd043e086951072 0x4f42dd80cf0032 0x6620e877102d2) (w 0x1bc5b086f30ec9 0x214c356884f132e 0x1f3c40a82ab0ef6 0x2bb42e785790032))) (q (q (w 0x5a423586690ebe 0x103420e8771026e 0x2c3338d9b019e 0x1bcc34740199b7e) (w 0x15e45b08355143a 0x12342e785d5187e 0x35fc6e887710ebe 0x2c333841d0cd2)) (q (w 0x3a1c05d437d8126 0x2ec5ea84d68177 0x36345aa40bb819e 0x3b34160823318f6) (w 0x19405d8ec50542 0x24c05782d105d2 0x1ee455c87c90eee 0xb0457b40658cd2)))) (q (q (q (w 0x19455583330542 0x119c01c802d006e 0x1963338093036e 0x101c0328a830235) (w 0xdf433481690ee2 0x19600c848b0cce 0x2a0c05dc11b08c9 0x20aa08dc6690126)) (q (w 0x2eb20dbc9250702 0x39cc067440d9406 0x1bb44a782a51dd6 0x24c032811b0d2a) (w 0x1c002837d0916 0x2a0c5f889d880cb 0x6f42ad8c270bfa 0xdf4245852b04ea))) (q (q (w 0x199c0328a2f000e 0xf6200cc0070032 0x19631586270946 0x83c00485cb060d) (w 0x1214670842914da 0x16dc00283bf07ba 0x15dc333875f0032 0x8b42da8669045a)) (q (w 0x226c067411b8cd2 0x16d46068b33041f 0x23f46f3891686fb 0x26321ecc5730ada) (w 0x2c6cc85b70456 0x64002866906fa 0xcc2448f6a890b 0x64334837d090a)))))) (q (q (q (q (q (w 0x1f8475987ee890b 0x214a356c7ed0b6b 0x3d8435646f3971a 0x1d9634a87b91572) (w 0xbc018833305a2 0x29b42448d7108ce 0x1d7c00c811b06fa 0x2bd406786670cd2)) (q (w 0x1dec41247db890a 0x140a4c6cb4d1212 0xaac4c6890718ba 0x1ee43ab8ab90d5a) (w 0x2bac2ea84070f82 0x35f409e815d06ae 0x199c334875f0032 0x140e1688af5019e))) (q (q (w 0x1457584d10dfd 0xccc16887650016 0x1f6c1ee8039006e 0xdf42428af5019e) (w 0x199c334875f0032 0x3cdc494411b8236 0x1fa21bec9231262 0x2132242c7e71d4e)) (q (w 0x134642588451d4e 0x213a3b2cd9b041d 0x119a3edc7eb00ee 0xbc01b898d8912) (w 0x12243b249978eca 0x2f84379885093b3 0xd941af813d0d5a 0x1ee424886af1572)))) (q (q (q (w 0xb4428186670f82 0x87c36185cb0666 0x10fc54982cb0852 0x187430b82a504f2) (w 0x33c4cb89d9026e 0x1d9408d8019000a 0x12143f0411b9b36 0xb2e245811a843f)) (q (w 0x1c0a242c99b1241 0x19040148d510a72 0x19cc48a83650612 0x24c668803d1c3e) (w 0x12141f487a10236 0x11e2184c695129e 0xab44a08d6d086e 0x1ffc40784ef09da))) (q (q (w 0x2bc242830909e2 0xfa43c28695129e 0x11343dc8ab907b2 0x199c067811b0032) (w 0x172c1648b2e815f 0x10a4774805714da 0x2b2c016843f0376 0x6d45958467099e)) (q (w 0x24c00c800512e6 0x1d7c16580af0236 0x19a408d81bd0cce 0x6608d80931b62) (w 0xb6220827d0b9d 0x213c1a68ba3101d 0x24e5ff84e280af 0x204c4298f1b1745))))) (q (q (q (q (w 0x46e0178ac2815f 0x3daa13ec66705f5 0x9f419942cb88fe 0xb8e00282e284fb) (w 0xbee002809f0acd 0x81c12482bf0539 0x11e60ee8b5e8613 0x1f32242c3cd0eb1)) (q (w 0x1fc2267c1bd1882 0x140e267878309e2 0x259a2b3cf3b0ba1 0x167413681ef09b2) (w 0x2f6226cc6950e0a 0x1ab66d08b0704a2 0x1fa2379c07b1989 0x4143d247038572))) (q (q (w 0x1d960378af28eb3 0x6740cc80750299 0x25ce0dd8a5680eb 0x20c20a8ca3b02a1) (w 0x24c40d789979a06 0x280e681893093b3 0x94c2b38e0f0e61 0x28404d87228e63)) (q (w 0x28ee6d688f8945f 0x1f243a9877718d9 0xe2e1c58de494af 0x227a541c2a90dd9) (w 0x265a549c7ed12d6 0xa9474f89310376 0x288c54984990dda 0xcf450a4997913e)))) (q (q (q (w 0x285644f8695129e 0x1a5c4c183790079 0x40c0dd8831027e 0x154c4a8819b01fa) (w 0x3d843f684870112 0x239c48b8a1510a2 0x227c40886951102 0x1d4c1428a56827f)) (q (w 0xa943d385d7020e 0x122c35c86ed125a 0x3d843f6813f11f2 0x24a434a8a1510a2) (w 0x4fe44f8811132e 0x4fc44f82ab0d0d 0x141209fc69512a2 0x1d5c0a78839018a))) (q (q (w 0x299c11346878f82 0x1e94483489f9ae2 0x4f46508b431196 0x45c4f383e7093a) (w 0xf343c447a5827e 0x265e33488b68f13 0x299450ac1bb0fd9 0x23a41cf867d0572)) (q (w 0x24b41f48713027e 0x20e41a283208cfb 0x288e34a8705020a 0x4fc47489190d59) (w 0x80c161845e8d5b 0xbc4c8445f8b5a 0x3ec41c4a57806a 0x299e0b78851027a)))))))) (q (q (q (q (q (q (q (w 0x1fb447c8a0f10a1 0x9445398e6b1b3a 0xc9445b4a73827e 0x7a407d82d10656) (w 0x2a4c57183589527 0x21443a9806f0546 0x1c1453982a50d5a 0x3ec3e086950d5e)) (q (w 0xd66533813f04a2 0x33142358df5153d 0x1f045b589cf0bae 0x3682356c8f91252) (w 0x1c8c069813f17e2 0x6621acc8e906b2 0xb9e473819d05ce 0xd6409f8e830dd9))) (q (q (w 0x239e2c98d6686b3 0x4f40a58dad120d 0x26220a5c8e91232 0x280c418498989e2) (w 0x241c0378a3a9407 0x1d6409e819d141e 0x23a448c8067020a 0x58c0b38722833b)) (q (w 0x68c62b88508eb3 0x76c1c8873300de 0x62c09e813f03ba 0x299e1c38a7c9477) (w 0x121c15287650335 0x4f442886950922 0x354a3b2c13f06ca 0x1d7c3988ded18b2)))) (q (q (q (w 0xa7c39180390416 0x5ac0b9816f0546 0x94c53387650346 0x2bfa391ca3b027e) (w 0x66c42847659d22 0x28ee09f806f014e 0x28aa4c5c45d1315 0x29ce4748a67986e)) (q (w 0x97c3478a9d00a9 0x28ec5b0829f0a86 0x17ac09f88e91232 0x1d6428a40558bee) (w 0x23e45b589070a6e 0x38d449485d700aa 0x4fc2f585f71b5e 0x170c20387c10d5e))) (q (q (w 0x29cc2eb85eb1252 0xd945f3834114ca 0x1ddc56789311592 0x9d452840558f92) (w 0x380449145438492 0x190436589550cd2 0xc823acc6031aa2 0x22dc66c810505ce)) (q (w 0x6d442885430eb2 0x20c4532836b06f2 0x1fb40de89731022 0x1f0415c86ab0d5e) (w 0x220433e86ed0d96 0xd94301813f122e 0x1294087819e85cf 0x11a40318b04833f))))) (q (q (q (q (w 0x1a640318d98894b 0x12d44654759949e 0xa842c784669103 0x4fc037870a8b1f) (w 0x163e2c7861c8e17 0xf9a48bc58d1671 0x23a448c8dad1532 0x28ee1ed8ce092e7)) (q (w 0xf2539c20b1581 0x42c408467d8cfa 0x21444fd81b30642 0xb441cf8ebf0e26) (w 0x32841ad82a5027a 0x4fc12988e91c0a 0x239e473829c94fb 0x223c5f78b550ece))) (q (q (w 0x158c45b8a7d0e46 0x4fc48c82530cd2 0xafc47347238cfa 0x245c1c9833a91cf) (w 0x1c8c14f829d00de 0x4fc1cd87130d8a 0x21421c9c3650cfa 0xc8c72480fb0352)) (q (w 0x245e09f81e9052e 0x6bc501879f1755 0xcec53ec8e91232 0x245c151806f0e16) (w 0x1c4c4fd86c50726 0x2d541b288b70736 0x4fc33e856311ce 0x2b7c5138cca8727)))) (q (q (q (w 0x82c2c985971b1e 0xf9c42881a30546 0x1b144748393027a 0x19f409f839b0e26) (w 0x29f21c9c365116e 0x6bc41883910296 0x8cc02a813f049a 0x1e450a414b9196)) (q (w 0x25cc0a088f91062 0x1b140a588510676 0xd9445b839b0e26 0xe4c1198055027a) (w 0x15639188cb0cfa 0xcec0d78a7d0721 0x93402a806f0e16 0xe6c38986c50726))) (q (q (w 0xd94391867d027e 0x93447340558cd2 0x1b4c034861a8297 0x93415f85ef04fe) (w 0x262c50140699366 0x9fe02a867d1232 0x2b546ba85571625 0x24645018bab178e)) (q (w 0x9fc1618b5511d2 0x4fc33e805500d2 0x282c3d288f880d3 0x13c438980790d8a) (w 0x19a445b839f0402 0x21440dc881100aa 0x1a40dd87ed035e 0xe6c4a2819c8403)))))) (q (q (q (q (q (w 0x24c41b68669116e 0x1fb410082a51316 0x20440d781bb10a2 0x232c02a80690372) (w 0x15648c867d0e46 0x20e401e83450f2d 0x45c64f86ec80d3 0x121c0ca88b70676)) (q (w 0x67633486950e0a 0x42c100c1b31021 0x7a434a87050646 0x299213fc19d10a2) (w 0x351c0d780dd177a 0xd94356890702da 0x2540538233007a 0xa746c9806f145e))) (q (q (w 0x15409f827f0542 0x2f9c4cb819d10a2 0x1a0c5868c0a80ab 0x13ac7b2419d9262) (w 0xc7402a866a84ff 0x35cc233879e8677 0x26f4625829507f6 0x2b2c1e08e9f15d6)) (q (w 0x10021c9c75f0bd6 0x185c5888acb0a56 0xb0c15f8b550912 0x4fc24483930c36) (w 0x100602a891911d2 0x1b45aa8a7b14c9 0xfec32e82c3161a 0x14e434485411032)))) (q (q (q (w 0x9fc2ad8b4113ca 0x1c4c20085f50bee 0x2464244839307d2 0x22dc09f805511d2) (w 0x172c67a406d8676 0x1fb404c8d81053e 0x14f46b582a50572 0x24b41f48785027e)) (q (w 0x175c02a892300da 0x1544a389228803 0x10042f7c55b09d6 0x24b2200c06d125a) (w 0x3a622f7c06d0bde 0xa8a335c69514ca 0x336c428467d8eb2 0x1ab609f806f014e))) (q (q (w 0x1d6433e8d430479 0x37b400c846508ce 0x20c4483866b0d5a 0x10042f785410a56) (w 0x1a54243813f0ebe 0x8f619d88b700aa 0x122c3f682b90e69 0xfa43c2823d08d6)) (q (w 0x1b602a806d125a 0xa211ec2e70079 0x214410082e789e2 0x1f044e785a700f2) (w 0x154491806d11f2 0x23a424989e508d6 0x80624c87ed1232 0x2d4c39a8b770b4d))))) (q (q (q (q (w 0x1f043658785139e 0xf44100892d07d2 0x248c03688f908d6 0x17d4565420180aa) (w 0x3464428433b877e 0x2f241e88459027a 0x3b4494840b0a96 0x248c03688f90ebe)) (q (w 0x14643ab89cf00aa 0x14ac48385411062 0x8f4496406d86b2 0x156c2a0866b00da) (w 0x9fa036c7c10402 0x24b403683e90402 0x13ac4ad806d847a 0x15641f4827f00aa))) (q (q (w 0x1e44ec88508403 0x1b402a89230b4e 0x23e423587c1139e 0x8f624c87ed0912) (w 0x1ec4389806d0339 0x8f42ad851907d2 0x344c408419d8402 0x6741c088310372)) (q (w 0x1b449883e9047a 0x232c398837c833b 0x24c43af813f01de 0x24b41f4878500da) (w 0x20c2077c055033a 0x156c28c81bb0b92 0x24a46ea873908d6 0x24c43af813f0e62)))) (q (q (q (w 0xfa43d8820100da 0x3bc15c87ed00aa 0x24c4440819d125a 0x1561f4871300da) (w 0x2c2036c52b0a29 0x101c1a340b189e2 0x3d6429b849d0a2a 0x128431540ef827a)) (q (w 0x1dfc34b86e105b6 0x18142f485710efa 0x13401082690436 0x36ac148899d07de) (w 0x1f244be86950de2 0x87421987b91572 0xddc2a8413f8abe 0x8063218a94833b))) (q (q (w 0x1f2a084c54d0211 0x2dfc27c421b9882 0x15211ec5eb1896 0x8fc169427f8cca) (w 0xd3c5d8862885a7 0x1e445442db85be 0x42c45a43598fae 0x14ac1fa437d901e)) (q (w 0x128c278880487df 0x338a1fac4e709d2 0x3c4206cc0d90c62 0x3b2441c87530282) (w 0x2b6419244018ea6 0xefc2fa8a2a8927 0x152e24484648943 0xeb41d78b6f11a1))))))) (q (q (q (q (q (q (w 0xf041fd82ca8a9b 0x187c67d42cb8b6e 0x15c629589f88ab3 0x1a2a2f4c62d00a9) (w 0x1e479c45ef988a 0x18b621f8b6e8c0b 0x2192318c7050d29 0x1ddc2df88630cf2)) (q (w 0x2232332c40b0f92 0x31dc02a466b962e 0x19f608b87528cf3 0xfba356cc070dd9) (w 0x26b441e43ef8a7a 0x190c432453d90a6 0x53c0cf46d38946 0x67e15f8de0829f))) (q (q (w 0x23da1b8c37110d1 0x22446846e1972a 0x199c02a470b9082 0xbb617680548ccf) (w 0x15232bc65700a9 0x18fc02a46558caa 0x197e30f865e8c7f 0x152330c61f0cc1)) (q (w 0x187c2b547239352 0x18f631e80548ad7 0x15231bc63700a9 0x18cc02a46398c72) (w 0xbe630f82f88c67 0x12c2254c4a900a9 0x187c25944b18c3e 0x12b625680548967)))) (q (q (q (w 0x15231dc63b00a9 0xbcc02a46358c6a 0x1cd630f894a85e7 0x1d7a39cc61f0ed1) (w 0x187c3b5475f8c3e 0x1dae5fd80548ed3 0x2fe23beca5500a9 0x2f6c02a477f8c3e)) (q (w 0x1fb630f896e8f4b 0x152408c61f10a9 0x187c628483198e2 0x215630f8c2690a3) (w 0x152440c61f187d 0x187c672452f8a5e 0xc5e30f8316916f 0x152284c50900a9))) (q (q (w 0xbd402a48cb999a 0x239e30f8d4c85eb 0x37da113c61f044d 0x187c6f548e98c3e) (w 0x241e30f8c8e91f3 0x15248bc61f16d1 0x187c54049199cc6 0x24a630f8f2c9247)) (q (w 0x2c5a496c61f1ca5 0x187c4b649318c3e 0x112630f84489297 0x29e2299c61f0a65) (w 0x153c02a495b8c3e 0x25b630f8bc68a9f 0x96a4b7cb7d00a9 0x187c446425b8c3e))))) (q (q (q (q (w 0x25ce30f8bb8911b 0x1e7a4cbcdfb00a9 0x187c671479f8c3e 0x5260a480549353) (w 0x10124d9c61f1a41 0x187c2fd44058c3e 0x196e30f865a8bf7 0x1e6a3b0c76100a9)) (q (w 0x187c624479b8c3e 0x137630f84dc93b3 0x294222dc45b00a9 0x187c3b84a038c3e) (w 0x15962b280548ee3 0x15250acaef00a9 0x356402a4a2b9852 0x227e30f889e945f))) (q (q (w 0x1521ecc61f07b1 0x187c65c4a519af2 0x1dd63ba805494ab 0x150a532c61f1abd) (w 0x187c1c945438c3e 0xcd630f83348727 0x19aa02ac5ef00a9 0x267c46445ef8c3e)) (q (w 0x19ae0ed8a8e8c3f 0x232e465865306bd 0xd7205cc5230171 0x29e606e899f97e2) (w 0x1404d82551959 0x29ee318832284ab 0xd7253ec2df0f2d 0x2a060f0825f1616)))) (q (q (q (w 0x1a4434785f51b49 0x2dac4544a8f83ca 0x1f242af8e689527 0x2a6647988f5152b) (w 0x1ddc5b58e310b81 0x3d40c94a9d8f92 0x2a4e54988b281eb 0xb6475283030c51)) (q (w 0x36aa16cc6950d62 0x27a43e443038b3a 0x231478288a2953f 0xb7c5694ac1918e) (w 0x4c60988ba2959f 0x10fc60984611151 0x215445a85d7088a 0x6f44f287d712da))) (q (q (w 0x229c45784f71386 0x32541e683e90f0a 0x22ac27587c117fe 0xae426188b4888b) (w 0x229c1cf82e7054a 0x11143fd83e90e26 0x324c22289c70daa 0x22ac27587c117fe)) (q (w 0x11244e187fa888b 0x229c457885505ce 0x22e2222c4450a56 0x111627584450f06) (w 0x324c261ca050d95 0x20ec4e3897689ef 0xf3417d8b048dab 0x1bc5cf84e704fe)))))) (q (q (q (q (q (w 0x1f0427b875317fe 0x1be465044f789f6 0x1bc5cf813d0e66 0x228c27b87531072) (w 0x6ec41d89c70daa 0x1fea27bc1af1b0a 0x13dc455852d05ce 0x1b542f388b88dab)) (q (w 0x130c60746d59146 0x35ec24e81af1076 0x13dc455852d0daa 0xfc41d44f78ff6) (w 0x6e44e346d59112 0x20ec0dd87d7141e 0x6bc3e086af1152 0x1be40dc84f68df3))) (q (q (w 0x1be613f852489ef 0x17dc295869104ee 0x89e5f882269113 0x11409d48899112) (w 0x208c0be88bc808b 0x20b420988c695a7 0x92c73544139206 0x76c12489ec8497)) (q (w 0x2af411386f895ab 0x7cc26983228df3 0x1a543d480cf0e0a 0x9fc38f88631a7a) (w 0x5446a8bd70a9a 0x89c444800b0022 0x1a3432086910a32 0x89e2fb86f906ca)))) (q (q (q (w 0x89c5ba864107ed 0x78c348868d098e 0x89e2fb86f906ca 0xc7a2fbcadd0dd9) (w 0x2c3a0fdc32103f6 0x190c3fc46f98d12 0x2b6625188628ff3 0xa8a45bc16f116d)) (q (w 0x2d32576c0a10416 0x2914205831f182a 0x1b2c3dc886d0d56 0xebc0f38bd1070e) (w 0x72c6cf87290762 0xa645434aef83d2 0x2fc457ac16b1876 0x37ca577c8b715de))) (q (q (w 0x72c2bc816b17de 0x2bbc1298bb31bda 0x22dc101820b0b26 0x2baa577c669007e) (w 0x37b257bc2cf1692 0x1f8237ccb9b0df2 0x137c476890512f6 0x263c190862b0946)) (q (w 0xe8438989fb1486 0x1dfa26fc06f17a2 0x29042128cc9078a 0x1be42ae84df0b8e) (w 0xb4406e8af70586 0x5ac61d888f06ca 0x29c12982a5116e 0x2cd46a944df812a))))) (q (q (q (q (w 0x29c26f81cf03a2 0x94c5d9899115da 0x19a401f88b7146a 0x68c1ae44df95de) (w 0xd946a88907061a 0x102c43441a3807a 0x28cc186cb4d0e52 0x21b237cc13d02d6)) (q (w 0x1464394886915b2 0xe1c1ae8a8105d6 0x1be64c386f8931f 0x11ac28c88550ab5) (w 0x2dac42b88630bae 0xf8c0d148558946 0x29c2b58f0d0347 0x15ac0d18e24946b))) (q (q (w 0x68c7144a81814e 0x263c51a8a8110aa 0x15ac5f3829d0466 0x28405386f900de) (w 0x17ba0d1c669116e 0x1be40d18d4714f2 0x19a445b80a1014e 0x68e57784df1b06)) (q (w 0x166430a822b1b0d 0x33a26fcd1f07c2 0x3a643a741a38346 0x215666183cd07ea) (w 0x204c2788d4516c9 0x1c5c50f895515ae 0x14641cd87130e2a 0xd9407d8855145a)))) (q (q (q (w 0x5ac6958a870352 0x215645b803f014e 0x25246b0820b09bd 0x19a445b856b10aa) (w 0x164c513873089bf 0x94c4c88aed01aa 0x35626f8669014e 0x6a226fcc4d0f81)) (q (w 0x257c40748558df2 0x1e544a785b50366 0x351c36586950f46 0x2540ee83e314aa) (w 0x19a404d80a10df2 0x215a45bc2d10ad6 0x36d448a88ff08e6 0x38a47208e251a8e))) (q (q (w 0x31a242bca551c4e 0x272c2f7886d0c86 0x22dc42b45ef8df2 0xd7416885ef05d6) (w 0x94c334803f0df2 0x1bc0d180d5053a 0x17be04a809b0142 0x28cc54d89d11395)) (q (w 0xa54050835f1876 0x2fc40d185ef054a 0x36d468e8ec28bdf 0x215e5d987311a22) (w 0x3bec7128201110d 0x215c37c8d2917de 0x354c37c485786ca 0x163442b8c1906be))))))))) (q (q (q (q (q (q (q (q (w 0x25404d80a10b26 0x17bc14b82990406 0x72a14bc1a301aa 0x26443a38af515da) (w 0x216a2c6c2531766 0x3ec57a81e914f6 0x1636105858d10aa 0x360c2c689c91471)) (q (w 0x68c14b80d517e2 0x68e067866901ab 0x23c409680f11221 0x23fc2bc83c70aea) (w 0x6e45db8828852f 0x14b41c088288b1b 0x1be628c85510bdf 0x17cc56283451185))) (q (q (w 0x1be447f84a30812 0x154436583650f2a 0x78c0ef888711f2 0x20222f9c51903ca) (w 0x151c3d484f10372 0x221c2f783c9078e 0x151e0f281df03c6 0x6bc42481171859)) (q (w 0x60c1c088c31052 0x22bc0f281df03c6 0x221c2a3867b06ca 0x7940ef81e30a32) (w 0x24520c1c5f30cce 0x390c4a383a10806 0x7940ef81e304fe 0x1b3a1d0c695129e)))) (q (q (q (w 0x100e46b886f09b2 0x100c48a8abd1b69 0x1a0c34083a109de 0x1ee45a98a1f0306) (w 0x390c28c88870d96 0x7940ef81e304fe 0x60e2f98667115e 0x212459281b91051)) (q (w 0x340440488c30346 0x77c0f284a3196e 0xe8618e811d03c6 0xddc3148c871051) (w 0x248c43988c305be 0x170c1b282330be2 0x244420f82010bb2 0xf1c1e185751102))) (q (q (w 0xc74301888711b6 0x77c0f287b9164e 0xf24408840703c6 0x8cc16d88c28787) (w 0xf0c3f685d11bda 0x15d414083a111fe 0x221c2bc83c9078e 0x1b2c3ca88f90306)) (q (w 0x77c0f287b9148a 0x17e418e811d03c6 0xf0e67986ca85b7 0x251c278858d1011) (w 0x9fc7218695129e 0x78c0ef888705b6 0xf0c72142db83ca 0x22bc333866911f2))))) (q (q (q (q (w 0x7940f181df05b6 0x2044203845285b7 0x1f2414b83d1139a 0x79433386691c86) (w 0x60c1e481e303be 0x15e42bb861708d6 0xb6c48a89ff11e2 0x30cc4d688c28807)) (q (w 0x169c2298b89080e 0x77c0f2829707a2 0x15dc30b846b03c6 0x23c46da82a50af2) (w 0x1f244e68695129e 0xf3410980ce852f 0x1154229806f00f6 0x20443f684070ba2))) (q (q (w 0x15e41e483c70aea 0x84e13f88f108d6 0x4b41d086f31221 0x9fc47c821311fe) (w 0x29144e68297121a 0x1b2c3dc87c90f2a 0x77c44383c70aea 0x36d40c181e503c6)) (q (w 0x185c24c87e508d6 0x27fc47885790aee 0x100c45782db122a 0x15ec55b868c825b) (w 0x4b434a894f0af2 0x60e2ec8a94825b 0x27e20efc52d1af5 0x69a0f1c9f10a5a)))) (q (q (q (w 0x69e03780fb14d6 0x21c40f2c1b91029 0x49c3e780cf0556 0x35c0178d691b9a) (w 0xa5e526875c8427 0x138c14b81b914c1 0x1b2c4388a05102a 0x127407d80cf0556)) (q (w 0x228216dc7cf107a 0x12cc3be884f180e 0x107c23589eb0912 0x21341d88ca908ce) (w 0x256c25943a1825a 0xe8416d43c78cce 0x1b2c50284e9079a 0xf1c07d849d0bca))) (q (q (w 0x84c52681bd01ae 0x35c52683c7107a 0xb6e26184e28427 0x3ec1098a61052e) (w 0x19d2109c669093a 0x232214bc4e3141a 0x122c4eb43a18d72 0x1d4c3658a0509c6)) (q (w 0x46c38382e3019e 0x3ec0938019005e 0x49e10980d7093a 0x25ac03789ab002d) (w 0x2fb467b43c98ea6 0x100c1e480ce8807 0xec407d81270242 0x199a090c21301ae)))))) (q (q (q (q (q (w 0x35c09081278966 0xf2606b81268243 0x84c07d8bed08d1 0x48609083c9083e) (w 0x3ec1e6849d09bd 0x6e44b241218242 0x27ac08e84a88427 0x35c09783b10236)) (q (w 0x10021e4c12d0242 0x1ab417c80cf1d6a 0x6e40ee8d970e5a 0x122428685b90e72) (w 0x9fc24189e10916 0x2a24234843b175e 0x4a41d880fb0792 0xbc01b8707006a))) (q (q (w 0x4b409080d7025e 0x100650c88388793 0x212c4278c071281 0x3ec52b82128807) (w 0x1f5c27283228427 0x1c1410980cf1426 0x100c3e086950d5e 0x10a413f811b08d6)) (q (w 0xbc0028469078a 0x12cc257812f006e 0x48409483c901ae 0x34e46558b3f01f6) (w 0x4a40de80d70792 0x129415141218242 0x33c70888d28253 0x84e037809f1ad2)))) (q (q (q (w 0x213a151c06f1609 0xd46c843c58d72 0x48406b81b30256 0xd6244848b041e) (w 0x2b0a107c0d71809 0xd4090820f0146 0x156c25f8d30806b 0x34c2107c03501ae)) (q (w 0xd406b820f097a 0x36241e38a5e841f 0x2ffc1b284e3183a 0x49c24e87c11132) (w 0x36b42594127835e 0xf2609683b10cce 0x27ac244848b024d 0x1b8a093c12d0762))) (q (q (w 0x2e0c150824b0412 0x297c2484209854a 0x1a6420f84b30efa 0x33dc1e383c9035e) (w 0xf1c10486690762 0x6841e4812719ee 0x122c4f58489034a 0xd408f8125041e)) (q (w 0x48406b83b101f6 0x4b41e54035825a 0x48609689e4823f 0x2872093c12d0e69) (w 0x4b44f541a1825a 0x8260968b74834b 0x4a107c12d1385 0x4b40044013825a))))) (q (q (q (q (w 0x92e09685308013 0x1f4a1e3c12d19e1 0x4b458143c9825a 0x100e0968cde8797) (w 0x278221dc12d1ae5 0x4b423f4453825a 0x120e0968d3288ff 0x2e3a257c12d0cb9)) (q (w 0x4b46f844b3825a 0x61e0968186897f 0x3b7a261c12d1b75 0x4b476944d9825a) (w 0x13a60968e2689cb 0x153a286c12d0ca1 0x4b45ac4531825a 0x14ee096853a8a8f))) (q (q (w 0x1e7a007c12d001d 0x4b4240454f825a 0x15d609686b68903 0x26da2bbc12d14b5) (w 0x4b46f94579825a 0x163609687608af7 0x2d822e8c12d0ef1 0x4b42a245e5825a)) (q (w 0x17be09687668a8b 0x17b22f9c12d1b59 0x4b474945ed825a 0x194609687748bf3) (w 0xff232ec12d0ec9 0x4b453243fd825a 0xe4e09683928d03 0xb2a341c12d14e1)))) (q (q (q (w 0x4b44c542cb825a 0x4b609683ee8d6f 0x26e434b836f06e5 0x2b3c16f8147028a) (w 0xc8a0a2c1eb03e2 0x19ac6d941478216 0x45c510883686df 0x160413f884a86e7)) (q (w 0x51c4c48e0912ce 0x1c1418e87f3138e 0x1d743e08bff0d2a 0x19ae278829687df) (w 0x42c41f81b30ffd 0x1f045ff8969022e 0xa941b286b68d9f 0x2b2a37cc39f0736))) (q (q (w 0x18ec2894707986a 0x127c31547358a56 0x1b3c33388a48ec3 0x1d9e096855a8ecb) (w 0x1b3e36786691149 0x2d0a223c36b088d 0x3ec01a8199027a 0x1dd62a38b3e806b)) (q (w 0x2d4c270866d1269 0x1f0443286cb17fe 0xeac1d286cf11ba 0x3da1d2c7650752) (w 0x156a07bc1930372 0x54c0cd43a98d0a 0x2a9c0cc43ab80fe 0x19b64a9819a89c3))))))) (q (q (q (q (q (q (w 0xd6a367c0611191 0x32cc0bc4765901a 0x33dc59041798a2a 0x1de603788690e22) (w 0x1ccc69f8bef001d 0x142c348479f84a6 0x76e0ed8bca8fa7 0x229a3f2c7051c91)) (q (w 0x23da3ffc84117ea 0x20434b48098d72 0x2e02406c3a5010e 0x203414882330686) (w 0xb4406182ff1306 0x1b04191831f0dda 0x1ae4489887d116a 0x27a436586ab1012))) (q (q (w 0x202601e83650f92 0x1f043578bf51169 0xdd417f869e901b 0xa1c03e8323063e) (w 0x1aac15382a9101a 0x244c365803d0dda 0x20361d288b510fa 0x1a5437682870fc9)) (q (w 0x1faa408c1170ea6 0x16841f648298376 0x3b60768baa87db 0x2baa2d0c1b50fb1) (w 0x2cc22c483f84ae 0x1f244e6840b0212 0x2ab2059c695129e 0x13fc2828049086a)))) (q (q (q (w 0x13bc27683a718be 0x17b2084c3a50946 0xe9455f40ed81da 0x14dc1c780d0874f) (w 0x1bc09e879e81a3 0x248a1c7cbf507ce 0xa321c4c389049e 0x10d606786e1168e)) (q (w 0x5d427fc61f0079 0x184555416382c6 0x17b67ac892e8a0b 0x1b8625681631481) (w 0x1b8442ac5e7125d 0x2efc22d46e19192 0x1b8400a80070e46 0x340b184ad0a2e))) (q (q (w 0x116c13f875a90af 0x54003872310ae 0x340b184ad0dc2 0x16a63b785a88dc3) (w 0x24ba3b7ca41125d 0x14b4520882f033a 0x58c46485130a32 0xe5a0cec6e101ba)) (q (w 0x63e491818f1482 0x1b842c381df105d 0x215e4978b0f0a32 0x2c3c0c783510d1a) (w 0xbc45a185fb05d6 0x6740b186e112e2 0x280c42b418f81ba 0x674178818f0492))))) (q (q (q (q (w 0x24fa0c7c6e101ba 0x1faa42bc6cb0d56 0x213c518809712d6 0xb440c780cf10ae) (w 0x1c006801519de 0x63e0ce82f1116a 0x215e4278c110cf9 0xbac3708bf11245)) (q (w 0x215a437c19d05e2 0x1f244f48435036a 0x21bc1198253019e 0x63c6a382f1116a) (w 0x6740b180dd001a 0x213c76383c6886b 0x215e3578163002a 0x141c4f384eb0bf1))) (q (q (w 0x542fcc49d0956 0x114c763846690df 0x22063578873909e 0x2204443c3db0a8d) (w 0x213c42b886f161e 0xa041b182490346 0x22d43708163002a 0x2aac437c43517fe)) (q (w 0x5408f84c7086a 0x107420b8163001a 0xf6c4394881961e 0x22d435780151102) (w 0x131c32f4873961e 0x21ca0c7c18f05d6 0x213c5ff80150bf2 0x17e645a8857116a)))) (q (q (q (w 0x12ac0d2888708c1 0x58c00a85170a2a 0x35c512870c90af 0x289418b8da090e7) (w 0x1b8400a800710de 0x215c20e8873161e 0x2aaa18bc1630bf2 0x21cc5878317031e)) (q (w 0x342fc8857083a 0x2e5a18bc6e102c6 0x17e600a83db034a 0x174c1bb86b10691) (w 0x20bc224892f0f32 0x143408f81a10c56 0x3478c85f90aba 0x12ac24e86e11192))) (q (q (w 0xd2600a81630a0e 0x14dc2e1867b125d 0x514684882f00a2 0x18ac13381eb03e2) (w 0x1ddc55c89a70f22 0x1ee431482d913d2 0x3c2456789b90f92 0xf1c0378349124e)) (q (w 0x2f400a849d0a0e 0xb7c0b1891310fa 0xe9406786e11192 0x514296882e83d7) (w 0x22d418b88c90f22 0x249c067891310fa 0x1b845a187c913d2 0x7c61d2816300de)))))) (q (q (q (q (q (w 0x7c216cc2f10a09 0x3416c41f18cd2 0xb6429684fe85b3 0xb660b18b430a26) (w 0x100c1258d0b125d 0xf6c0d284668497 0x7c412583c1062f 0x23240b180150a26)) (q (w 0x1a4c49741f18f82 0x101c2e185d70cf6 0x7ac31485150c82 0xd943bb81f1093a) (w 0x249c78489b90f92 0x1b8446482df02c6 0xd245a141eb819e 0xb7c0b181eb1cda))) (q (q (w 0x24820f5c6e11192 0x141c1e341f18b32 0x7a41ff81f08497 0x18ac19284670abe) (w 0x137c55c86ab079a 0x127408b87b90d96 0x249c06b8a25109e 0x58c00a85f30ad6)) (q (w 0x157c3b041f18dc2 0x7c445a86691242 0x58c2f98927093a 0x5420b811f0dc2) (w 0x2af414f41f18956 0x248446782330686 0x17cc49386690d9e 0x101c3708163002a)))) (q (q (q (w 0x248214fc06f03e2 0xd8c11988cf062e 0xa7c45a82df1192 0x101c20b811f03e2) (w 0x17cc49380dd0956 0x1b840b1801500de 0x54037824b0a2a 0x3bc47441f182c6)) (q (w 0x1abc3bb8ab90336 0x1f243dc886509fe 0x2484427855f0f82 0x14dc4a1882e81df) (w 0x249c736841d0a6a 0x184367875f01de 0x213c24e86e10cd2 0x7c406b8163144a))) (q (q (w 0x45c0f8875281df 0x289442780ef116a 0x1c32077c0d702c6 0x5400380a90be6) (w 0x7c60778163001a 0x2ef41b280ef1131 0x2e5a0f8c0dd03e2 0x5438685f3090a)) (q (w 0x25c518424b893a 0x15a45808534853f 0x14147a8841d1cda 0x58c0068015000e) (w 0x92c427431781ba 0x58c00a8481053e 0x22d407784ab01ae 0x24820f8c1f1062e))))) (q (q (q (q (w 0x3bc06781eb11a6 0x343c3ed41eb83e2 0x92e07780cf00de 0x33c4938a9f134d) (w 0x7ac5e7875e853f 0x345a5829f1e32 0x7c446480ef019e 0x13fa077c24b0dc2)) (q (w 0x3be0f880ef0376 0xb4c2f641eb85b2 0x244c43e884f1432 0x24ba0f8c3a51192) (w 0x58c0778f591376 0x51424987908497 0x2b3c0f8824b105e 0x1aac0f588b505be))) (q (q (w 0x3c243e486cb13d2 0x1b84489887d019e 0x58c0778b43124e 0x6420a2c3a51192) (w 0x29c07d8ac703d2 0x3bc5a1800d144a 0x232416f814502c6 0x177449741458dc2)) (q (w 0x1b8407d88c91eb2 0x17720c8c16301de 0x37c075880f020a 0x213c46486e10322) (w 0x3d64497819d028a 0x1dba06fc16301de 0x232416f81170aaa 0x51442780df105e)))) (q (q (q (w 0x37e370816301de 0x37e06f81eb1169 0x63c06f8163133d 0x3bc06f8b0f0dc2) (w 0x131c520866081bf 0x3743708163161e 0x58c1ae82eb086a 0x157c49340eb97e2)) (q (w 0x5160dc84fe81df 0x37c47b8c8d1241 0x19a4427880f020e 0x111a0a2c0eb028a) (w 0x20bc3c586c70e12 0x3ac46481b9109e 0x1fac03c842c82c7 0x22d416f88f70376))) (q (q (w 0x45c0b1880f0802 0x37c0a288b505be 0x213c37080eb1192 0x20dc0d7882e81bf) (w 0x23240a2c3e90e26 0x226a06fc0df01d6 0x7cc0a340eb835a 0x23240b5899e828f)) (q (w 0xdf43cb4163828a 0x58c1688aa5116a 0x6cc0068015000e 0x2fd20a2c1451192) (w 0x232a0b1c39b128a 0x54003816117e2 0x6ec3f58933019e 0x213c33388b5022e)))))))) (q (q (q (q (q (q (q (w 0x288c033418f828a 0x22d40c788c9069a 0x37c0dc880f0cce 0x32fa033c145109e) (w 0x213c1a680670262 0x63e06f8905028a 0x184067896b1051 0x25ac067418f831e)) (q (w 0x1e5c5f88a3e8323 0xd3416f8a10833b 0x5840ce41eb9192 0x63c45a811703d6) (w 0x37c0a2884f00ce 0x19c76d883880cf 0x45c06f8145109e 0x13fa0c7c145109e))) (q (q (w 0x1840c8419d80ce 0x203c0de87eb033a 0x63c45a884f020e 0x213c76d8839028a) (w 0x19e0a2806701be 0x1a720c7c3a50f89 0xe94001419d874a 0x7ae1d286a28007)) (q (w 0x1b5a0f8c3a5076d 0xe9434b424b874a 0xb4e1d2869a853f 0x7b2122c3a50489) (w 0xe9443b41ed874a 0xc5e1d2874285b3 0xdd21a1c3a51d19 0xe940a64349874a)))) (q (q (q (w 0xd361d2844e829b 0x3b020abc3a502ad 0xe945844375874a 0xd2e1d2834a876f) (w 0x22a200c3a50e55 0xe940a8408b874a 0x10b61d28c7c82a3 0x4fa03ac3a500e9)) (q (w 0x1b0453d413f874a 0x333a1d2c8b5019e 0x7841c44435832a 0x111e71a8cb48713) (w 0x21fa224cc470f3d 0x26c43b8444f87b6 0x19a4333841f001a 0x4420f83c68903))) (q (q (w 0x165c58e83c6890b 0x27c34c8ca90022 0xf9a249c41f000a 0x1f5a255c11713ba) (w 0x114c22741918322 0x113e24980110a8e 0x6463a981170321 0x64441d82131095)) (q (w 0x120420f800d16de 0x113c047806f0926 0x84e242809d0db6 0x20ec70888d31095) (w 0x274227808f0322 0x124c067848500de 0x15d2047c6db0902 0xfec0478a090c6e))))) (q (q (q (q (w 0x114c2a384b10426 0x14ac29485270022 0x107c28b800d0db6 0x107c0028698811f) (w 0xc920c8c08f00b2 0x12745f9421385c2 0x15742f2849f0c56 0xb7c42685750ba6)) (q (w 0x124c0678011159e 0x120441d805f027a 0x5c441e8059083e 0x64413f808f02ee) (w 0x113e13f819080bf 0x38cc4518af91591 0x68424e87390956 0x33c00680110796))) (q (q (w 0xf3449d813d0926 0x16420f805f08d2 0x23c0bb844f0902 0x22e41bb8ac88797) (w 0x33c719881d1146 0x4f424983cb189e 0x23c02f817702ce 0x16442ba405f8902)) (q (w 0x1640c8846900be 0x3caa02fc41f011e 0x17c0e8805f1cda 0x994122408f9966) (w 0x59e2058ddd0b7e 0x36aa0c8c2ab1d61 0x4f463142459962 0x1f04311809284cb)))) (q (q (q (w 0x24e08587a90f2e 0x1f621bbcc6b0ce5 0x301c29e43cb9882 0x20f472787fc883f) (w 0x6ec3e7444f917a 0x110e04884428903 0x29400285691aa5 0x20f423e8844890b)) (q (w 0xb442068541113a 0x124e34a86b1090e 0x1a3c2a0889d0d59 0x124c199830f0626) (w 0x64a189c695090e 0xc4420f889d0a7e 0x18143674311861e 0x26ec5c688bd118a))) (q (q (w 0x273c34a84871e16 0x1b2c3ca85b50f82 0xb4188833305a2 0x1bc00483130c02) (w 0x1d7c050817f0122 0x14241824d0466 0x1a5424383e90e26 0xbc10380a50cd2)) (q (w 0x41c3e5402d890a 0x1bb435682b90ea6 0x77413e833700ae 0x1bc34a8487005a) (w 0xbc10380a10122 0x2242016c485000e 0x22fc45e88c51c76 0x121c5ff80af096a)))))) (q (q (q (q (q (w 0xfa434a87c10e26 0x77413e833700af 0x2274071867e815f 0x3c2c02b81b914be) (w 0x1a5424383e90f62 0x3b40578a750bae 0x1d7c2418295005a 0x1bc1038007000a)) (q (w 0x121433480a50142 0x12c2016c667005e 0x136c3b840578936 0x41c09e880b1006) (w 0x1a5424387530336 0x294a057c7c1139e 0x1fcc3ae82e716ce 0x1c29681b9015e))) (q (q (w 0x66a057c3e90f42 0x116470b83d114ee 0x210c52c882281c7 0x1dc420380e3117a) (w 0x121c4e780af1b52 0xb400386950f82 0x28405286670cd2 0x22057c06f0122)) (q (w 0xc247b685d10eca 0x19a43af40e3840e 0x2413a8731020f 0x38c23c86671a6e) (w 0x94c14e8091005e 0x24a20bfc207015e 0x1cc402b852b18f2 0x5fc33483330ebe)))) (q (q (q (w 0x199c14e80e308f2 0x29401680af04a6 0x81c003802f0122 0x3222016c2071b06) (w 0xb5c182402f881e 0x1b441b3864f01ca 0x7e436f82d30496 0x3fc0d5880e815f)) (q (w 0x1a7c1a4829f109e 0x244c464861f06ce 0x6c0ab40e390fa 0x6e0248133017e) (w 0x23a024c29f0d3d 0x166205fce75083a 0x6a442040e58c9a 0xd3a099c0fb022e))) (q (q (w 0x18c41928133027a 0x73416f823303d2 0xa8430885ce8267 0xee40728599158e) (w 0x74409983af075a 0x217c42d827f039a 0x190c1b68d2681cb 0x175c2cd89c513be)) (q (w 0x4ce0e883af0b9e 0x350443484730f0d 0x29f408b88411b9a 0x55e2cd885f0e4a) (w 0x89c4ef86430f59 0x166c0ab813304be 0x74407282990b32 0xc740e6885f075a))))) (q (q (q (q (w 0x4ce62d826081cb 0x7341d781d101ca 0x39433488a681cb 0x2392072c27f039a) (w 0x16e42cc41578a9a 0x5fe12989c5041a 0x32740d5c5190811 0x14644f741f98bf6)) (q (w 0x175c5b5854c841b 0x128c08b820d193a 0x7e442d87110e52 0x7740bf83bb0466) (w 0xee41d683af0cd2 0x275407281d1039a 0x35470e813d0682 0x5fc12e827f0502))) (q (q (w 0xebc072866903ba 0x7440e683b9075a 0x15c40bd41f983c2 0x387413f80d503f2) (w 0x5fc0f0825d0502 0xeb41d7866903ba 0x3940e881cd0772 0x2cb4151898e83f3)) (q (w 0xd5c06a87111676 0xa040fc82d105da 0x7740f0817f04ba 0xebc1d683b903a2) (w 0x394334885b039a 0x13ac07c8d8882ff 0x45c14b89070e5a 0x166c2d6822d045e)))) (q (q (q (w 0x3542cc8711025e 0x7441408bb30406 0x197c42d83bb075a 0x182206ac1e7077a) (w 0x26743c281e9168a 0x175c39282ad07d2 0x33c09385cf138a 0x197c25189b501aa)) (q (w 0xeb40e8823304fe 0x21b407283af077a 0x15c40bf8669039a 0x4f462740d5839a) (w 0x19a442d8b3b01f3 0xec40728bd10e22 0x1c9a072c1cd075e 0x20044ed81278372))) (q (q (w 0x73425186430ff2 0x39443680d513be 0x4be13f866910b6 0x1fe40bfc1b31001) (w 0x216c4ef886d0946 0x39413f812f1082 0x35606a8669039a 0xdc2072c13f1529)) (q (w 0x4fe385812f836a 0x23943ee848d12b9 0x1bc14682ad0556 0x11343e489e91382) (w 0x260409341e7819e 0x99459d412790da 0x1abc72787f683f3 0x1c440fc87c1024e))))))) (q (q (w 0x92c39e847a824f 0x644146842f055a 0x13b42778c5f08ae 0xf443e389cf13d2) (w 0x2f4443687c10f92 0xebc1d886e7024e 0xebc09981e710d2 0x35438f80cf03a2)) (q (w 0x79c09f8233039a 0x49e06781cd0466 0x199c42d82330409 0x33c06a871f024e) (w 0x11340e680cf027e 0x267 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(7,810744151738220686),(9,98967590600851),(11,657604719695413264),(12,113812004331655),(13,3189387694596430508555433180109260502945939471),(20,16980344920),(22,129204898619527),(23,13355924648407215857675),(26,10552596076484711604255),(30,60),(31,100067303481398),(32,68727060520977),(33,138548196900888),(34,576945347090337350419834077318),(35,100066027593782),(36,247603725516224686323537100806),(37,747805852612901954708832616486),(41,247610677356250354299502420008),(42,9335115480016474161266),(43,8855387528161456685171),(47,14698537099),(48,1080966727188471920),(50,13651725641505651310642),(51,16107331696),(52,32439284260886),(54,139102919409818),(57,126458401448070),(58,117578587760863920896786449),(69,193132550029904561722414415878),(71,8670960626971927199878),(73,63227824627737),(87,38091501563654387629563847918265568835384834605062),(88,4697825302),(89,481935193209880593),(90,102266796474422),(92,4612167953620597448730),(93,623994626214575608730402488462),(95,1058466873409667279),(103,1425454),(104,9335038889131766866060),(106,1040425531965784198),(108,134702389682331),(111,131956093378672),(112,932332544376094855),(113,39880612679050762345827399152898752518),(114,20605366676720917908702815054700265506),(115,1058466323049701515),(116,111229809129352856005836879),(117,131952066928687),(118,9335137998015014060238),(119,8855491060922825105507),(120,481941791085035599),(121,65289853400927223210492040),(122,66498779238556251163148428),(123,606657117106701645274896547980),(124,10402324511),(131,15235211379),(132,471006293420127573605149637940037407621126),(136,129207784546474),(140,56630755057686),(141,114363102060679),(142,15436529779),(143,116561924391106),(144,139103053611202),(147,6420237133460815265907),(148,70730204160225930347069582),(150,9335106470618263584975),(151,62265546432370263026163727),(152,517963987007258649),(153,6420237133460815265871),(154,113813011087441),(155,114363102478471),(162,131952066846832),(163,1396172513025056793),(164,8634062628074497925234),(165,1085496718316134573),(166,14351832620417824284678),(167,104584702257691367454269459),(168,6490618679009670944675045876916230),(171,13087146062),(172,7583793169),(173,581900130816564151434351984796),(177,32989040074766),(179,60149737269758787654810196241998233606),(188,66499000662538279307149450),(190,483357),(191,13087531032),(193,4612203994514123972650),(194,68727195140188),(195,6899906535768945041562),(196,9335137998013403193519),(198,623991301078176776750103748742),(199,264949393471234821048244518918),(200,1360130521329647633),(204,157232243359766),(205,157232243359758),(206,1787947744971800582),(207,1085496714558021798),(208,1139532216458084546),(209,8523238029752802369582),(210,116562259992770),(211,157240565883023),(213,121503753134106),(219,1135033560404377661),(224,80273610948643),(229,873790146729820294),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(233,14905419600110310195234),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(237,8671005642625155195053),(239,120410617634973),(241,986395533261389979),(242,86871686496284),(245,1823976541990764550),(246,255045873156951779398740230154),(248,1805998431794724936),(253,93702598165046504173453352),(254,10847144912192706764806),(256,563013182924087356),(258,463901001343385614),(260,132505379938498),(263,119310703411353),(264,66499000698567076326113426),(265,11437499269896189689875),(268,9298212941231439978587),(269,83572548313112),(270,58830449360938),(271,916146359718112997029787877392),(272,833262149740863630),(275,139104395567159),(282,32438411829274),(284,50031738830877),(286,1139543212648243352),(290,517972787999858726),(291,10994736881380184383498),(298,8671005642625087955083),(300,76473450479738993033724076),(301,8634062610483520036979),(302,1053937981860438154),(303,1053944578930204810),(310,1396172513025007638),(312,56826413428427738337034390),(313,1139539363417907338),(314,139100771770541),(319,1892466),(325,1360149213027319846),(335,1751918947952836614),(349,2271877479334687806636249575604240),(355,8892168412026620747834),(357,596757829693219434431705006248),(358,886435798775263854489156403279),(364,31738103172507353634668578),(365,5906251798),(366,58639506901844915670564998),(369,8634008573885799587975),(370,11289668611578937106450),(371,16980344857),(374,102816485367922),(375,8855491084563197567006),(377,102816619585650),(378,9002857887516289294450),(379,8486439136441897910466),(380,819754100241612915),(381,8486434621845811880075),(384,8043618171436137005087),(385,13208386732862775025702),(387,102816753819818),(390,7018293141066930305647750995992602),(395,56831271426894235342291425806948884514),(396,138549002207248),(407,1441271740009513050),(410,76473413581726355199197299),(412,12416630957),(413,1139543212312625357),(414,21475221521),(417,14942074387581001416719),(419,7505387856700126030729720984199195),(420,14351814606019314769930),(421,16616546745664767841152857628687286278),(422,7890714018136336801458600781561871),(423,517946396431958042),(428,7600878292668978028559),(439,76171219020333935068840108),(441,32439284260893),(442,1825612476385536330874805383479311),(443,113650464543063183574097942),(446,1080963976328511511),(449,2515266397298923014271456770277404),(452,8670811987840976789619),(453,1139543211641364653),(455,10552596058890377289759),(457,626470506330039857426747220083),(458,517972787932479526),(460,1616860993286897712),(464,131953878057007),(465,1657386792192172049),(466,8855473083362115977238),(467,247613398214215838445227622410),(468,1139545411805708496),(469,1288079526508879883),(474,927828394320977935),(475,2515296122368783587787465577086982),(481,7785554023),(482,131951998918686),(483,8080606260471344087182),(484,98968060395688),(485,102264245985338),(487,277331515939638287204440408098),(492,203424281813093),(495,8560329705973458714759),(497,8892371099300566261929),(498,995409880751382726),(499,157233854013466),(500,413),(502,13873563895874768879689),(503,711652310115606558),(506,12618554814706701877270),(507,132506990542964),(510,8670956122272788218050),(512,15053052125886106181711),(513,9335038905077571535002),(514,71031291804385585078034547),(516,63228093358106),(518,1139531664017686696),(521,70730204065627244401082423),(522,12175328519691929477130),(525,9335110967619747274927),(530,981897982156300426),(531,1053955576194228362),(532,1053962173263995018),(533,1053962173398212746),(534,143617366974359995321851920390),(538,981886983817388059),(541,1085488470972596418),(544,111611974123661),(545,1085463728604979335),(546,119309226369078),(547,8633913992795529773191),(548,581891969423525057926897156174),(551,86445796998760756637286447),(553,995415928199569602),(554,1504246261309063182),(556,1504245711217672206),(557,68312389427989571186147442),(558,1139543212648112304),(559,8892371099300633370793),(561,936862535504150543),(570,108207716328605866317856798),(572,131953543487632),(574,94906506713487256041439262),(575,1085484072456282306),(576,86871954931728),(577,8670951612624236003466),(579,3547423),(584,491568),(586,130307833176253),(587,1085497268072161425),(592,1139543210634789052),(594,8634058125027579355278),(595,12470512453668838203410),(596,120410819158130),(597,369333656042594330),(598,120410684416114),(599,1085495067773780144),(601,810744701695393960),(602,21475860539),(603,2028471242300489109506482273075206),(605,13873626950668336824372),(607,842273747646120104),(609,8892393593657189851303),(612,62129319829521),(614,1135020366264647741),(615,85772175548444),(616,916146359718113004726369271838),(618,86871149625372),(619,7583793199),(620,65893357062023359596052636),(622,70730646661362233630933022),(623,5503500310),(624,32987429421078),(625,188022394601494),(626,65893098771575330949005467),(627,188022394503190),(628,98967590625448),(634,4868357715826667284900997350473759),(635,12215099446),(639,131953878859888),(640,3394610782210705539086),(641,702630269064978460),(644,9003029042994028437618),(653,4612203991214515150879),(654,132503030833198),(655,10551893420373029634070),(656,170436315242534),(658,1139543212312363181),(663,9335070435223637811314),(664,6936818041063652671602),(665,1139543211574403187),(669,121509458231453),(673,1139513521807401075),(674,76473450376141908490027165),(675,121510733349058),(676,8634112174262502154254),(677,132505044336782),(678,16174833742),(679,76473450479736245596995699),(680,68727195009084),(681,43433863667734),(684,1139540460714754163),(688,9298244509318174343337),(689,1085494515534741673),(690,76471716269595242729095282),(691,9298240006267967348906),(692,1859767),(693,15705333875),(696,16980336835),(699,8892285518812213018793),(700,70729023460508926341406892),(701,98967590600871),(707,68727195009053),(710,76473192157762470540755058),(711,72845455409661261185933454),(714,124807925784691),(719,139104597401805),(720,102265252167696),(722,1040428282691068039),(723,1504258905759932430),(724,15053047625036465766440),(728,596757829582484920745732735145),(729,508963937799495697),(730,111834936455230239596232720),(731,128108541313192),(732,131957033337000),(740,14020088508102268911645),(744,72844680538322124993282214),(750,563013179299782678),(752,58639802126322834567553158),(753,1085463728806281351),(755,1024059),(756,16443531378),(759,1085466478256726191),(760,1040445325121503367),(761,8670956116774357254286),(763,1819509228529115170),(766,1080994218401956012),(767,122105197404644304371384354),(783,1080966175620202557),(784,4612208486017445355549),(788,63779392602162),(790,1085497816217395398),(791,50031738740750),(792,311),(793,134705409843314),(794,134704335839346),(795,15235440754),(796,15235178610),(797,14161436786),(798,124808731189362),(799,1099002567986659442),(804,13651153627726985224245),(808,9335106458522696040562),(809,7158178969948368552070),(810,139104664068210),(811,134704470073458),(813,138554908549235),(814,626471413245788021328593789104),(817,1058470171138973835),(818,37783175096033157212422223),(819,1499250),(821,57180107776022),(822,26390359654414),(828,842266599142613106),(830,3691241486),(832,76473450479735146823565427),(833,8892321552007949729968),(835,50032745373715),(842,432),(844,1035941727305842822),(847,14315123789751604543522),(848,2312442301262406305528384630046738),(850,69519064483545852848431127),(851,15089887040847405711394),(852,2621617),(853,3449143),(854,131951999713310),(855,3514655),(856,3547451),(857,911196410293036462894704099358),(858,15235178663),(859,1139543212648005808),(860,925743),(861,8634062628076712738963),(862,3547417),(863,932341891634348167),(865,1139543212648169641),(866,3383583),(869,420),(870,15906570445),(873,68727195058267),(874,100059182383134),(876,3186983),(878,3186987),(881,8634112168222302503083),(883,80273610948709),(884,270242369075757070),(885,508950190682718225),(886,48),(887,24181431311148993462222862),(888,3547439),(889,100949253950924861789822993),(890,3186995),(892,175938840961259),(893,130307833077937),(894,8634058098081557733406),(895,9335137998013269033148),(896,76171182131329593450250374),(897,1053921485226065969),(898,3547447),(899,1085497268005109959),(901,927848736225615887),(903,932356185352691847),(904,711649014735487006),(909,15975668591229441138710),(910,62129386946608),(911,1035908187906162790),(912,1612350795918622790),(913,7158178972145177116786),(914,1080944184179867760),(915,702641815480746012),(916,1053922586415644778),(918,9335151511563212128460),(920,9298240006267967332527),(921,1058448728514699406),(922,1139531114261725298),(923,65893393987035604224016527),(924,134704335569011),(925,119860794843279),(927,247615513981974117185715519494),(930,129207314825421),(931,1058449279075737739),(932,1288072926217846801),(933,12322780866295170981919),(934,10552528522481978761247),(936,1135039612953878729),(937,2080555022),(938,119857035821072),(939,3514715),(940,579425459663898580503449682054),(941,15705358563),(942,86871619870750),(943,15436898419),(945,12765561280205473407007),(947,9335106470617928040655),(948,134704738500723),(949,139104060350578),(950,113259898937422),(952,986399379404505203),(953,78618302996522),(954,8892317050607546990786),(955,3481963),(956,62266837758503016538882063),(957,8389001245),(958,1139542662825287794),(959,1139540462862499955),(960,33067857343278268256500813882572209388418291269666),(961,8389550168),(964,109407312994335),(966,70729798241776068778418319),(969,1134993975368638494),(970,3449203),(971,3691397142),(973,916146359718113031114648567858),(975,1058448728514576526),(977,3691397145),(978,1139540462795399282),(979,1085497266461343889),(983,157239759593498),(985,1085463728873414798),(986,1288079524898267165),(988,416),(990,1058442130840871051),(991,13577366650333239574575),(992,428),(993,1396179110094872614),(995,517970588104065103),(996,424),(1001,9335115471219240435867),(1002,1139543212648145065),(1010,238047958712351),(1014,70730278001253119375802483),(1019,684627416971264024),(1020,563013180843286553),(1023,1288136708026777614),(1028,1080990368232030255),(1030,1080963973643624479),(1032,3691372575),(1036,8634058125577939419334),(1037,58639839069354977142194310),(1048,986399381619105906),(1051,21475319837),(1052,2080587798),(1055,9335137998015013806219),(1060,810742502202261534),(1064,129207314784371),(1066,138554572144699),(1069,819735405792378934),(1071,837749804301860922),(1073,481935743771099215),(1074,63779392733266),(1076,927821796849270862),(1078,981864992377716826),(1080,3959816221),(1085,8633923006042299809964),(1089,29058629680),(1092,139104395944109),(1093,63779258556504),(1094,70730241049186286936604787),(1095,1058448728716075162),(1096,12618090917005437296662),(1097,1135007165749575709),(1098,1288059732078313497),(1099,1058448728715944075),(1100,131953073455164),(1101,16107307055),(1102,10552519497145680912398),(1103,76473450479729096623521907),(1125,58639839069350577686233202),(1129,463901001410535438),(1137,702640715096104976),(1139,1134986278787244048),(1155,76473413581726354863652979),(1163,120410416455795),(1164,990912327095312498),(1166,3288653839),(1169,6936818044912748806259),(1174,626470505739608931382236455027),(1176,986391132329042035),(1179,196819561537571),(1180,43432789852177),(1182,1612416773058781282),(1183,170427993702431),(1184,62129319837744),(1186,2629919),(1187,7584145496),(1188,7637740263871517638790),(1189,103371644007129452095668246),(1190,103366643605651),(1191,3547457),(1192,3547184),(1194,3449209),(1195,3088705),(1196,12683960337),(1200,103371644061172647422713878),(1201,1657386792259280913),(1202,10552519497145680912406),(1205,385041),(1206,139104395829363),(1207,842273747041992818),(1209,76473192153256671823102067),(1210,8855504630003004965036),(1211,50031738740758),(1212,819742553087066140),(1213,12322933991431280402446),(1214,3481959),(1215,102264782659642),(1216,409870999954382877),(1217,14315123789751940145186),(1218,26391433527310),(1219,347),(1220,188021186420761),(1222,132505044304014),(1225,11142297321521979711530),(1226,96768432914478),(1227,1099006966033170546),(1228,70730204160208885702017159),(1229,21475762223),(1232,1441271737995706427),(1233,1288079525166702606),(1234,792726998207307791),(1236,1103481976277581939),(1237,113812742217870),(1238,175930249535536),(1239,8670902060383414247575),(1240,126457729998987),(1241,856725237389638850566653460506),(1246,1139543212648366288),(1247,7490080713748104462364),(1248,13893132430),(1250,1139543212648317130),(1251,100066162573335),(1254,3481935),(1255,3514703),(1257,132506386596049),(1258,707150362641645626),(1260,6899902032168378056819),(1263,1134987379708313724),(1265,986395533261389980),(1267,1540279456575709215),(1268,3481903),(1270,8486322025807343861928),(1273,129207314784410),(1274,7600896314770914394139),(1275,1139539913509396685),(1276,14765744323),(1277,3383607),(1278,7785349180),(1280,8597218666330316988586),(1281,9334894774494520754291),(1282,3449175),(1283,10552375365460568563734),(1284,9298244509318241714380),(1285,3383639),(1287,1288072926217814033),(1290,76473450479726898942648434),(1291,932332544376094859),(1293,990908480214335647),(1295,3416445),(1297,274752016553861145),(1298,932341340804694166),(1300,1035948324778795213),(1301,1139531664151781490),(1303,1139527816330846322),(1304,986391133402873998),(1305,842260551895662682),(1307,265738768374538254),(1308,842269348257251467),(1309,1085494517682487497),(1310,1062978718233223343),(1312,139102919475354),(1313,3383631),(1314,3416411),(1315,66195846811884692344004763),(1316,579425459663898567308504809606),(1317,1139539913106481325),(1319,126457260597382),(1320,581890458266250536891381235826),(1323,1058448728514551943),(1326,1035947768780996691),(1327,138550948626493),(1329,1035930179346415677),(1331,9335137998562622144688),(1332,1612350795918393382),(1334,1085496717980688557),(1335,8633787858466026315806),(1337,8671010148973494280327),(1338,1085497268004847784),(1342,63225878470678),(1343,3481969),(1345,385065),(1346,13960339651),(1347,6936818032266620067982),(1348,1040445877024571527),(1349,17044175241230),(1350,596758434119240261596547211430),(1351,76473450412170705508991157),(1352,846779546565034131),(1353,70729761325728686972256298),(1354,517973337956999210),(1355,68727262117948),(1356,70730646877534465519370282),(1358,69521277926230652866912298),(1360,1135037413930401964),(1361,102816753819802),(1362,7158178974346951868550),(1364,517946946456313882),(1365,8633918497494601515146),(1367,76473192009125538680750227),(1368,15089999657227509891106),(1369,9298244509318241820880),(1370,6862832853051513225232),(1371,2621629),(1373,321),(1374,1450044),(1376,7261682063565781206096727329161263),(1378,1666400589322010674),(1379,8633913992245169733770),(1380,32989308600346),(1381,1085497268005109960),(1382,104576695564619044209549341),(1384,990912328639144095),(1385,113262181187662),(1386,8486344547104082747565),(1387,1711436585595797564),(1389,13208332681418425950255),(1390,14905419600110645796898),(1391,129207784136843),(1392,129207784038539),(1393,1548336),(1394,1139543211641626831),(1395,1441220607818981405),(1396,206715770167384),(1397,1139543212648317098),(1398,1040427732599824519),(1400,1085497266461548689),(1401,1058448728581857422),(1405,4381495706021261461097490666356870),(1406,62569069307998211073687698),(1407,1139544862318485724),(1410,8634058125027579117706),(1416,139104060407989),(1418,103915594293390),(1420,96218677321870),(1421,8634112168221497196715),(1423,71032878246906568029356166),(1425,7157994304219489812526),(1426,12765709898993713274909),(1427,3416427),(1428,1135037413930401981),(1429,1085481323139809415),(1432,121509928026254),(1433,932341891634372743),(1435,1441238752647159838),(1437,14698438810),(1438,1135020363647705166),(1439,132505916866767),(1440,1139543211574493391),(1443,131953073455153),(1444,1139535512979595432),(1445,131951059410991),(1446,1558308699096301594),(1447,932336942758183047),(1448,13577366650333239574576),(1449,3449191),(1451,114363102093451),(1453,132506990542936),(1454,132503030800430),(1457,851282596235452572),(1461,486447589735653418),(1462,932356186829086879),(1463,132505044336838),(1464,837768498281513018),(1465,8855504637149830373548),(1468,995415378242396298),(1469,131952066560024),(1474,7158129427602614665262),(1475,93469629595694),(1477,108207716328605866317365278),(1480,13872987471409637630006),(1481,8486186851289478258712),(1484,139104597270716),(1486,6715263390866586460175),(1488,6973675491067398676618),(1490,8043600154838469697559),(1491,14315231909132372639788),(1492,981886983818403975),(1493,1139543212648267957),(1495,1053969871657287846),(1497,129205704024239),(1498,8043708259925788049435),(1499,21475860509),(1501,113813011087375),(1502,986391685037965471),(1504,13356005721448725102666),(1505,797232803033186448),(1506,132505110650929),(1510,134702725243050),(1512,986403780672577695),(1513,1058448727910498350),(1518,107212048482320),(1519,12323415951908559994894),(1520,1288055334031802385),(1521,1558308699163549722),(1522,6715317454403549782043),(1523,177),(1524,175937632559279),(1525,9298212975317508284491),(1527,102816485294234),(1528,189),(1530,157233854013454),(1531,130306826453197),(1534,4612203982414395187225),(1535,3514711),(1536,7158183480145401471146),(1537,13872987458213082177566),(1540,995415378242396315),(1547,1657439569421631592),(1549,114912857038895),(1550,1139531116543705242),(1551,1139544860908806301),(1552,21475860533),(1553,1040428282691272873),(1554,936862535235256395),(1557,139104060399804),(1559,21476384816),(1560,29059686448),(1562,132506990485703),(1564,1540287703315791951),(1565,103366643761299),(1566,132505044082827),(1568,925713),(1569,76473192009122789901680778),(1575,3691241498),(1577,1035947225267167434),(1578,936862532618076299),(1579,2080587790),(1584,1080990368231456839),(1585,43433863667738),(1586,1040445877025063113),(1587,1612345298024587305),(1588,63779392675890),(1591,1441281086395473966),(1593,9298244509318241714379),(1594,1288079525166899231),(1599,1630397080533745738),(1600,1666430276136091730),(1601,1040445326933483655),(1602,103371643899063401802514511),(1605,1085494517749383337),(1608,936862535436583047),(1611,68727194976316),(1612,6715326495141197897758),(1613,1049465718582927530),(1616,1058449279075868826),(1617,8892380109248801398926),(1618,1085463729074946190),(1619,1080950781651681310),(1621,119861331779730),(1622,8486322025257252274310),(1623,896312544523829383),(1625,120960977551507),(1626,8633913992795529773222),(1629,579425459663898571157869510815),(1630,936862535235526815),(1632,100066162515991),(1633,70730204160225930347012234),(1634,12322906976431257542670),(1635,13208386732862775025743),(1640,62129319903279),(1641,109413622153383),(1642,927827290380279867),(1643,2312442300355490579888528234397719),(1645,1288079523287638030),(1646,206724628619367),(1651,1139540460647653546),(1652,1135011021960085660),(1653,927841588460380186),(1654,1040445326933418126),(1658,1080994218401956011),(1660,113812541137055),(1662,1058470171944542378),(1663,32438747373585),(1665,1024029),(1666,11031603344631304355874),(1667,1396179110363324454),(1668,29922832695026112912244742),(1670,463901001410535466),(1671,986404327542382734),(1673,226515570262041),(1674,100065759912075),(1675,9298244509316563935374),(1677,72846267066411499455242374),(1681,102265117949968),(1682,128108541304966),(1684,9298244509318241452204),(1686,856725237389638863760793190426),(1687,986399381686542483),(1690,8043618185727237677083),(1691,101716571013289),(1693,7261672134656253607543457840980047),(1694,1139543212312354989),(1695,842269349196808334),(1697,128657693171867),(1699,8634062630277010899082),(1700,1548465),(1701,1693473316860231770),(1703,8634112154473641828406),(1704,9335151511563211866284),(1705,71032730812578761746538634),(1706,1058470170803527855),(1707,1630361895557537869),(1709,1135028616763613340),(1710,8634112156672665083962),(1713,792729753027223687),(1714,8892141388779454971934),(1717,1657386792527913008),(1719,1932087675817869326),(1722,1139544862318485692),(1723,14905446625006609326090),(1727,1058466322915647630),(1728,113813010899089),(1730,100065759404086),(1731,131957033410728),(1732,684627416971264089),(1733,76171219020333935337275560),(1737,96768768655499),(1738,1085482419764977679),(1739,128104850071694),(1740,8634058125027780444298),(1745,7600878300365559554063),(1747,8634067138824709456076),(1748,837756402579759239),(1749,13208386729564038815782),(1753,76171219020333934464827560),(1755,1135033563760001095),(1756,467997858884264306003884032134),(1758,579425459663898580501503492230),(1763,936862535235526801),(1764,1085481323139948679),(1765,58639654547857848767987850),(1766,932341339932188702),(1772,6789226075725204021383),(1773,824246153319178382),(1775,8043492070650799120522),(1777,7600770212331275804806),(1782,1062978719843836079),(1783,124806650757288),(1790,65893947393870761792094364),(1792,206715971575911),(1793,500184299868763656465291255862),(1794,8670843516337842946223),(1796,1540294300586418198),(1797,7158160953350030549130),(1802,66195846802871445708161179),(1803,1035941174596657182),(1804,1396179110363324438),(1805,8375664084311025746090),(1806,1139513522210095258),(1808,810742502202212376),(1809,175930249445405),(1812,927840490828922958),(1819,711654509138894875),(1822,100065758928919),(1825,1035926881885814886),(1827,12322888955435275378719),(1828,170427993604127),(1829,175929444237359),(1830,126458535731405),(1831,1288072927291629593),(1836,1085463728873529489),(1838,792729753027199111),(1839,1058470171944280203),(1846,1058466873409659027),(1851,1085496717511090311),(1852,1139539912234213546),(1853,1085496716705767594),(1854,132506721845393),(1855,1085496717511073962),(1863,9335137998015349260457),(1866,10884029392041627942946),(1869,14765654105),(1872,132506722099376),(1875,13651108587333000847410),(1882,9298001285247925452954),(1885,932356183070220359),(1886,21475172369),(1887,30239925461018),(1889,76170997447705630625464474),(1890,932341341542989959),(1893,12765709912188456787997),(1905,981884780364947479),(1908,981871590655615111),(1911,819734300642910255),(1913,1085481323140030609),(1915,6973711525362110013470),(1918,9298244509318241558704),(1922,108203104088588605979025455),(1923,13873032533796472127546),(1930,9298240005716868702286),(1933,9298140900131283918875),(1936,1058470170803527819),(1946,1504317181419708430),(1951,126454038577241),(1953,932352336927637648),(1957,842273747041992855),(1959,851206721006551054),(1960,58639839069354975732777094),(1963,581900129672843494267743715462),(1968,29058523153),(1970,226515570262104),(1973,72846414743955678869184710),(1974,1085468127255675049),(1975,76473450479738993235148974),(1977,5132029044302060292531397067882630),(1981,856725236946700783730016108570),(1982,109412029908202684592807978),(1983,1085481321395208337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577981 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81209fc6af0ffd 0x216c11989c100de 0x35438f81270cce 0x73409988d1019e) (w 0x199c09f87c0824f 0x234467c89c100de 0x2cea099c127039a 0x1c4409fc19b027a)) (q (w 0x33e40f3c7c10d5e 0x7e60e6812711a2 0x1ca40c18b6f11c9 0x21b431788bb1766) (w 0xeb411989df03f2 0x4cc67c8711075e 0x73446880d50e3e 0x13f464041f9824e))) (q (q (w 0x4f41c6821d06ba 0x1ca40cd87270abe 0x1abc3ca8bb319b6 0x18bc3e086cb1176) (w 0x33e4388823310da 0x234406a871f0266 0x79c0fc81cd024e 0x49c0e688d119f2)) (q (w 0xebc1d688d11776 0x6ec3934133839a 0x217c0aa8ac906d6 0x1ddc7be88e104a6) (w 0x49c0e682330f92 0x21b406a871f0266 0xfc439f84de83cf 0x3c41e88119086e)))) (q (q (q (w 0x22ec5d9872916d6 0x704119819702aa 0x1c7c09381cd0dce 0x4cc03f808501aa) (w 0x45c33388a68383 0x21b40e681c11072 0x73403c87dd03ce 0x26240bf41c18266)) (q (w 0x2ffc333885b07a2 0x1c7c09981cd0f82 0x7340e0884101aa 0x8e40d7872682ff) (w 0x3df4470825310be 0x21040bf87c90eee 0x1c7c09982330382 0x734093886d01aa))) (q (q (w 0x277c681872682ff 0x5fc1d8857103be 0xdb44ef41c1839a 0x278c09e85371592) (w 0x7340bf8b3b13f2 0x7060e0885f0466 0x1c9a0f1c1e31675 0x2cec09e815f046a)) (q (w 0x79e5e8885f0466 0x5fc1d783b10382 0xec40f3417f839a 0x66a0e0c1cd075e) (w 0x1abc09f41e7827a 0x704388817f0f82 0x35bc3e0413f839a 0x7e620581c187a2))))) (q (q (q (q (w 0x5fc09980d50e3e 0x49c0e68bb30e52 0x1c4206ac13f10da 0x217c3e086af1346) (w 0x217c11c8727035e 0x5fc09f886d01aa 0x49e00a80d58466 0xe6a045c04d0115)) (q (w 0x140a0bfc2e505fe 0x20ba106c5510a46 0xc92116c8330a06 0x166c38e422f83d2) (w 0x92e56380ce846b 0x2d2a130ca5f1551 0x33a132c2a50c36 0xa6c067427d9cb2))) (q (q (w 0xa6e7bf80ce852f 0x33a151c099019d 0x1cbc20a42c5858a 0x841ca419d833a) (w 0x14410e401f803e 0x9240674021809e 0xb4e69f80ce8493 0x1aca16bc733019d)) (q (w 0x6c5fa43058b36 0x1e7c067401b87ce 0x22ac5f288388613 0xfbc422431189ee) (w 0xddc27143139076 0xcde4aa86ab140a 0x212c42187c71089 0x466085811886e3)))) (q (q (q (w 0x33a1bbcca5019d 0x25145f443bb9aaa 0x37c392438f871e 0xebc06a85d481bf) (w 0xafc56a43f1802a 0x21342518664857f 0x1056537884510a6 0x242445c8c751199)) (q (w 0x22ac765881c883f 0x70c148443789ee 0x13dc40e4457838a 0x1216251862088f7) (w 0x2092249c3e71a59 0x76a1b9c8ab06e6 0x3a540fd449b857a 0x127e2f3885283f7))) (q (q (w 0xf2258c1530e7d 0x24e469144db94be 0x45c50344e3822e 0x1abc33488a309c6) (w 0x1be424944e38f82 0x1abc3348155089a 0x1ee43e08713148a 0x13da276c4e307d2)) (q (w 0x19a44bb84db022e 0x138e13f84e309da 0x2e92276c8371039 0x22ac034832f0372) (w 0x22fc34a894f0cd2 0x1b14507432f89c6 0x1be2271c7130fb2 0xd2a277c695129e)))))) (q (q (q (q (q (w 0x44c1b482170486 0x2aa4376834f1a0e 0x23d445489770c5e 0x23bc43388bd176a) (w 0x90e34a8705032a 0x11143c4896d1031 0x90c244876709d6 0x90e197866909de)) (q (w 0x25fa27ec7831199 0x31d440f85038372 0x107c21b8b2513ce 0x29143578bff0946) (w 0x90c33487b90f82 0x3af41b485fe8487 0x206220fc1eb0736 0x12347a143e587ca))) (q (q (w 0xb0c6454505950a 0x90e121827e8587 0x166c4d689570cdd 0x190c30d8617054a) (w 0x26b45e2866e8a0f 0x1eec3db894f12aa 0xdb428385d70cfe 0x344c40245078c86)) (q (w 0x24fc4fd84890372 0xb7c19788ed06e6 0x90c45f86691156 0xd2434f424384fe) (w 0x45c0dd8a06865f 0x1f0462086af0fb2 0x13b21b9c8a31192 0x25dc4a7811709ee)))) (q (q (q (w 0x90c33483730d2a 0x31043aa8ba486e7 0x1c1433488ab1c32 0xdcc45f89050d2a) (w 0x11a121c27f0486 0x1304201437389ee 0x1adc22e811f0cba 0xf3c33f44038a66)) (q (w 0x287c3898c210aa2 0x2dc21e7c6c70d8a 0x6845d582c71d1e 0x22ec2f58889092e) (w 0xd9c15b81fa8343 0x1ae41cd86ed06d2 0x13c14842c785be 0x2141a5445d83fa))) (q (q (w 0x1d4c15982b700fe 0x45c2ee434b8dda 0x143608b8336892f 0x1dfa294c6b91019) (w 0x154446645358bd6 0x1464296852b14be 0x20cc0a08aa88a6f 0x287c56b88cd1172)) (q (w 0x12bc152839d0e2a 0x14b429585ab14be 0x12be28c85470a4e 0x14343fc86c90e99) (w 0x136c0dc897f0ffa 0x684271453d919a 0x228c08b853d0df2 0x78c33484af117a))))) (q (q (q (q (w 0x1120d0c243032a 0x36a430c833901a6 0x2d8c0df83910422 0x132c24c85130316) (w 0x2eac348855b0982 0x17ac340853515fe 0x125c419404583c6 0xad41e7418b903a)) (q (w 0x1f5c0cd8a370562 0x156c321849906b2 0x2aa442c84451172 0x180c52f818b0282) (w 0x84608b80688317 0x1140c5833989ee 0x78c2dd84af0342 0x11633481950486))) (q (q (w 0x6f4014c97f0051 0x68617083748317 0x20e43a987970302 0x1bac3ec818b09b6) (w 0x232445181170a6e 0xdd627d885d117a 0xdd41b9c21106e5 0x9fc1218669008a)) (q (w 0xe4651d8774808b 0xf3e2a3845318c9 0x11a4229c06f0cd9 0x4f42448c83168e) (w 0x23c28a848b07c2 0x11420e83cf017e 0x1160ca824303c6 0x21f2047c2df127d)))) (q (q (q (w 0x136a05fc1c30516 0x78e121852d0a56 0x1fb42608bf11731 0x11412185331b4e) (w 0x22f20f1c4db03c6 0x1d4c41c885d0342 0x45c0c08a7d0f2e 0x13ec0f181a189ee)) (q (w 0xdd20f1c6690486 0xa2e12181e30cd2 0x209c1a5c1170695 0x33541b58047102e) (w 0x78c01e861f0516 0x90c27d81a10cd2 0x297c1cd40478cd2 0x11e023827e8343))) (q (q (w 0x78e121852b15ca 0x14ac464818b0795 0x19a41b981e30486 0x6fc20b820e8317) (w 0x6a0bcc05f02f2 0x1eac36487fd0d7a 0x19cc28681170372 0x325c3218a5f0702)) (q (w 0x13ac27d885d119a 0x1d442a38b3f088a 0x1534121818b008a 0x6e3348047089a) (w 0x45c19089fb1ec9 0x13ac222801b05be 0x15343a88547167e 0x113402282430912))))))) (q (q (q (q (q (q (w 0x6e334818b008e 0x19a40c584f709b5 0x232410088cc808f 0x8b452f817d118e) (w 0x78c28184fc83c7 0x1a4022818b0036 0x6e13f8047022e 0xeda022ca9d1531)) (q (w 0x7410e85bf0d0e 0x1d8c21c89770c5e 0x23f434f40478b7e 0x33a0a6c155029a) (w 0xb1c45841298252 0x1c4c490890b10ea 0x62e36586ab07d2 0x78e11d82690b81))) (q (q (w 0x66a11dc2170489 0x3f40a881eb00e2 0x1a7c15d80750206 0xad418c407583a6) (w 0x1d44b5831882a3 0x6e440986ed02a2 0x180c52f836706d2 0x1c4c442891b119a)) (q (w 0xf43e086af07d2 0x4ee107813a82a3 0x10ea121c4ef02a1 0x14cc2958c1d041e) (w 0x1e43a4889d027a 0x10d45f142698372 0x2cfc5a08519117e 0x22f4244833b041e)))) (q (q (q (w 0x6e40de87d904d2 0x22ec3e087570d5e 0x2a5402985be8517 0x130c6d585d70b46) (w 0x231c4608cb503d2 0x30f412f40538502 0xaec49c871b13ea 0x228c6338117112a)) (q (w 0x65440f837900a6 0x1f0435786950c06 0x217446086cb16a6 0x1bb413382a50ffa) (w 0xbf402942bb8502 0xbfc3cb40538af2 0x228c63381170706 0x34f415d818100a6))) (q (q (w 0x217446086cb16a6 0x99c1528d5d118a 0x6061b2828b0dda 0x2a5215dc195089d) (w 0x166c2eb82450506 0xaec1528ea10f4e 0x604067896b0fb2 0x1abc1b2828b0dda)) (q (w 0xf446288c70f82 0x6c3dc8b270486 0x209421a84088303 0x83c59f8b410a32) (w 0x9a441184890676 0x6e441081bd0f9a 0x1d42d1823a84d3 0x20ac40b88270fe2))))) (q (q (q (q (w 0x39f43f3423b905a 0x1d41e082b50b6e 0x21d446f880b0d06 0xa0415286031216) (w 0x1a0c1e08a8e8517 0x11a15ac5f50a82 0x2384436855f0816 0x4400a854d0ae2)) (q (w 0x130c2fa828b056a 0x15e42238cb503ba 0x23c11d854109ee 0x1abc1f487130c06) (w 0x1b2c35587c10eae 0x34f414086ed054a 0x11e3e086af04d2 0x23e2af823f0f01))) (q (q (w 0x20b44158817104e 0x1f443f1808e8477 0x8ec0dd87e90fce 0x11c06782ab0552) (w 0xdac1b383690dda 0x2c9c121860306ca 0xf40c0801b0f72 0x1004045404782a2)) (q (w 0x181c08180fd0602 0x259444e85190ffa 0x1a3c0de81bb0bae 0x1f64353868d1732) (w 0xadc32086470c8a 0x1bb47838c410566 0x1e843c283650742 0x23043e086af07d2)))) (q (q (q (w 0x11c464859d10ba 0x22e01e801b118a 0x20ac62081bb0fcd 0x13c44a3408f9242) (w 0x1d207ec61f0fe2 0x244c40785a31696 0x380433881bb10fa 0x3f42a0868f0c82)) (q (w 0xfa43d08713011e 0xdac1b287c10d5e 0x1d6376836906ce 0x1d40dc84cf0c3d) (w 0x175c60b407586d6 0x11c03a803c811f 0xc6203ac08b0036 0xf44978a5f1882))) (q (q (w 0x181a023c04700ea 0x156a03acd570bb6 0x1904275868b011e 0x255453f8e010cea) (w 0x16741cd87170e32 0x61421884548117 0x11ac45e85d700f2 0x187475086190fb2)) (q (w 0x13cc2cd82d90376 0x19c452f837f054a 0x1ff401e86ed0f06 0x1f044e787a10cee) (w 0xfa43898c210c86 0x6c462885d008e 0x3f60dc84da811f 0x12d40238677011e)))))) (q (q (q (q (q (w 0x23e02383e90e26 0x2322081ce9b0a0d 0x179c32188c50786 0x11e023801b011e) (w 0x2852047c2a1019d 0x6e401441518faa 0x3c6c21a80298a82 0x5340f7831e8303)) (q (w 0x99c1b383450226 0x21ac376839b00d2 0x1aac1f4871302aa 0x199c69a40698d96) (w 0x6040aa890100d2 0x22f2034c0470036 0x1ff461c81bd02f2 0x12a421d82e709d6))) (q (q (w 0xa4520852b093a 0x23140238b3b032a 0xa600d87c117fe 0xf41b28cdd1731) (w 0xfa43d080291192 0xa600d88cd118a 0x20720a6c47f08cd 0x11c33341558422)) (q (w 0x60419c81548303 0x1a409e80290282 0x1a9c3ce84ba8053 0x202c0de87e680d3) (w 0x5561fd8aca8283 0x26f2038c071083d 0x33a0aac5eb02aa 0x45c451418585c6)))) (q (q (q (w 0x1c40de87d683df 0xf9c08788ad10b2 0x1abc0cd801d138e 0x1c4c0f781950f82) (w 0x604014883907d2 0x1c604880ce8053 0x2463f381bb1055 0x2ee2448d170175)) (q (w 0x1c4c61083430bed 0x1440ce419587d2 0x1462d38459085e 0x9b4350419d822a) (w 0x1e5c355837f018e 0x45c0f7c6cb007a 0x217446080470052 0x604451801b118a))) (q (q (w 0x179c0c088a3189e 0x1dac21d40298052 0x224408a8108808f 0x1abc3e383d1029e) (w 0x1f043ab8bff139e 0x167c31989f68303 0xadc1cf42118e8a 0x1464e780508477)) (q (w 0x90e238846d0e7d 0x2bac12c826f0d6d 0x179c49542599ede 0x1cb45fb868a84cf) (w 0x189c3158641093a 0x1ff2136c55f04d3 0x32bc65640938126 0x2642c7426f88d2))))) (q (q (q (q (w 0xb540c74099891a 0x1d4c192808305c2 0x35da145c6cb0d56 0x234c027826303d6) (w 0x4340898197040a 0x23cc3b68ae884c7 0x441f842a191ee 0x8f402342bb8016)) (q (w 0x22a2023c52b0bd6 0x14b428842c789ea 0x5c4211877085ab 0x25fc0494171801a) (w 0x7fe0ff80ce8127 0x33a126c24d019d 0x81c067425384a6 0x29605280ce840f))) (q (q (w 0x33a105c20b019d 0xa0405640a18142 0x2a614080a8815b 0x97214ec29d019d) (w 0x944067425d8502 0x26e04d80ce84a3 0x33a04ac095019d 0x27c06742998532)) (q (w 0x29e05380ce813f 0x33a14ac295019d 0x80c067408d811a 0xb0616080ce8407) (w 0x33a15ec2bd019d 0x2db406742938526 0xb8e58a80ce85b3 0x33a180c7bd019d)))) (q (q (q (w 0x28f406743199632 0xd1664d80ce8673 0x33a1b9cca3019d 0x330c0674375995a) (w 0xede1408c428707 0x33a1e0ccf9019d 0x34f406743c39846 0xfee60080ce87e3)) (q (w 0x33a200cd65019d 0x354c067441f9a6e 0xbd617a80ce8847 0x33a110c221019d) (w 0x3604067442f8966 0x10d66c980ce8863 0x33a223cdcd019d 0x372c067444f944a))) (q (q (w 0x125e26180ce88ab 0x33a24ec7b3019d 0x376406744af9c06 0x12ee38780ce8967) (w 0x33a260ccbd019d 0x365c06744c39a36 0x138e52480ce899f 0x33a279ce5d019d)) (q (w 0x385406744f59c36 0x140e76280ce89fb 0x33a283cf6d019d 0xa047b9450d9036) (w 0x96614082588a23 0x33a28ac2811b71 0x3d5c067452d9cbe 0x14d651c80ce8a67)))))))) (q (q (q (q (q (q (q (w 0x33a29bc5e1019d 0xa0455545318a62 0x14fe2d280ce8a7b 0x33a2a6c2811785) (w 0xa0458d45559402 0x96e140825a8aeb 0x33a007c00f019d 0x3284067415b82b6)) (q (w 0x164644780ce8b1f 0x21ea2cbc281155d 0xfc06745a58502 0x18603080ce807f) (w 0x33a2d3cded019d 0x198c06743e387c6 0x170670280ce8b5b 0x33a2edc9ed019d))) (q (q (w 0xa0435d41898312 0x17862f180ce8bbb 0x33a2b1c563019d 0x106c06745e38be2) (w 0x179652380ce8837 0x33a2f6caf3019d 0x174406745798af2 0x17c64d780ce8ba3)) (q (w 0x33a2facb33019d 0xa0444c45f795fa 0x17be2f780ce8bf3 0x33a2fdcd63019d) (w 0x117c06744498892 0x52e0a580ce88bf 0x33a2ffc281113d 0x294406746019976)))) (q (q (q (w 0xbee17d80ce8c0b 0x33a303c731019d 0x1afc06746099d86 0x186652b80ce8c23) (w 0x33a2a1c543019d 0x29cc06743938726 0x188e5d980ce8c43 0x33a2b2c565019d)) (q (w 0x194c067419f833e 0xafe15f80ce8c5f 0x33a319c8cb019d 0x2bb4067425584aa) (w 0x19364a480ce8c8b 0x33a327ccb5019d 0x76c0674653963e 0xe9614083a483b7))) (q (q (w 0x33a221c443019d 0xe3c067402d805a 0xa061408504871f 0x33a04cc099019d) (w 0x14c06742c38586 0x14166e380ce80a7 0x33a137c26f019d 0x4409340cf8936)) (q (w 0xecc15d41278016 0x126e23986f28577 0x23a32ec4a10d05 0xd9c034465f854a) (w 0xf43d082b70566 0x1302034c3e90dda 0xdac26a415582aa 0x13bc15bc03d0d5a))))) (q (q (q (q (w 0x1986014883d093e 0x2324331c2b90b41 0xfa437687130df2 0x55624481548ccb) (w 0x1f32332c6650cc1 0x20bc15c867b836a 0x19843768837035e 0x1be41f487130cca)) (q (w 0x297a332c3e90e26 0x1984340c03d035e 0x13243ec46618cca 0x132646288c9117a) (w 0xc8c08581b10ff9 0xae404787d903d2 0x1a5438286ed054a 0x15cc2b686268363))) (q (q (w 0xae404a87d88ae7 0x1ff204ac6ed0362 0x184c25d41b18366 0x10746bf84c30b9e) (w 0xb1404c44bb814e 0x204c511839a8133 0x130e1f4871310a6 0x7ea331c6630dd9)) (q (w 0xda41b382170386 0x1c1401e86ed1a0e 0x1b2c3ca85730d2a 0x10743b841fb85be) (w 0x10741fe8390842f 0x6d42ff436990a2 0x5b422743918912 0x142c13689be82db)))) (q (q (q (w 0x2aa416c8a6306d6 0x193409e815f0072 0xc9407d816d089e 0x13ec02f824b03d2) (w 0x1b2c3ca86950e0a 0x29c22682df0cc2 0x113c01b875884db 0x8cc252834f027a)) (q (w 0xc74053826d0c02 0xd9c024426d8cc2 0x70c0fb80c50566 0x341c70c86ed007a) (w 0xb7c2b986950e0a 0x1c4c11d86cb0f2a 0x9820e1c02f07d2 0x8ba130c13d02be))) (q (q (w 0x17c227824b01f6 0x20f2117c661014e 0xace46486630052 0x9b433080291099) (w 0xc962af81fa85b3 0xd2c47a42d985b2 0xb7c2b98325109a 0x19840e486cb0f2a)) (q (w 0x3be07789208697 0x6bc19288371059 0x9a416c80ef0696 0x1e541f487130a56) (w 0xacc16f86610d96 0xb662f384c284d3 0xb62192c0290f25 0x3f6159826901fa)))))) (q (q (q (q (q (w 0x1c1407e8261045d 0x9a415982df0d2a 0x9861928626845f 0x10649280410fcd) (w 0x1ee459381c311f5 0x1b2c3ca855f0c56 0x99c02085e705be 0x9a411780fd036a)) (q (w 0x9a442a82b30cc2 0x6ec23e40418566 0x9b401486ad108a 0xb7c02086950d62) (w 0x157c13040fd8566 0x99c365879503f6 0xacc33080fd05be 0x1c0a07ec0fd0d02))) (q (q (w 0x1c4c1cf84130376 0x1e6a0e1c66107d2 0xc740c58ea7059a 0x1984365879516a6) (w 0xacc07e81c305be 0x7dc07140418082 0xe6c18f802f1c32 0x23dc07781e318ce)) (q (w 0x10449089270dda 0x1a5438283e90e26 0x1ee459386cb16a6 0x3f415982df0cc2) (w 0x2b042ce88c8805f 0x1b2c5a9831d118a 0x341a020c02f0cc2 0xc74020818b03e6)))) (q (q (q (w 0xbe01786950e0a 0xbc00d80951079 0x15f40fd40419192 0x1f2a020c02f0082) (w 0x6c1e2409592c6 0x2fa00dc041005e 0xe84020402f838a 0x1ae4075882e817f)) (q (w 0x6c020803d06d6 0x1674034401b817e 0x13fc5318827102e 0x1c4c01e8837035e) (w 0xa415b827f07d2 0x6e00d86770566 0x6c0148681093d 0x6cc049401b8566))) (q (q (w 0x193a020c029107a 0xc7c37681e9054a 0x1a5438282270cc2 0x10600d804105be) (w 0x13040a686fb0f49 0xc645c3860119a6 0x29c1e086e3132a 0x9fc1138661063a)) (q (w 0x28bc34140698036 0xa9425088150a82 0xf4376836506d6 0x104014883d1082) (w 0x26240d8401b8036 0x2ffc46288bd07a2 0x6c13f80690f82 0x26243f840938082))))) (q (q (q (q (w 0x2b4c53181b307a2 0x1c4c0d7839b106e 0x1a43e08bff07d2 0x24c020801b04fe) (w 0x20dc26a87ce8037 0x20f41f48713067a 0x1684020c01b0052 0x20dc0d7867a80d3)) (q (w 0x1c4c4b5804100d2 0x68200dc01b07d2 0x1c4c014883d035e 0x335a020c01b07d2) (w 0xc7c191837b0552 0xfa4389839b0dda 0x127a034c6950e0a 0x106020801b0052))) (q (q (w 0x6e020801b0d01 0x20ea020cab10b51 0x24e014801b0cd2 0x1f043ab83471699) (w 0x1ee459386cb0f2a 0x5b459140bf8946 0xf04053805f08aa 0x6c27b80b481c7)) (q (w 0x6e43ae8674816b 0x10744228b4d1c6e 0x20f40168699080e 0x1d5c425884f0b3a) (w 0xa41f487a10f82 0xa8c35640eb816a 0x199c01480eb01fb 0xf2c46440eb816a)))) (q (q (q (w 0x101c5a689a082db 0x1f044a787570d32 0x6bc01680e30d2a 0x6d40b6844f027a) (w 0x2d407580a70be2 0x1b52075c0b50cce 0x4a20b6c01b0052 0xf3407e824b00be)) (q (w 0x2d4c6d5858303d2 0x213c365859d0abe 0x3ac014884d1096 0x4a61988b8681fb) (w 0x138c4d88063089e 0x29c0c280e30d32 0x3ae075816d01fa 0x199a07ecdbd1609))) (q (q (w 0x5b2075c16d01d6 0xe4a075c0eb0cd2 0x146454b418b8912 0x214c192836d0206) (w 0x20f442084890316 0x1c1a0c5c0eb0052 0x119c20385bf0bae 0x5e20d0c4890a96)) (q (w 0x3465a0852b01a2 0x34416586a91d41 0x1ac12f85071092 0x122442083f10676) (w 0x27c15183e90e26 0x1ee459381a1088e 0x62c426884b0abe 0x27e01480eb02da))))))) (q (q (q (q (q (q (w 0xdb42a885190205 0x20f4244809f10a6 0x55404fc0eb0052 0x4a462a40d181d6) (w 0x152c19d8429187a 0x3440c280e30912 0x27c053816d01d6 0x38e25d80ea81a3)) (q (w 0x152c26084190319 0x113c0718489005a 0x1d7c0b680eb0be2 0x2ec068809f014e) (w 0x27c05380eb01a2 0x5b4334816d0cce 0x34635c88b4813f 0x27c071c0290789))) (q (q (w 0x27c0da889a81d7 0x25ac24040eb81d6 0x6f43e741038052 0x40c41b88148253) (w 0xfa4389883d013e 0x25ac3eb41038052 0x13b400d81ad02ab 0xfa4389801b1146)) (q (w 0x2ad20b6c103013e 0xe44340417992d6 0x40c0b680eb0cce 0x35743334185813e) (w 0x3ac463816d0342 0x2c9c014844d02f2 0x5e604f81850f72 0x9cc1fa80fb18a9)))) (q (q (q (w 0xf340398b3f1682 0x152c23386670366 0x2ffc07584890176 0x40c0b681850f82) (w 0x20dc4b587cc830b 0x25c0d783e90e26 0x27c0818179030a 0x6bc73b8ba8812f)) (q (w 0x25c0b6812501c2 0x3aa04fc0eb0206 0x1da41d441798912 0xd943478a8f030b) (w 0x4dc5658d430736 0x3724005866702f2 0x3ac081812501c2 0x27c1f48713012e))) (q (q (w 0x28c04f80bb02da 0x25e04b80eb0206 0x25c04fc6690169 0x37e02f80de812f) (w 0x3bba075cc7308c9 0x25d46594103836a 0x70412684070b9e 0x7a4152891d053a)) (q (w 0x1c445c588510dda 0x210c3af802d0a5a 0x1f244be80291096 0x213209bc097016a) (w 0x212c4218137198e 0x1f244be8029109e 0x6f43ae4137812e 0x258c3e7813706e2))))) (q (q (q (q (w 0xfa43c288430b3a 0xa442780971096 0x5b604b84c8826f 0x2520bcc2e71005) (w 0x6cc0bc859d05ce 0x20dc11640958a56 0x202a0bcc3e90e26 0x14ac0d9809505ce)) (q (w 0xfa43c281af02f2 0x6d404b813702da 0xe8c3ec4095826e 0x5b604b88bd118a) (w 0x42418080bd002d 0x1f1c534802303d2 0x1f7c3f083d11122 0x273401686ed0572))) (q (q (w 0x24dc3e0875717fe 0x2f63e4897d0b3a 0x11dc20883d7015d 0x2fc390807504d6) (w 0xc0c6b584910c1a 0x23b415c8ebd0abe 0x25c00d87df11ea 0x253c3bb8a7f0f72)) (q (w 0x25f42ce89370d2a 0x331c07440758f92 0x25c2ce80bd00ea 0x6d43e4897d14fe) (w 0x1d462087e680eb 0x1f2453f81b502da 0x23b43b6894a80eb 0xf4479f8960815f)))) (q (q (q (w 0x1d2057c3f5015e 0x254365879507b2 0x1c9203ac137016a 0x2560a28171005a) (w 0x10d404780a10e49 0xe540f48be7028a 0x2d46308095124e 0x1d44908097026e)) (q (w 0x1f1c2788b7a812b 0x23dc4908095120a 0x1d604b813700ea 0x25c3ef8cd502b1) (w 0x1d433380b4812b 0x6d405ec0e300eb 0x38e0d7861e817f 0xa3a074c5810b65))) (q (q (w 0x258c03d897b0b02 0x25c45e88c50fb2 0xa3c0748a628213 0x1f3404a807b12f6) (w 0x2f4084836b035e 0x27342fc8b4b14fe 0x1d405f87c913d2 0x1d405f85f901c6)) (q (w 0x6bc4104075817a 0x1d604f8074812b 0x125a04fc15f05a9 0x1adc3278579056a) (w 0xa941b288530a4a 0x1c4c376803d096a 0x6c41d807507d2 0x1f3a05ec029107a)))))) (q (q (q (q (q (w 0x2f401480bf92d6 0x20f2049c0930376 0x24c40a802902fa 0x33fc41640938052) (w 0x33fc41140bd8fd2 0x20dc3e640e38fbe 0x2f411f80e30322 0x1a5437883e90e26)) (q (w 0x6d404940bd812e 0x3a60d7809281c7 0xb9c3fe88370fe1 0x24c0d981af0a56) (w 0x6bc26d83e90e26 0x3b426d41098126 0x424074875f012e 0x6cc049413780ea))) (q (q (w 0xa9415880528127 0x1f644628d5d0dda 0x1f243bb897d00ea 0x57e04b8ad280a7) (w 0x1fc441284f10f8d 0x1c4c01e883714c6 0xfc4029815f07d2 0x1d40718093026e)) (q (w 0x136c08480b501d2 0x14e05a866901d2 0x239c3e684850fdd 0x124415587d90fc2) (w 0x1ec0fc409394be 0x1f6445f88c5118e 0x96405e8097117a 0x1d43af80e90126)))) (q (q (q (w 0x19a4084805301c6 0x36dc1ca4053816a 0x199a03dc9251256 0x3cd2029c0b500a6) (w 0x2734152861d134a 0x27c41087c910e2 0x22ec09383af0762 0x25c46888df00ea)) (q (w 0x24e02980291082 0x199c3e381b31b11 0x5404b88d111be 0x2f7404988d50022) (w 0x2c014884104fa 0x6c45385070b6e 0x14c03a83b9024e 0x24e0da80ac80eb))) (q (q (w 0xec404f817d1041 0xa442088bb075e 0x8e404a409780a6 0x235433088e1047e) (w 0x210445d8075012e 0x229c33480530052 0xd0400dc01b00a6 0x27640f387108053)) (q (w 0x1c4c63740538036 0x74203ac01b07d2 0x9bc41883bb014a 0x6c12982fb083a) (w 0x22d41c7884e812b 0x199c04a40978036 0x6c20e83bb0ebe 0x27e4d48d50812b))))) (q (q (q (q (w 0x6a05ac18310a5 0xbac00d40bd85d2 0x3a6176801a81c7 0x6a084c3870035) (w 0x93c00d4127870a 0x57e12b801a826f 0x6a0b6c2530035 0x5dc00d41798e46)) (q (w 0x5d60ba801a82ef 0x6a0b4c1690035 0x5bc00d417382e6 0x5f61ab801a82df) (w 0x6a0c5c3530035 0x57400d416582ca 0x5ae0b5801a82bb 0x6a0b0c1610035))) (q (q (w 0xd7c00d418d86b6 0x6b61b0801a8323 0x6a0d8c35d0035 0xd8c00d41c3871a) (w 0x7de014824683c7 0x6a0fcc02905c9 0x92400d41fb85e6 0x8e6128801a845f)) (q (w 0x6a11fc2f10035 0xd5400d424786a2 0x92e01489d48493 0x6a126ca330035) (w 0x2a8c00d424f8f1a 0x94e5e6801a84a3 0x6a12bca4b0035 0x28c400d42598672)))) (q (q (q (w 0x986297801a84bf 0x6a133c6790035 0xedc00d42699876 0x9b6548801a84d7) (w 0x6a137c3fb0035 0xbd400d42738846 0xace5e9801a8563 0x6a15ac2d30035)) (q (w 0x12fc00d42b7860e 0x61e0c3801a8573 0x6a073c0e70035 0x253400d42cb895e) (w 0xb566fe801a85a7 0x12a16ccd2f0035 0x387400d404b8052 0xb9627a801a85bf))) (q (q (w 0x6a174c4fd0035 0x3bdc00d42eb9232 0xbc6498801a85db 0x6a179c50d0035) (w 0x145400d42f58a22 0xc1e299801a8603 0x6a192c5350035 0x14dc00d43319ea2)) (q (w 0xd06298801a8673 0x6a1a3ceb50035 0x3c8400d434b8a7a 0xd464b7801a869f) (w 0x6a1a9c4d90035 0x56c00d43559246 0xd5e2c7801a82b7 0x6a1adc8970035))))))))) (q (q (q (q (q (q (q (q (w 0x2b4400d435d8b22 0xd867a5801a86bf 0x6a1b1c5970035 0x169400d436799ce) (w 0x9c6138801a86d7 0x6a030c0610035 0x170400d436d8b4e 0x6260c4801a86e3)) (q (w 0x6a16bc2d70035 0x31bc00d437b8bba 0xe1e202801a870b 0x6a1c6c41b0035) (w 0x2f4400d438f8e8e 0xe7e5a4801a8727 0x6a1d0c5e50035 0x174400d43a38bda))) (q (q (w 0xf06543801a876f 0x6a1e5c9d90035 0x29b400d43bb8776 0xfc65de801a87af) (w 0x6a1fdc45b0035 0x9d400d43fd9406 0x101639b801a84eb 0x6a208c4490035)) (q (w 0x181400d4413983e 0xbee17d801a8833 0x6a20dc0290859 0x182400d44238c0e) (w 0xe2e1c5801a885b 0x6a00cc0190035 0x150c00d44358c32 0x1126310801a888f)))) (q (q (q (w 0x6a22acbef0035 0x159400d445b8c46 0x11f6317801a88ef 0x6a15fc2bf0035) (w 0x77c00d44818c66 0x68e0d1801a83bf 0x6a242caa50035 0xc2400d44978ca6)) (q (w 0x127e41f801a8613 0x59a00dc3890035 0xa40bf41678052 0x7be01481ee82ff) (w 0x1a82131c02904c5 0xa403443898052 0x1a618c800e8053 0x56645a81590fad))) (q (q (w 0x30c0628d4f0c55 0xad403444a1821a 0xfea257c455056b 0xfee23e8179095a) (w 0x24bc1f3811703dd 0x22d443e89131242 0x17ea0f7c695090e 0x2adc0c844ad8582)) (q (w 0x12ee1f48713096b 0x223225fcbf10361 0xcd419944c38472 0x13265ae85f4866b) (w 0x353c45c86430c49 0x13660ee839689ab 0x11fc5958a29023d 0x195c31f44db814a))))) (q (q (q (q (w 0x132426d80090952 0xd9455e83a08993 0x10021d0c18d03c6 0x1006152806908a6) (w 0xba2229cd4905d1 0x340c40a44db97ce 0x2fc417944ed90a6 0xcca27ac01905e7)) (q (w 0xdbe6d9836f03fe 0x6c227ec3650319 0x38c48344ff956e 0x2944cc86108a1b) (w 0x22c40c188b88a23 0x14961b281908a2b 0x78c0e780a50569 0x22d215ac26708aa))) (q (q (w 0x632297c84f07ce 0x2b7c139453197e2 0xe164a783848a67 0xb3647682cd1209) (w 0x5663a9811702b1 0x20e43ab8b4d1dc5 0x1a1c0b345358f82 0x14de78a8a9882cf)) (q (w 0x37bc034873b0d85 0x2bac2f5818906ce 0x30241ae453d82da 0x6243af863900aa) (w 0x6260b68aeb0bd6 0x28bc0528b2b0a89 0x6c223bc1c308ee 0x157c0b3454385a2)))) (q (q (q (w 0x1ddc492892b17d6 0x1a5424383ab0f92 0x5940b081d882cf 0x3ac49e84668a8b) (w 0x106405083088a97 0x2f9c288456584aa 0x49405081a88af3 0xe0c01b80fc8b03)) (q (w 0x29c17d844f0612 0x694648811e8707 0x149c2548512889f 0x3934052844e8b1f) (w 0x25415a875b07f6 0x14b215ac58f00be 0x77a073c0e70c6e 0x17bc21684230c7a))) (q (q (w 0x1064018829d04ee 0xd5c22a873501ce 0xc60b6830906ba 0x1e5a073c23907f5) (w 0xd5e27b81b9138e 0x78a0acc1590d59 0xc43ad80e70c76 0x17425743fb823a)) (q (w 0x73c1fd85170833 0x1d6c073826703c6 0x12fa073c11d0062 0x39c0028d470c76) (w 0x39e08e82b50062 0x241a133c5551d41 0x2d442643fb848e 0x60c48140b59096)))))) (q (q (q (q (q (w 0x1bb20c1c9011212 0x894047442d8cbe 0x2412112cd291b66 0x3df442241838306) (w 0x14b6425884d1086 0xc4a281c9990a05 0x3f44e3806f0ea6 0xc4e11c816d0a22)) (q (w 0x562165c2cb1525 0x3f40de836500de 0x39c28883130902 0xc4e08e816d0472) (w 0x48421f8c310d21 0x366407e8465089e 0x1a5418982a5052a 0x19443be823901ce))) (q (q (w 0x1202189c11d02da 0x3a416f443f97e2 0x3b8c27b82c68a23 0x12b4037875317ea) (w 0xc4c3e086af09e6 0x13a4073816d087e 0xb1e117811d0a22 0x1ab442181bd1931)) (q (w 0x2f9c163443f9096 0x562163c313087e 0x3f4189c06f0546 0x8e408e848106ca) (w 0x22e2279c0e702da 0x155627b881d1c46 0x39c11c857909e5 0x7a404744f382da)))) (q (q (q (w 0x16465fa87e500de 0xb2e45582cb1171 0x1a543e086af0b21 0x8cc08e81ef0596) (w 0x39c279842b058e 0x2daa0f7c23902da 0x214c421884505de 0x2f9c0f742cb909a)) (q (w 0x39c16384f30596 0xd620f7c16d0466 0xc4466d89c7037a 0x164445584f7103a) (w 0x2d743e086950d5e 0x32640598128858f 0x213442188451c2e 0x2d742d882c71096))) (q (q (w 0x5b4073851109d2 0x2ce08e81ef045e 0x2fd4771814308f5 0x1f0435787530336) (w 0x210c37e81c08253 0x16c403781291096 0xd02094cdb3044a 0x4a41528b5d15c6)) (q (w 0x5b411781ef0166 0x22a2059c11d01ce 0x22cc40e88b9159a 0x12ea073c8ab09ee) (w 0x145445a40b38166 0x2d442741ef9166 0xb1e0cd86ac816b 0x22cc45c82011169))))) (q (q (q (q (w 0xbec28183748403 0x8a4111829c8623 0x8a623c83968447 0x14ac7268cf50d21) (w 0x13dc77480fc86eb 0x4f40cd83e700de 0x14bc601842b85f6 0x4f46a8864106ea)) (q (w 0x1f043578249045e 0x15521bac3e90f42 0x17d435682a507ce 0x195c2ad84e90916) (w 0x149c254863f098a 0x393423e80a5089e 0x8bc3ad813d02ea 0x1a544a787c10d5e))) (q (q (w 0x47403a837502fa 0x1abc215444f8166 0x10c4356442b8f82 0x214c17785c3080e) (w 0xdd4227842b109a 0x2cc11987c90eee 0x132423e42ef80ea 0xdd60be822f02ea)) (q (w 0x293c15883a91869 0x6fc774817b041e 0xac624484770676 0xac405d82950251) (w 0x26424483751ed6 0x2cc117824905de 0x1d43ad82fb023a 0xfe428281be8253)))) (q (q (q (w 0x14ac08f858d041e 0x1552158c77d0ca2 0x1ab434a8c4f129e 0x17dc05280391356) (w 0xac4571818d02f2 0x5d41748e4d054a 0x474059813d02d2 0xe603a812905f6)) (q (w 0x1bc15186af058d 0x4f401c83110f82 0xe609480750166 0x142406d8cab167d) (w 0x3a412983a1132e 0xe415f82670802 0x4f403a875b0252 0x20e201cc11d0166))) (q (q (w 0x138203acceb1982 0x156c10780db938e 0x220c3c7860b08d6 0x63406c8b988253) (w 0x1e3c6b5884a81b3 0x3641b288830252 0x84404b80550bae 0xa9408e813d0a56)) (q (w 0x156059816d05d2 0xe5c23c81bd01b5 0xf2206cc36504ee 0xd62067c0cf0582) (w 0x1552094c19b07ce 0x1b1438981799d7e 0xb4407480cf0252 0xa940b680d9031a))))))) (q (q (q (q (q (q (w 0x214c2ce8398819f 0x25c067884b08ea 0xa9402a84230aba 0x2cc09e816905d2) (w 0x15601c816d023a 0x1a2406d808b1095 0x2ac21281bd04b2 0xe7c77482d700b2)) (q (w 0x6342cf83650386 0x4f404b86390bd2 0x154299816d023a 0x136202ac0390166) (w 0xdc45c285db02c2 0x2f9c04bc16d03b6 0x6fa02ac0b300aa 0x142c309855b041e))) (q (q (w 0x39fc0b485d506da 0x33e0b682e9058a 0xae013802b0565 0x20ec70b89890fe5) (w 0x4ec3a789c709c2 0xc541b2802b1106 0x7446f7818d086a 0x2d7406782e50c72)) (q (w 0x5d41748e7f054a 0xe4059813d02ee 0x47402a82bf02da 0x3ba46f18496819f) (w 0xb145ae8def024e 0x62431c8097031a 0x15415f80cf0a66 0xe408e80b302da)))) (q (q (q (w 0x1904601884e80ab 0xfa43d08b9900ea 0x4a46608198812f 0x36659b8852819f) (w 0x1abc4a78097019e 0x4f412487c10d2a 0x25e05981690072 0x1a4431a8bf71b4d)) (q (w 0x5dc0b48ba11732 0x22c42740cf8a56 0x63403a83651096 0x22e09e852b019e) (w 0xe4067c13d00e9 0x25c04584ed0166 0x47401c805502d2 0x98432e408b8166))) (q (q (w 0x253c06c8be70a56 0x4f4124869500ea 0xe402a875b02d2 0x25e04580b3023a) (w 0xe8417480e90bdd 0x474059808b012e 0x10fc19d820e8117 0x3dec28c8c990ab6)) (q (w 0x3c423587c10eae 0x213442288431096 0x4f401c808b00ea 0x79204bc0550166) (w 0x326404b88530172 0x212c4268843108a 0xe402a808b00ea 0x210a01cc0b3027a))))) (q (q (q (q (w 0x150a02ac84b082a 0x34ec434408b86ca 0x42c10d40978e52 0xdf45c880b386fa) (w 0x1fda06dc3e90f42 0x42c12f83250142 0x2adc1f8418981f6 0x1c140c4832105a2)) (q (w 0xfc0a48695129e 0x47401882b50366 0x632018c03902e6 0x95c17184230d6a) (w 0x13045988489059e 0x104415982d70746 0x6d4053844d02da 0xe0c0b5864d0af2))) (q (q (w 0x29e018803905f6 0xacc35a8ae30319 0x7445c280a1054a 0x9542b2827302d6) (w 0xc408e803902da 0x2e4445a4031814e 0xc8416884fe8293 0x1e840d980db0292)) (q (w 0x1a541f4894f0e0a 0x178206dc039036a 0x2fc424083410142 0x36e01c811d01b6) (w 0x1c7a0c4c1b30071 0x4663fb8d890232 0x7a4047c6a9011d 0x1c144a780b30646)))) (q (q (q (w 0xfa43d081490d2a 0xa8408c80a1036a 0xfa43d081890292 0x36c0b5816f014e) (w 0x46443440b38072 0x1954284868e8233 0x3a437682a5044a 0x46405085e10012)) (q (w 0x5bc3ad803d06ca 0x62401f82bf02d6 0x29c01880db0166 0xf2018c039023a) (w 0x102c10c4039899a 0x209201fc409169a 0xe401f8909176e 0x1a544a787c10eae))) (q (q (w 0x7fc20f83328073 0x70c0848ddf06a6 0x2bea01fc16d031a 0x156c06682b71ab6) (w 0x6f46ef817b06a6 0x29e24481b9041e 0x92c17681311c41 0xa6c0df813d024e)) (q (w 0xfc2118507014e 0x1214183818d04f6 0x1d7c1b681110b5a 0xc401680950cce) (w 0x1d7c570403f82da 0xc241ae8351090a 0x2560b68031005a 0x1c443bc82a50cd9)))))) (q (q (q (q (q (w 0xb40ba817705d2 0x4f401f816d0062 0x15a429940b3812a 0x25401f80310166) (w 0x25627a8030807f 0x3f469282950c39 0x3dac01880190472 0xae40f140b38912)) (q (w 0x466179803081b7 0x464003888d0ccd 0xfc04a80310472 0x1dc420c888c8233) (w 0x4641a881e3047e 0x466018803f012a 0x12fc05e83fb03f5 0x4c6117803f0062))) (q (q (w 0x52603c84730a91 0x16d20c4c2070395 0xb4415c8485095a 0x1b2c3ca8149097e) (w 0x4c433380550a6e 0x254119822f0472 0x4640188061007e 0x1244152829c8263)) (q (w 0x78c1b282b903fe 0xc409882750322 0x61c106807a8333 0xd941a881e903fe) (w 0xaf415c407b8322 0x23424241878582 0x61c03d829700e2 0xb443cd81490b6a)))) (q (q (q (w 0x66402a82cd03c6 0x1f24365897d0f2a 0x25408c813106a2 0x1ee0188061007e) (w 0x612046c27501b5 0x14e4118868f0c1e 0x299c2bb85e1004e 0xae42428327065a)) (q (w 0x12fc05e85ef048e 0xc403d866712da 0xcca013c239045e 0xa4c5ae800f04a2) (w 0x35c11f836f052a 0xc43338d47111a 0x36ca007c239045e 0x35e11781ff0526))) (q (q (w 0x21e448f81811205 0x11ac30d85d7008a 0x894037879b0a92 0xb4405e85ef0ae6) (w 0x9c007852d097e 0x1f243bb8233045e 0x1ec33386cb0f2a 0x3e01f80950062)) (q (w 0xd9424882a51b15 0x3c283808d0322 0x3e018807b007e 0xfc0188b731855) (w 0x9e0078249045e 0x34c07e82990669 0xfc018801908fa 0x9240be8239045e))))) (q (q (q (q (w 0x222a03dc027001e 0x114366891f09d6 0x20e2022c5d70bfa 0x1f04357819b003a) (w 0x1140d58690803b 0x1f244be807b059a 0xc40308233027a 0x8bc01f8d510c82)) (q (w 0x199c013800f0492 0x1bc04740278062 0x11f410380458336 0x2d4007813d02ea) (w 0x1f043578233004e 0xfc0188695129e 0x643d780fc80f7 0x3c09e803f0062))) (q (q (w 0xe04106408d8472 0x81c0474095845a 0x59c04a816108fa 0x14dc0cd801d00de) (w 0x253c03d8183011a 0x2d43e086950d5e 0x1840078233027a 0x199c013803f0062)) (q (w 0x646d3401d8062 0x14ac5cc847d0e72 0x92401f803102ea 0x1a143414027801e) (w 0x299c066831b0cb2 0xa4c194857b08fa 0x1bc04781ff040e 0x253c3bb852d0336)))) (q (q (q (w 0x1f0434a87c90d5e 0xfc4b680270166 0x5f41178233027a 0x3c00e86670492) (w 0x1abc02240278062 0x11634a894f0f82 0x5a434a894f01b2 0x9c06b800f027a)) (q (w 0x1ee018803f003a 0x1ec059804500a9 0x74333802701ae 0x3c09e8031007e) (w 0x74229818c803b 0x62c4834027801e 0x9d40138045817a 0x1ee018803f001e))) (q (q (w 0x1a420f81a70665 0x70c03d84e503fe 0x1abc022818d0212 0xfc00e800f0f82) (w 0xc4333803104ea 0xa8c0cd8ca6808b 0x1244152899500de 0x4f427e87c10d5e)) (q (w 0x265203dc01d001e 0xa9402a819b00de 0x13f43e086af0922 0x1ec00e800f027a) (w 0x9e01f8045004e 0x1abc0cd806f170d 0x1e4c26e40558f82 0x4f4196805480f7)))))))) (q (q (q (q (q (q (w 0xb4403d800f003a 0xc401f8045004e 0x14c2013c0310cce 0x17bc5c2403f803a) (w 0x9c01f80bd047e 0x3e0078031003a 0x160423e8bf104d9 0x78c00ec00f0062)) (q (w 0xa942928490804f 0xc9404d832b052e 0x160400e8027090a 0x10b200ec00f0062) (w 0x5ac0c4847d0142 0xc4007801d02de 0xb43268532804f 0xb60b5816f02e6))) (q (q (w 0x5bc0b9801909c5 0x884187833e807f 0x28425982710366 0x5bc04b4045824a) (w 0x2845c3407b82d6 0x1f244be803f00f6 0x199c030875f005a 0x5bc0b58189004e)) (q (w 0x1860078031003a 0xedc022830d0499 0xfc3e08757004e 0x5bc0b5802d0312) (w 0x199c3af801d027a 0x3e007803100c2 0xe0445c87b51211 0x7611680d90736)))) (q (q (q (w 0x16641ff84cf0b71 0x82c1f080a508ce 0xb620781ea804f 0x2eba018c2a50a7d) (w 0x29454481dd1b0e 0x11f417c820b07c2 0xfea01fc16d001e 0x12fc01f80e302da)) (q (w 0x16bc5d74045845e 0x151c289406187b6 0x1ec1ab801c80f7 0x253c3e086af00c2) (w 0x11406e816d0d2a 0x8bc07184e90406 0x3c25f82d1007e 0x91c117809e803b))) (q (q (w 0x91c117850d02da 0x24fc073403f82da 0x1d5c44680458596 0xfc34a87050f82) (w 0x8cc0b68239003a 0x112030c4bf05a2 0xfc03080dd1a8e 0x1f0434a87570e0a)) (q (w 0x8e411982d1003a 0x3c13f816d097e 0xfe09d81be803b 0xa72022c3370d91) (w 0x11541e440618b26 0x7425a407b87fa 0x119a00ec695129e 0xf84052859906e6))))) (q (q (q (q (w 0x162c233408d8416 0x105c5948a8d0c2a 0x3c14a8293078e 0x2ca430d408f82da) (w 0x15ac0478489122e 0x2ca2047c01d02da 0x3a8430d858b0c5a 0x162c07540958912)) (q (w 0x122404a8295094a 0x13a416f81b1011e 0x5b42b5800f08be 0x11f4071822f003a) (w 0x3c22f84e9011a 0x5b42b5822f003a 0x25e5ae8560811f 0x2e204dc16d0985))) (q (q (w 0x22a4455881d0286 0x27e41d88b31172 0x214c47d89390fdd 0x82403580f48143) (w 0x28432183f7091e 0x6e429d89c70376 0x2862d583de80d7 0x38c23e820b0242)) (q (w 0x3c1f184e9081a 0x5b42b5822f003a 0x2a82052c4bf011e 0x14ec03581930896) (w 0x28418582470472 0x13a4071847d0416 0x3c00e856b012e 0x23c05284bf045e)))) (q (q (q (w 0x45c06c406b82da 0x27c34a8797129e 0x13a4071809b00d6 0x12fc16880a5012e) (w 0x8bc00e800f011e 0x1ec0f1406b82da 0x11540a583c880f7 0x3c00e856306ba)) (q (w 0x148c54b408f80d6 0x21144298793102a 0x26e03581e2812f 0x11542f783451df9) (w 0x26c2b1807b0322 0x23c035800f003a 0xf9a00ec00f04fe 0x13ac2228117008a))) (q (q (w 0x19640d28767008b 0x6f41f7406b9aa2 0x1ac41d86ad108a 0x5d4124822f027a) (w 0x5b42b5802708fa 0x1022035c00f003a 0x2114429808f8a46 0x313c44982008137)) (q (w 0x5d4035822d0136 0x3c013847d02c2 0x7409e816d0ad6 0x22e404788aa80d7) (w 0x241c116809b189e 0x11f40ba816100d6 0x8bc09e800f004e 0x5b42b5801d0492)))))) (q (q (q (q (q (w 0x1ab401886ec804f 0x3c0ba847d00ea 0xc600e8027027a 0x1d5c01884931365) (w 0x4f401387c10d5e 0x13b2013c16d003a 0xf8c274892d19d6 0x82c04680a10886)) (q (w 0x3c0b4817508fa 0x74124822f027a 0xc6013816d0ad6 0x10a40968a3b151d) (w 0x92411c896d0912 0xc4117845f09d2 0x3c013816d0ad6 0x162c559406b803a))) (q (q (w 0x4e418d408f87ca 0x23c59f865b037e 0x584066806b0912 0x117c04684e908fa) (w 0x924117800f0132 0x5b42b5801d02fa 0x33c013c031004e 0x261c4d9406b803a)) (q (w 0x5b400e813d00d6 0xea013c0270062 0x1abc07d819b00de 0x9fa018c7c11072) (w 0xeea013c00f004e 0x10740ba817703a2 0x1c040e183548077 0x1ae0b0816503b2)))) (q (q (q (w 0xb542fb859508d1 0x56c0c68269080a 0x377c066803e811b 0xa8c20f822303aa) (w 0x424034835300b2 0x1ac04683fd1cf2 0x7400785e30076 0x9dc114403f804e)) (q (w 0x2e1c14e82a300b3 0x23401f85670b26 0x3c2f1803b00d6 0x58a01fc027003a) (w 0x1c440e7818d06ca 0x5d4013877910b6 0x4ea046c01d02ee 0x6fc345877f0996))) (q (q (w 0x14ac02b850f0b8e 0xb3c20f822b0b32 0x5d40b483fd071a 0x10d4224801d05d2) (w 0x82c5c380330056 0xfc046800f004e 0x27e23c83548133 0x234224809900b2)) (q (w 0x74007816905d2 0xb5a02cc03f004e 0x2361e182c11bc6 0x101404cc5930565) (w 0x164299839f0143 0x9c01f808d00d6 0x152046c00f003a 0x4f41b280970b26))))) (q (q (q (q (w 0xfc03580590a66 0x234007801d004e 0x9c007806b0142 0x7401f80590a66) (w 0x1560e1809e807f 0x31a2035c36502b1 0xb4401888450f26 0xcc02a806b031a)) (q (w 0xac5c28b8700de 0x1c224820b1dd2 0x4f40078059007e 0x1c42018c027003a) (w 0xfe2f1885b189e 0x210a029c77900a5 0x1c403a8baf060a 0x14c1058b870066))) (q (q (w 0x1f041f486af0f0a 0x5dc17482a5007e 0x7409e800f02ea 0x1a2019c031004e) (w 0xd941fe81090626 0x5840b2803e80a7 0x313c04d403f827a 0xd940298201045a)) (q (w 0x14c5f3826e80a7 0x9c0188033007e 0xfe007801d027a 0xcc00e813d0925) (w 0xfc3e087570d5e 0x1f043ab89b30062 0x4f40188033007e 0xff429e4031803a)))) (q (q (q (w 0xce40ec84008067 0x4f400d816102ca 0x6fa00dc00f0bc6 0x12240a58b57014e) (w 0xec73d829b0ac6 0x74013800f0bc6 0x178c01d80330036 0x3c0138031003a)) (q (w 0x17ac1b38dee8037 0x2ac591403395d6 0x1b143898c2e8077 0x6341688178807f) (w 0x4a43628713007e 0x1d74079843a807f 0xe044fe851909d6 0x214c3c988150b0e))) (q (w 0xac00482b7007e 0x1474019803b086a 0x5dc17482a5058a 0x7409e816902ea) (w 0x3c01380310ac6 0x2b8036 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(7,15436628014),(9,98967590600851),(11,657604719695413264),(12,13893034119),(13,71032029728204373640503342),(14,873798393872465966),(15,517972787932028935),(16,58830448975883),(19,873798394744913966),(20,309519467896800624219152236578),(21,71032472450062142669742126),(22,122407687195038582313205766),(23,166042362306595),(24,8855310953774456922158),(25,9335137998011389788328),(26,10552596076484711604255),(28,76170960693846113010999322),(30,60),(32,2535578530763325079249585648762914),(33,138548196900888),(34,977381182415298586),(35,76473450479735145279717490),(36,247603725516224686323537100806),(37,91284894117780385517895718),(40,583942155996585595700527858608989173563398),(43,8855387528161456685171),(47,14698537099),(48,1040456320304889902),(50,13651725641505651310642),(51,16107331696),(54,139102919409818),(57,126458401448070),(61,9334872249898978459763),(69,10335264819),(71,623994626214580119477593702607),(72,126450682527760),(73,7600774709333430681647),(74,76171219020334486301155504),(75,76170370127792286120509470),(76,1058472921259950126),(84,5829819724262903169071),(86,7600707155339020124207),(87,103371644061222679497039894),(88,4697825302),(93,9298244509318107488398),(94,12282405043),(95,86871082655774),(104,131953609588783),(106,94018043199622),(108,1441290429828136990),(111,1080984320984793200),(112,932332544376094855),(114,20605366676720917908702815054700265506),(116,12148170866),(118,9335137998015014060238),(119,8855491124144945102947),(120,481941791085035599),(123,606657117106701645274896547980),(124,10402324511),(129,819742546980118575),(131,15235211379),(132,16980091061),(136,129207784546474),(141,114363102060679),(142,15436529779),(143,116561924391106),(147,12685058205),(151,62265546432370263026163727),(153,770195809891303502),(154,113813011087441),(155,15772000427),(159,986382336437338246),(160,126450682494992),(162,131952066846832),(163,1396172513025056793),(166,8892285520461749043342),(167,104584702257691367454269459),(168,9335137998012866175090),(170,100065222246447),(171,13087146062),(174,10671595675),(175,15771984011),(176,10537361555),(180,14698127515),(181,10671579283),(183,10671579275),(184,1058466319626756211),(185,14698143899),(186,14698111123),(187,14698111115),(191,1441320109661904914),(192,34760417793609768758427679),(198,12617924778),(199,264949393471234821048244518918),(200,12617859226),(202,37782621423459779884498959),(205,157232243359758),(206,3724368744993824600755777599792061485213171726),(207,1085496714423746606),(208,109416679041709191593812066),(209,1040426082593824814),(213,121503753134106),(214,103366039781530),(216,12617924762),(219,1135033560404377661),(224,56630151036942),(225,16980091037),(229,873790146729820294),(230,873792345753075846),(231,873796743799586950),(233,14905419600110310195234),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(239,14698561693),(241,11946770586),(243,157240564899854),(245,1823976541990764550),(246,255045873156951779398740230154),(247,623994323983120690773282439210),(248,1805998431794724936),(251,1342130966025822218),(252,1378131176279400466),(254,10847144912192706764806),(258,463901001343385614),(260,132505379938498),(261,127004801294382),(265,11437499269896189689875),(267,8670956116771672834163),(270,58830449360938),(271,916146359718112997029787877392),(275,139104395567159),(278,1135039057962623004),(279,11611234350),(282,128100688592944),(285,21475762217),(286,1139543212648243352),(289,2292159900726620754545071538388998),(290,517972787999858726),(292,12684976283),(295,8634008572234921304207),(301,8634062609383940841519),(302,1053936882281431087),(303,120407194779790),(304,1139534965237260402),(305,262474420197709230964178378775),(306,1062963870932803631),(308,12617859219),(309,9335106441476708581423),(311,873801693615439918),(314,16980041901),(318,1085460979356147758),(319,1892466),(320,1085481322737287215),(325,19109822904840388723010964683852341270),(335,1751918947952836614),(337,113809185431598),(348,100617327837352),(349,1925315),(353,1085494517749325870),(354,132503030603822),(361,12617703571),(362,8043694750227223527580),(364,120410080772243),(365,5906251798),(366,58639506901844915670564998),(367,139100369076378),(371,16980344857),(372,8080547699380926505006),(373,120960977100914),(376,120406120947827),(378,626468389196880210121209200687),(379,8486439136441897910466),(380,819754100241612915),(384,57128497300358411217584175),(385,13208386732862775025702),(395,56831271426894235342291425806948884514),(396,93469830922286),(407,2028377149487147582856308617043978),(408,7158183477944901517446),(413,1139543212312625357),(414,21475221521),(417,14942074387581001416719),(419,1135006074090520730),(420,14351814606019314769930),(421,1053940179675463727),(422,7890714018136336801458600781561871),(423,129207784521867),(429,129204562944139),(431,120960977617055),(432,100616723710103),(433,9335106444225487724591),(435,139104060088490),(436,72846451641947975604256883),(437,1053945678844493871),(443,1085462629361762350),(445,1053962723153567791),(446,1080963976328511511),(450,238060039585838),(451,8670789457197181001843),(452,282280554353289553171869614098),(453,139104395952301),(455,129205234032779),(456,76473450479728545860837423),(457,120410617757855),(458,517972787932479526),(466,8855473083357954695190),(467,247613398214215838445227622410),(469,1288079526508879883),(474,927828394320977935),(480,846764151456030862),(482,131951998918686),(485,819748601005752435),(487,8523391177981878157506),(491,132506923581613),(492,203424281813093),(500,413),(502,13873563895874768879689),(506,12618554814706701877270),(510,1139510772894089331),(512,596741507128358065512420589594),(513,626470506329990310133056618611),(514,8043627186336402997391),(521,139104597278877),(525,16322417255883433553510406),(530,981897982156300426),(531,1053955576194228362),(532,1053962173263995018),(535,810744701494034478),(539,104580126996805420352716831),(541,1085488470972596418),(544,111611974123661),(546,119309226369078),(547,139099831689262),(554,12148097178),(555,166029410197518),(556,1504245711217672206),(557,15772180526),(558,50184320121860138040179832348880232454),(561,936862535504150543),(575,1085484072456282306),(577,8670951612624236003466),(578,873798945037435014),(579,3547423),(584,491568),(586,130307833176253),(589,100949475383917387656323089),(590,1085460978416599086),(591,1139543212648317067),(592,916146359717950851494646571027),(595,12470512453668838203410),(597,369333656042594330),(599,93468824289326),(600,2028466290540331967985382945153030),(603,2028471242300489109506482273075206),(605,1392794),(616,916146359718113004726369271838),(618,916151800031929279537000103990),(619,7583793199),(621,986394982431809582),(623,5503500310),(627,188022394503190),(631,16980517099),(635,12215099446),(640,3394610782210705539086),(653,4612203991214515150879),(654,132503030833198),(655,10551893420373029634070),(656,170436315242534),(660,131953609531423),(665,8670987648019868114990),(666,8043600134496430841882),(673,12617728051),(674,873797844049551494),(675,121510733349058),(677,7261726632733512488302100442046562),(678,797231153564221487),(679,76473450479736245596995699),(680,68727195009084),(681,43433863667734),(682,1441290431437914160),(684,1139540460714754163),(689,1085494515199189038),(692,1859767),(696,16980336835),(697,203417369485362),(698,8634112168221362970671),(701,98967590600871),(711,120410818691186),(740,14020088508102268911645),(753,1040445324785672238),(761,8670956116774357254286),(767,76473450479729094610018351),(788,63779392602162),(792,311),(802,1040424983082360878),(804,13651153627726985224245),(808,9335106458522696040562),(819,1499250),(821,57180107776022),(830,3691241486),(833,8892321552007949729968),(835,50032745373715),(842,432),(844,1035941727305842822),(850,69519064483545852848431127),(853,3449143),(855,3514655),(859,1139543212648005808),(860,925743),(865,1139543212648169641),(869,420),(873,68727195058267),(876,3186983),(878,3186987),(884,270242369075757070),(886,48),(887,24181431311148993462222862),(888,3547439),(890,3186995),(892,175938840961259),(895,9335137998013269033148),(898,3547447),(901,927848736225615887),(904,711649014735487006),(910,62129386946608),(912,1612350795918622790),(914,1080944184179867760),(924,134704335569011),(933,12322780866295170981919),(936,1135039612953878729),(937,2080555022),(938,119857035821072),(939,3514715),(941,15705358563),(943,15436898419),(947,9335106470617928040655),(949,139104060350578),(952,986399379404505203),(953,78618302996522),(955,3481963),(957,8389001245),(961,8389550168),(969,1134993975368638494),(970,3449203),(971,3691397142),(977,3691397145),(979,1085497266461343889),(988,416),(991,13577366650333239574575),(992,428),(993,1396179110094872614),(996,424),(1001,9335115471219240435867),(1028,1080990368232030255),(1030,1080963973643624479),(1032,3691372575),(1052,2080587798),(1073,481935743771099215),(1074,63779392733266),(1094,70730241049186286936604787),(1101,16107307055),(1129,463901001410535438),(1137,702640715096104976),(1155,76473413581726354863652979),(1174,626470505739608931382236455027),(1184,62129319837744),(1191,3547457),(1192,3547184),(1196,12683960337),(1205,385041),(1206,139104395829363),(1209,76473192153256671823102067),(1212,819742553087066140),(1214,3481959),(1216,409870999954382877),(1217,14315123789751940145186),(1218,26391433527310),(1222,132505044304014),(1225,11142297321521979711530),(1229,21475762223),(1234,792726998207307791),(1240,126457729998987),(1250,1139543212648317130),(1251,100066162573335),(1255,3514703),(1257,132506386596049),(1268,3481903),(1273,129207314784410),(1276,14765744323),(1278,7785349180),(1284,9298244509318241714380),(1285,3383639),(1291,932332544376094859),(1293,990908480214335647),(1295,3416445),(1301,1139531664151781490),(1312,139102919475354),(1313,3383631),(1319,126457260597382),(1326,1035947768780996691),(1335,8633787858466026315806),(1338,1085497268004847784),(1343,3481969),(1345,385065),(1349,17044175241230),(1354,517973337956999210),(1371,2621629),(1373,321),(1378,1666400589322010674),(1381,1085497268005109960),(1389,13208332681418425950255),(1390,14905419600110645796898),(1391,129207784136843),(1393,1548336),(1395,1441220607818981405),(1397,1139543212648317098),(1400,1085497266461548689),(1407,1139544862318485724),(1416,139104060407989),(1427,3416427),(1438,1135020363647705166),(1439,132505916866767),(1440,1139543211574493391),(1445,131951059410991),(1446,1558308699096301594),(1447,932336942758183047),(1448,13577366650333239574576),(1449,3449191),(1451,114363102093451),(1453,132506990542936),(1468,995415378242396298),(1474,7158129427602614665262),(1475,93469629595694),(1481,8486186851289478258712),(1486,6715263390866586460175),(1491,14315231909132372639788),(1499,21475860509),(1501,113813011087375),(1504,13356005721448725102666),(1518,107212048482320),(1519,12323415951908559994894),(1520,1288055334031802385),(1523,177),(1528,189),(1530,157233854013454),(1534,4612203982414395187225),(1535,3514711),(1549,114912857038895),(1552,21475860533),(1554,936862535235256395),(1562,132506990485703),(1568,925713),(1575,3691241498),(1577,1035947225267167434),(1579,2080587790),(1585,43433863667738),(1587,1612345298024587305),(1599,1630397080533745738),(1602,103371643899063401802514511),(1632,100066162515991),(1634,12322906976431257542670),(1635,13208386732862775025743),(1640,62129319903279),(1652,1135011021960085660),(1654,1040445326933418126),(1662,1058470171944542378),(1666,11031603344631304355874),(1668,29922832695026112912244742),(1670,463901001410535466),(1671,986404327542382734),(1673,226515570262041),(1674,100065759912075),(1682,128108541304966),(1701,1693473316860231770),(1703,8634112154473641828406),(1722,1139544862318485692),(1727,1058466322915647630),(1730,100065759404086),(1738,1085482419764977679),(1745,7600878300365559554063),(1749,13208386729564038815782),(1773,824246153319178382),(1777,7600770212331275804806),(1783,124806650757288),(1796,1540294300586418198),(1797,7158160953350030549130),(1812,927840490828922958),(1822,100065758928919),(1825,1035926881885814886),(1827,12322888955435275378719),(1828,170427993604127),(1829,175929444237359),(1831,1288072927291629593),(1846,1058466873409659027),(1863,9335137998015349260457),(1872,132506722099376),(1885,932356183070220359),(1908,981871590655615111),(1913,1085481323140030609),(1922,108203104088588605979025455),(1959,851206721006551054),(1968,29058523153),(1973,72846414743955678869184710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577981 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x14ca01dc3fd0065 0x9c00d802b00c2 0x26201fc00f003a 0x14cc01f82c51bc6) (w 0x3c00e801b0056 0xe143cc403f8062 0x49c0c682d100ca 0x82c774819f1bde)) (q (w 0x14cc2ae803b007e 0x158c00e801b0056 0x6e00780270062 0xba40ec81d70801) (w 0x178c09e817502ee 0x424217402b801e 0x2d5c0e7403b84de 0xd9c0c682690c26))) (q (q (w 0xff401d84010212 0x3c2f18563027a 0x6c04a826e807f 0x3c0138031007e) (w 0x1142ad4053803a 0xd9404b8489011e 0x33b45c34045827a 0x1514022840505aa)) (q (w 0xfc029851d0802 0x7409e85e30056 0x6c00780270062 0x9c26d801c8057) (w 0xff45f3803a807f 0x3c01380310ac6 0x2e140b080388063 0x6c013801d027a)))) (q (q (q (w 0x2f9c018803f0056 0x3c334800f04fe 0x5d40bb81d88037 0x8bc32281d6803b) (w 0x6c0b5816f001e 0x68c11784ba804f 0x6c00781a3004e 0x1e5a007c00f04fe)) (q (w 0x1b2c355831f0d4a 0x9e35c800e8037 0xae00783c5101a 0xc63a982630335) (w 0x12a01cc2d10359 0x118c421403b9a0a 0x17ac5f88558807f 0x4140a040458056))) (q (q (w 0xcf437682870ea6 0x3c1f4871303e6 0xc7c170834280a7 0x15643c890f15ba) (w 0x101c072846910cd 0x91410e83cd0ade 0x22402a855f072a 0x27a4102899300de)) (q (w 0x1b2c35587c30f92 0x9142b7818e80ab 0xc425081130552 0x1f04357875311a6) (w 0x1b2c35587c30f2a 0xa143764059838a 0x15602a805900c3 0x44c0c783430521))))) (q (q (q (q (w 0x85419182e115ba 0x247c721831f0dda 0x1f0c02a88751216 0x27a433b822700a6) (w 0x3c36586ab0f92 0x175c55b855880a7 0x1661f48713152a 0x189a034c28312a1)) (q (w 0xc32386f702fe 0x12840128003831e 0xfa438982850ea6 0x90442c86cb0f2a) (w 0x16142d185891166 0x353c34a88ad00d2 0x254445887c912fa 0x14c45888b300b2))) (q (q (w 0xe2029c00f0d2a 0x16418f83650466 0x20ec426803d03e6 0x1b2c35580531096) (w 0xe6007802b008a 0x7d4219829f174d 0x27a41488a95043a 0xd244c140458f92)) (q (w 0xc43e1832300fa 0x1abc442891b0dda 0x7cc36586ab0f82 0x1abc22b803080b3) (w 0xc63e489e90f82 0x7cc1cd808b063d 0xfa438986cb0d56 0xd24191406b801e)))) (q (q (q (w 0x219c3e186ed1306 0x22436586ab11de 0xfcc020407180fa 0x8543c186710083) (w 0x249472186430736 0x1e8403588751216 0xe430183e90e26 0x1ae3af802b07ae)) (q (w 0xe6c33880410ce5 0x19c2020c7130f42 0x13c0fb40758afe 0x7e431380750522) (w 0xa9c4c186dd0dea 0x1d4c0cd89510182 0x1a5445688590b76 0xfa43d087c10d5e))) (q (q (w 0x1b2c3ca87c913d2 0x1194203868680eb 0x22e2f9848d1156 0x1d40378da3032a) (w 0x25ac38987d71842 0x20ec45c864307d2 0x1ac42c88ad1162 0x1ae01c802b001e)) (q (w 0x90411b832f0515 0x157c1ca8c6701ca 0x25f4442891b1256 0x1aac0f987c30f92) (w 0x15bc0e9408d8d96 0x157c78281eb18ce 0x12840898241046e 0x1d4c22b82050062)))))) (q (q (q (q (q (w 0x1e543e4897d13d2 0x1b2c35581f30f86 0x6542b78670811f 0x1e541f487a10942) (w 0x71c04786430d96 0x1aac0468323063e 0x102046c1f30d96 0x23e32186ed0552)) (q (w 0x23443a890b124a 0x25600783e90c06 0x7c2ef804d0091 0x7e1028a95043a) (w 0x63c024c0250645 0x189c3e182e1003e 0x29bc0f98c6715b6 0x212c3c9884d10a6))) (q (q (w 0x25f404a8835108e 0x1b2c3ca86ab0f92 0x10e425b401f801e 0x106c17f85510cfe) (w 0x941ca404d8196 0x66c010804d03ea 0x1ec43e086af0ea6 0xfb436587950c4e)) (q (w 0xfa43d087c912fa 0x1bc05d8da2809b 0x353c32188b3009a 0x22c441d84d51172) (w 0x1e5400f8859115a 0xac007806b0d96 0x365423340398072 0x1152035c06f001e)))) (q (q (q (w 0x1ae449040958466 0x11ac612821c812f 0x1c844a08289079a 0x1bc3e4897d0606) (w 0x1abc1438bf48133 0xd24109409b8f82 0x26c148807d0686 0x1f2436589e90d56)) (q (w 0x3c3768add1306 0x242c43a803905fa 0x25601c80951096 0x1c204dc10d0425) (w 0x34242c483cd00d6 0x1bb415482a70136 0xbf4018808300fa 0x7cc2dd802b0072))) (q (q (w 0x1b2c35587c912fa 0x1192035c00f012a 0x1c63d3848d0b96 0x36418f81270a85) (w 0x1c4c0f9803900d6 0x25436586ab07d2 0xa94686406b801e 0x42457586b70466)) (q (w 0x1d7c007809500d6 0x12a035c02b0072 0x1c4c2aa404b8dca 0x22c1a1407d87d2) (w 0x2b740378da3173a 0x22e4321807d00ea 0x2164015803905fa 0x1ac458883b115a))))) (q (q (q (q (w 0x30d40a64075801e 0xa3437f806f1b46 0x35d411982a50cb2 0x42457585eb0d6e) (w 0x1ac3e489e900ea 0xac01c875f001e 0x1ac00f802a80d7 0x8cc29081ac803f)) (q (w 0x7cc36586ab1a1a 0x940c740758212 0xc7c19180e505c2 0x20d4423884d072a) (w 0x19dc03a82a900aa 0xbf404a81f3003e 0x1ac36586ab0072 0x12840f6401f801e))) (q (q (w 0xa3c3a98241046e 0x1e543e489e9130a 0x31fc22a40558d96 0x2e742468465080e) (w 0x1f243bb806f1b46 0x13203ac8b31076 0x22e403a84d50c86 0x22b442c86cb0f2a)) (q (w 0x22cc6a7883b1162 0x1714034839480eb 0x11942338407079a 0x1bc6d18b9d091a) (w 0x1ddc34a82fd00aa 0x20ec45888ad0f92 0x162202ac8b31a9e 0x840f581ed004a)))) (q (q (q (w 0x1abc3a9819b0942 0x1e543e4897d0f82 0x3942c440698d96 0x2b740348287050a) (w 0x1d433b8055054e 0x22c441d8d4f1166 0x25f400f8859115a 0x3c015806b0f92)) (q (w 0x315a00fc03905fa 0x12aa015c01f027a 0x35fc23383cd14ba 0x1bc03b87e7091a) (w 0x3c63188f30056 0x102015c01f027a 0x1f8c0ca40398c86 0x652020c0770fa2))) (q (q (w 0xf3456d81c90ada 0x164020848d08ce 0x25f42dd803100de 0x3c41c810d0f92) (w 0x23bc43381948083 0x20e4086804111f6 0x3c631802b0062 0xae2dd801f027a)) (q (w 0x33f42038b4d1089 0x1d7c00f813d0baa 0x1bc03887ce8063 0x343410282a50556) (w 0x212c00780310466 0x10940b480d88063 0x81411981110baa 0x1c4c3af801f15be))))))) (q (q (q (q (q (q (w 0x1f043ab803107d2 0x106015800f1096 0x2b7418f82e103d5 0x10404080870dda) (w 0x1aac3e180311086 0x7cc3e086cb0eae 0xac41a88471096 0x101c29a402b801e)) (q (w 0x66c0378d7f08ca 0x22a43eb86af091a 0x20ec631896b0f82 0x7c09e800f0056) (w 0xdfc156804a8057 0xbc01e880d0686 0x1f244f485bb00b2 0x1abc0cd8839021a))) (q (q (w 0x3c0f9813d0f82 0x3c015801f012e 0x8ec1bf803a8063 0x7cc3e18e4b055a) (w 0x211c4258853109e 0x1c4c2dd8031106a 0x1aac3e489e907d2 0x344007802b0d96)) (q (w 0x119a015c00f0056 0x47c23f8c350ee6 0x10f45bc84c7054a 0x1a4434686b70a16) (w 0x127c4e282330492 0x1d7c0078aeb0bd6 0x7c007802b0a52 0x271412487d28063)))) (q (q (q (w 0xee0768aeb0bd6 0x1c4c4cd86f9109d 0xac007803107d2 0xc601388b48057) (w 0x21d448581951249 0x1f04357819b001e 0x20e4250808d027a 0xac3658795027a)) (q (w 0x63a020c01f001e 0x190c633862705c2 0x1b2c3ca8649040a 0x1aac02487c912fa) (w 0x7cc1ca86cb108e 0x114403085c48093 0x124037898d1086 0x1f244298a6f0eee))) (q (q (w 0x7cc4268395079a 0x11ac01f40499096 0x1efc469840708a2 0x12442782ad1782) (w 0x214c0f98395079a 0x104425884d14de 0x1f243bb83e90f0a 0xe5201fc00f0056)) (q (w 0x7cc030804181ca 0xb8401281ea8093 0xa3c56e831f0646 0x1c1437887c30092) (w 0xe5402082410d2a 0x20d4423884d03e6 0xfc33b80f91096 0xfe015800f003e))))) (q (q (q (q (w 0x72024c2ad0131 0x424214892d07ba 0x2d5c19d846708ca 0x12445a848d00a6) (w 0x1f5c45988b11a9e 0x1bc63188a917c2 0x121c00f813d0336 0x20ec015800f0d2a)) (q (w 0x3aec2c44049807e 0xa24142860b080e 0x22d40f785d91782 0x1b2c5a983e90f0a) (w 0x22c46a787b9164e 0x12e45c806f1166 0x124025848d0a95 0x66c3eb88a900de))) (q (q (w 0x20ec4588be118c6 0x121c5a9803f1a9e 0xac09e86950d96 0x1bb200fc00f003e) (w 0x1a543828323050e 0x19f46278197001e 0xfe00783c50057 0x1c4c19e8cc10f9d)) (q (w 0x126015800f07d2 0x1243cb82d106d5 0x3c113803d06ca 0xf14007403f807e) (w 0x1d4c0de8e3c8093 0x20ec007896b0fae 0x12343b3404b807e 0x12c6d1883b173a)))) (q (q (q (w 0x3c01f8445003e 0x13bc018c03f0062 0x14a4007403f8092 0xc601884ef007e) (w 0x23a01fc553001d 0x180c1f48847106a 0xa42024c8530092 0x3824409404b831e)) (q (w 0xac02440539212 0xc400f857d001e 0x38f40de81548093 0x20ec00788a90aa6) (w 0x2b9c40e40558092 0x22d434a894f09ee 0x12401888b9001e 0x14040de8b9c80b3))) (q (q (w 0x2ff40a184a30ff6 0x2cfc40e88ab0a32 0x22e400784f706d2 0x151c21b4061888a) (w 0x1f043ab8751167e 0x22e402a805900c2 0xc402484451076 0xc6334801f803e)) (q (w 0x203a024c3790735 0x15600781bd1c9e 0x152026c04d10c9 0x23dc3e0889b0d5e) (w 0x3c1e2800f004e 0x1b640fe804a80ab 0x1172025c2a91306 0x2b744c181eb0db2)))))) (q (q (q (q (q (w 0x189a02cc4570552 0x7e43a582910b7a 0x12c37a80250046 0x7dc148404b9306) (w 0x1b74000802300c3 0xa9c060898300b2 0x1f044e7804a8003 0x1bc422b86cb0f2a)) (q (w 0x2b12011c0890d2a 0x1d4c0ca80c9018e 0x12e36587951072 0x1a606180c50c51) (w 0xd9436182b90361 0xa9437786e908d6 0xec20184070466 0xf5c00789c515d6))) (q (q (w 0x43c028406b81da 0x318c3e08181022a 0x246c44283d10aa6 0x1d7c044806b124a) (w 0xb7a028c5bb001e 0x3d3a035ce290572 0x7741648559076a 0x100c11982a500d6)) (q (w 0x2bac01d85eb01da 0x7c1eb805111f6 0x3c018875f00aa 0x12f42038bde8077) (w 0x290429589730ee2 0x2604048405192da 0x352a035c90112d6 0xfa43d081810eaa)))) (q (q (q (w 0x1bc4007808908ae 0xb448140718d2a 0x2b740c08e47022a 0x25ac4a880710c8e) (w 0x22422b87c1139e 0x318c06086950de2 0x1ac1ec800f0aa6 0x1f044e7836300a2)) (q (w 0x4f404486cb0f2a 0xa016c00f18c6 0x114141839507aa 0x157c15382a90042) (w 0x249448d892b12a2 0x318c22b80c1005a 0x180c18e80890aa6 0x1e5434a86f1129e))) (q (q (w 0x63a001c00f0d96 0xb4401286270c8e 0x8cc14181e3072a 0x8415382a9008a) (w 0x66c4a8813d0182 0x1f0435786950ea6 0x962af86cb0f2a 0xb614282870081)) (q (w 0x219c47a80250dda 0xec00188f311de 0x3c02a8603003e 0x308400040038062) (w 0x115c4a7890b12a2 0xf440ce40018de2 0x115c3e089cf0182 0x318c34a86f10112))))) (q (q (q (q (w 0x1b74030403b8aa6 0x2544153898303da 0x106a020c6f108ae 0x15b42b9858307aa) (w 0xec1d580410ade 0x115c06080011842 0xc74044855318c6 0x1bc44a787c10d5e)) (q (w 0x1b2c3ca8b530d2a 0x19ba000c5bb001e 0x2b1431384d30afe 0x13c37a829103f2) (w 0x66c4a880411306 0x1e8437887c10d5e 0x3084365879507d2 0x12c0348695129e))) (q (q (w 0x12c03481950077 0x23cc4778867167a 0x3c18e85bb0002 0x8c4a840018cee) (w 0x30434a890b123e 0x132011c55318c6 0x1bc422b803b0abe 0x106a01dc6430d2a)) (q (w 0x15cc6d5802103ea 0xec2b7856d121e 0x3043218c210046 0x2242a98c6308ae) (w 0x2d4c34a86f1129e 0x652010c6cb0f2a 0x2cf401d804b00d2 0x8447988ef10ce)))) (q (q (q (w 0xc400186770002 0x600f831d001e 0x6f424c8d130fe5 0xfa437682ab0f9e) (w 0x6000800f00aa 0x3c02f84850695 0x86210834e8007 0x8401380670e49)) (q (w 0x37a011c0190ebe 0x2f44834041804e 0x92022c27506d6 0x135c4908927005a) (w 0x19dc0228365073a 0x1a54378802f129e 0x3bc369892e804b 0xf640128027120a))) (q (q (w 0x3c36587950082 0x7c00080310046 0x8e00f80010032 0x6540cd80590dd9) (w 0x1abc025810f022a 0x253c61086f10f82 0x72403240258d2a 0x344c021402d838e)) (q (w 0x4a017c4890fde 0x123418082f71de6 0x4fc054817505b2 0x107401a8cfd0d32) (w 0x8400c83d7001e 0x17fc5788aca8027 0xd600785eb0912 0x1a401281950075)))))))) (q (q (q (q (q (q (q (w 0x25ac01786430096 0x4c1ec8035005a 0x1d7c011831d001e 0x1e543e086af07d2) (w 0x7c00080310d96 0xccc0de833e8027 0x72c0ea80fb002e 0x5d400e883917c2)) (q (w 0x17c0018485027a 0x763e086af001e 0x9a40c889b102f5 0x282424a85410aea) (w 0x185c1df8b3f04f2 0x349452780731d42 0x6400e84891ed6 0x3c01180310026))) (q (q (w 0x214a009c001003e 0x17fc40a82ab0ef6 0x1fcc0de81b90f9e 0x9c42784891a26) (w 0x4c000800f07d2 0xc0ba8710803b 0x1143c9402380be 0x8c42284a30c4a)) (q (w 0x213c26b83650032 0x212c365879514de 0x3c009801d0062 0x2a2012c01f0002) (w 0x1fcc0f181bd1362 0x68413a8d130aea 0xb4431287930912 0x8c42284d10946)))) (q (q (q (w 0x1e5459380250032 0x29bc1f486cb0f72 0x7442680311096 0x3c00f80010026) (w 0x4e23582348003 0xb7200cc1cd0795 0x1dca00ec00f015a 0xd940c883c10466)) (q (w 0x8e0138724803f 0xf2c17c81e104b9 0x741a540258696 0x7c2484027801e) (w 0x4cc0e781ac803f 0x41c38018805b 0xbe2b480ec8033 0xb2018cbf105a5))) (q (q (w 0x5e007801712b2 0xd82016c2ab043d 0x274334869900c6 0xdec178888c806b) (w 0x9402d83ca8077 0x10e0498d0e8083 0x7a022c1b50001 0x78c2ab85cb04ca)) (q (w 0xe4c1af8045003a 0x5c400780190086 0x24c0d4401d8002 0x12140f18e0b0087) (w 0x40078171003a 0x2b401881a8803b 0x3c00c8387008a 0x2b8c1c740318002))))) (q (q (q (q (w 0x3c0178b4b0046 0x7340f140238002 0xd840d4404b890a 0x9ec2e9805d009b) (w 0x57c1ad838f19d2 0x11400080230096 0x48c05681a88047 0xc40228023001a)) (q (w 0x6bc000800f003a 0x1ae40a2401d8002 0x8e000800f0722 0x107473683cf0239) (w 0x1f4401c40318032 0x1ae44b582a90fde 0x4741f4857d003e 0xc4365879507b2))) (q (q (w 0x40da800f0046 0x8200cc01d0032 0x2d2c4c2401f820e 0x1bc18083470722) (w 0x376c0d781230466 0x1214198804b03c6 0x740da8019003e 0x1fba00cc001001e)) (q (w 0x764b5803d11c6 0x409580410351 0x9a00fc00f0032 0x400f800d008a) (w 0x8e02580218032 0x9d401d825b0099 0xb60168490804f 0x6440f1836505a2)))) (q (q (q (w 0x2bc07d81a900b6 0x2ffc3ca8669004e 0x6d400787c10d96 0x6bc00e40278002) (w 0x8c0da80270063 0x3c00080190042 0x3409180428047 0x400780210046)) (q (w 0x1f5c3d187ca8043 0x9ac16881b512d6 0x64000800f001a 0xc4007400d803e) (w 0x360068001036a 0xd8c17a8035142d 0x840068001001e 0x1dec029401f8032))) (q (q (w 0x1f045ff8b4b045a 0x8c1e6898c8047 0x27407d81af07ea 0xc2268017142e) (w 0x3400f87c117fe 0x640008021036a 0x93c6ed4003801e 0x64010800d0006)) (q (w 0x2f9c74740038002 0x153c08e8b110012 0xf2c09b889b0bd6 0x400181b5000e) (w 0x3c0d7801d001e 0x19aa004c001036a 0x1c74482880f0946 0x173408e85990b36)))))) (q (q (q (q (q (w 0x11a423584891836 0x85c07d80370236 0x240518b4f01c2 0x1c000800f0796) (w 0x6d401840098006 0x3c0048024801b 0x260018007000a 0x14ac39c8aff00ad)) (q (w 0x8cc24140179482 0x5c0178b4b130a 0x1400e81a900de 0x6bc07081b5000e) (w 0x40018009024a 0xd940164007801e 0x97416886690322 0x1b2c3ca827504d6))) (q (q (w 0x6a4003803b001a 0x6d4004812501c2 0x40078003000a 0x72001c0010366) (w 0x6ac173400582ba 0x5cc09e87cb0fc2 0x3c4b580010006 0x3c0228005008a)) (q (w 0x40d980010006 0x9fa001c6670003 0x2edc40e40058002 0xa2003c8b909ee) (w 0x22a2004c6ed054e 0x3c4e3803f1022 0xe2407f8322802f 0x14425801b03e6)))) (q (q (q (w 0x1bb401e8705054e 0x3c00086951506 0x20ec3f98847106a 0x5e0008667002e) (w 0x3c000827f1011 0xdfc0f980288033 0x201c3fa88131016 0xdf41d2401b807a)) (q (w 0x86007801f8d72 0xcc53a81b50a99 0x3c2f58151044e 0x7cc0db40238002) (w 0xf43828323035e 0x6c007810b0d2a 0x3c13f80210046 0x7c2012c0170002))) (q (q (w 0x1f5c18b874108de 0x6d43258101094e 0x282c4fe84e7190a 0x22e468983811486) (w 0xfac45a80470412 0x361408f83d119a2 0x13ec0b989f30b1e 0x1fec4568859001e)) (q (w 0x9fc45884f7103a 0x361466840278002 0x274c5ad4029801e 0xb62f580ed0ed6) (w 0x36140168abb000d 0x22c40138029116a 0x401288a904fe 0x17412f4007802e))))) (q (q (q (q (w 0x13e41df84271a2a 0x163c295806d0876 0x72012c00102e6 0x640d78025036a) (w 0x760078007002e 0x1e5c18f810b1725 0x3c113836b05a2 0x260a012c6950e0a)) (q (w 0x7040788519069a 0x22c420582e70092 0x22cc3fd881d1156 0x9442c88ad1152) (w 0x1c4c3ab8365035e 0xfa43e086ed007a 0x9fc00e800f000e 0x3400b80190002))) (q (q (w 0x1e0018017001e 0x1400086670041 0x2bc42a081be801b 0x8f42448b3f1596) (w 0x1c002800d0bd6 0x28ac07b8412802f 0x6fc22081c302d2 0xbac1fc8467016e)) (q (w 0x314c27c838b0d06 0x1d6c5a082610a56 0x400b86510676 0x660068005000e) (w 0x1fca00ec0b10ff5 0xf3400e802b0162 0x1432880191ed6 0x199c00b89c7001a)))) (q (q (q (w 0x65200bc001000e 0x1d4c41c82db0192 0x21644568d851172 0x5c00789c70056) (w 0x2200cc0010cce 0x40078847106a 0x212c42981f31076 0x3c00280191076)) (q (w 0x2600b80010cce 0x3c00f80050046 0x5e0008667000a 0x22d42f5848916b5) (w 0x5c4588d8519a2 0x1c3338005001e 0xd9401240078002 0x14003800d007a))) (q (q (w 0x1c08186ec800f 0x43338009001e 0x363188146800f 0x21d416d80cb0711) (w 0x42c27887a31216 0x6c000800f001a 0xf437682a70552 0x1400780070002)) (q (w 0x1f5c1c08978800b 0x1445c896b007a 0x4333800f000e 0x3d843eb40018012) (w 0x6f434a800f0056 0x3c0de80bf0002 0x2001c0030002 0xecc000c0030366))))))) (q (q (q (q (q (w 0x1600580008007 0x2003c3b90001 0xeb400040098762 0x361de80008017) (w 0x2007c0110001 0xebc0004011802a 0x5e4308000802b 0x35200cc8d90001)) (q (w 0x6e00780050022 0x145c09e8c631081 0x234400a80090002 0x313c453401d8002) (w 0x210428b813d0cd2 0x7e00480150002 0x14010c6b90e49 0xb6a011c00f0022))) (q (q (w 0xe9c25888630972 0x54c238846d07a6 0x102c5458cc508b2 0x1abc0a789cf022e) (w 0x5c3e0875717fe 0x7a472440258032 0x1c14012806f170e 0x19a447088a70d2a)) (q (w 0x7c46a802308b6 0x439288d11082 0x44007801b000a 0x9e15d8000803f) (w 0x126c014c1b517b9 0x238439287c1139e 0xe4c46a88d1004e 0x40028011003e)))) (q (q (q (w 0xae00780150012 0x23ac13f8447059d 0x269418c82a516a2 0x2f742398cc500de) (w 0x1f244e78a7f036a 0x9c470802b0f82 0x234400f839311aa 0x1400d80010e4a)) (q (w 0x440078009002a 0x23ac28c85c8803f 0x77c2b889f91042 0x24000845b11c2) (w 0x3c412184de8057 0x1fc042811707a2 0x235422d88e1004a 0x21043dc8a1f0056))) (q (q (w 0x5e00080170032 0x5c4538cc70ccd 0x116c47086cb16a6 0x237c39288d10046) (w 0x3c0088001003e 0x11cc0144017800a 0x8c22d88e101e2 0x237c00b839311aa)) (q (w 0x144688725003e 0x5400780110002 0x12745ee40178012 0x5c468806f00f2) (w 0x6600d80050002 0x2400a81e70a2d 0x147c09e83ca803f 0x19a4453811704fe))))) (q (q (q (q (w 0x235420581c111be 0x1c2c3e086af003a 0x2104468802711c2 0x76000801b0022) (w 0x2d34475813d00f5 0xb0c334827f0a36 0x33140e0846b11be 0x1d5c00f88d50816)) (q (w 0x643e086af139e 0x9c4708841003a 0x400d88d1002e 0x218c28c8a1a8033) (w 0x70446f827f0946 0x23542058cc508d6 0x1f044e780190726 0x1c468802711c2))) (q (q (w 0x540048001001a 0x3c00c812f000f 0x3a2006c011000a 0x12bc0c6813d169a) (w 0xa942bd849106ca 0x26941bb8319170e 0x1f043ab800700de 0x102c006827d17ba)) (q (w 0x238400c839311aa 0x6c4688017004e 0x2400a80050002 0x2004c44d000f) (w 0x3c01080070502 0x1182006c0050022 0x2f7415785990026 0x540ab800d036a)))) (q (q (w 0x4001800b000e 0x2502001c0050012 0x7a400188df026a 0xabc34a86f1051e) (w 0x55c00681b517ba 0x40058007002a 0x1c5dd80050012 0x1a001c0150016)) (q (w 0x1600a800b08d2 0x1400380030545 0xc3ee80008007 0x240ab80008007) (w 0x31882 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577981 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3927,(R u1 Z8 1),(R u1 Z8 1)⟩,Z949,(R u98 Z1839 98),Z2805⟩,⟨⟨Z316,Z4011,Z316,Z316⟩,Z1129,Z2041,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u43 Z516 43),Z4127,(R u43 Z516 43),(R u43 Z516 43)⟩,(R u18 Z1305 18),(R Z2299 u61 61),Z3575⟩,⟨Z671,(R u32 Z1516 32),Z2604,Z3817⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3948,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z998 82),Z1894,Z2921⟩,⟨⟨Z343,Z4033,Z343,Z343⟩,(R (R Z1180 u95 95) u119 119),Z2074,Z3324⟩,⟨⟨Z546,Z4154,Z546,Z546⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2338,Z3632⟩,⟨(R u80 Z751 80),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u60 Z2655 60),Z3858⟩⟩,⟨⟨⟨Z159,Z3968,Z159,Z159⟩,Z1039,(R u98 Z1938 98),Z2965⟩,⟨⟨(R u1 Z417 1),Z4057,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1214,(R u98 Z2151 98),Z3456⟩,⟨Z621,Z1447,(R u112 Z2371 112),Z3703⟩,⟨Z830,(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3990,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1075,(R (R Z2005 u111 111) u119 119),Z3016⟩,⟨⟨Z459,Z4094,Z459,Z459⟩,Z1251,(R (R u43 Z2191 43) u59 59),Z3515⟩,⟨Z650,(R Z1498 u125 125),Z2512,Z3773⟩,⟨(R u82 Z910 82),Z1791,Z2767,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,Z1854,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z320,Z4017,Z320,Z320⟩,Z1141,(R u112 Z2045 112),Z3223⟩,⟨⟨Z520,Z4132,Z520,Z520⟩,(R u82 Z1319 82),Z2309,Z3591⟩,⟨(R Z695 u16 16),Z1534,(R (R Z2620 u55 55) u59 59),Z3828⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1008 82),Z1903,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z347,Z4038,Z347,Z347⟩,(R u32 Z1187 32),Z2096,Z3331⟩,⟨⟨(R Z561 u107 107),Z4159,(R Z561 u107 107),(R Z561 u107 107)⟩,(R u123 Z1376 123),(R u112 Z2357 112),Z3639⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2670,Z3862⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3974,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1051,(R u98 Z1948 98),Z2972⟩,⟨⟨(R u1 Z424 1),Z4061,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1227,(R u98 Z2161 98),Z3463⟩,⟨Z627,(R (R Z1469 u31 31) u61 61),(R u63 (R u43 Z2394 43) 63),Z3719⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),Z2733,Z3886⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3994,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z472,Z4098,Z472,Z472⟩,Z1262,(R (R u43 Z2196 43) u59 59),Z3536⟩,⟨Z654,(R u32 Z1502 32),Z2538,Z3789⟩,⟨Z917,(R Z1798 u107 107),Z2779,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3937,(R u65 Z30 65),(R u65 Z30 65)⟩,Z967,Z1872,Z2898⟩,⟨⟨Z332,Z4022,Z332,Z332⟩,(R (R Z1155 u31 31) u55 55),(R u112 Z2052 112),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u43 Z528 43),Z4144,(R u43 Z528 43),(R u43 Z528 43)⟩,(R u82 Z1328 82),(R Z2324 u111 111),Z3613⟩,⟨Z716,(R Z1547 u96 96),(R u123 Z2634 123),Z3833⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3958,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1021,(R u34 Z1910 34),(R u123 Z2942 123)⟩,⟨⟨Z360,Z4044,Z360,Z360⟩,(R u32 Z1196 32),(R Z2114 u107 107),Z3339⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4166,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R u123 Z1387 123),Z2362,Z3680⟩,⟨(R u80 Z808 80),(R u98 (R u65 Z1694 65) 98),Z2692,Z3873⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3978,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1063,Z1971,Z2990⟩,⟨⟨(R u65 Z441 65),Z4080,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,(R u43 Z2172 43),Z3488⟩,⟨Z632,Z1478,(R u63 (R u43 Z2401 43) 63),Z3733⟩,⟨(R u82 (R u65 Z866 65) 82),(R u43 Z1763 43),(R (R Z2748 u119 119) u125 125),Z3898⟩⟩,⟨⟨⟨Z302,Z4003,Z302,Z302⟩,(R u82 Z1107 82),Z2017,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z498,Z4107,Z498,Z498⟩,Z1273,(R u60 (R u43 Z2233 43) 60),Z3543⟩,⟨Z659,Z1507,(R u34 (R u18 Z2560 18) 34),Z3801⟩,⟨Z934,(R u34 Z1810 34),Z2787,Z3918⟩⟩⟩,⟨⟨⟨⟨Z88,Z3942,Z88,Z88⟩,(R u18 Z982 18),Z1881,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z336,Z4028,Z336,Z336⟩,Z1167,(R u112 Z2057 112),Z3318⟩,⟨⟨Z539,Z4148,Z539,Z539⟩,(R u82 Z1334 82),Z2329,Z3617⟩,⟨(R (R Z747 u16 16) u31 31),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z2643 u119 119),Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3963,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1031,(R u34 Z1922 34),(R u123 Z2953 123)⟩,⟨⟨(R u80 Z399 80),Z4049,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u32 Z1202 32),(R u34 Z2128 34),Z3434⟩,⟨(R u80 Z610 80),(R (R Z1442 u96 96) u124 124),(R u112 Z2367 112),Z3686⟩,⟨(R u112 (R u80 Z816 80) 112),(R u98 Z1730 98),(R Z2699 u124 124),Z3878⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3983,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1070,(R Z1984 u55 55),Z3010⟩,⟨⟨(R u65 Z449 65),Z4089,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1242,(R u43 Z2179 43),Z3495⟩,⟨Z645,(R Z1494 u95 95),(R u112 (R u80 Z2479 80) 112),Z3741⟩,⟨(R u82 Z903 82),Z1769,Z2755,Z3902⟩⟩,⟨⟨⟨Z309,Z4007,Z309,Z309⟩,(R u82 Z1115 82),(R Z2033 u48 48),Z3194⟩,⟨⟨(R Z510 u66 66),Z4111,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1285,(R (R Z2273 u107 107) u124 124),Z3560⟩,⟨Z665,(R u32 Z1512 32),(R u98 (R u82 Z2586 82) 98),Z3808⟩,⟨Z938,(R u98 Z1827 98),Z2799,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3928,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z950,(R u98 Z1841 98),Z2859⟩,⟨⟨Z317,Z4012,Z317,Z317⟩,Z1130,(R u112 Z2042 112),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z517,Z4128,Z517,Z517⟩,(R u18 Z1306 18),(R Z2300 u61 61),Z3578⟩,⟨Z678,Z1525,(R (R Z2615 u55 55) u59 59),Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3949,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z999 82),Z1898,Z2922⟩,⟨⟨Z344,Z4034,Z344,Z344⟩,(R (R Z1181 u95 95) u119 119),(R u43 Z2076 43),Z3325⟩,⟨⟨Z550,Z4155,Z550,Z550⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2339,Z3633⟩,⟨(R u80 Z752 80),Z1659,(R u60 Z2656 60),Z3859⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3969,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1043,(R u98 Z1942 98),(R u60 Z2966 60)⟩,⟨⟨(R u1 Z420 1),Z4058,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1215,(R u98 Z2154 98),Z3458⟩,⟨Z622,Z1452,Z2374,Z3706⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3991,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1077 18),(R Z2006 u111 111),(R Z3017 u124 124)⟩,⟨⟨Z460,Z4095,Z460,Z460⟩,Z1254,(R (R u43 Z2193 43) u59 59),Z3517⟩,⟨Z651,(R (R Z1499 u95 95) u125 125),Z2513,Z3784⟩,⟨(R u82 Z912 82),(R Z1794 u107 107),Z2768,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3934,(R u65 Z27 65),(R u65 Z27 65)⟩,Z962,Z1866,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z323,Z4018,Z323,Z323⟩,(R (R Z1151 u31 31) u55 55),(R u112 Z2046 112),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u43 Z522 43),Z4141,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u82 Z1322 82),Z2311,Z3593⟩,⟨(R u80 Z700 80),Z1535,(R u123 Z2628 123),Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3955,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),Z1904,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z348,Z4040,Z348,Z348⟩,(R u32 Z1190 32),Z2097,Z3333⟩,⟨⟨(R Z562 u107 107),Z4161,(R Z562 u107 107),(R Z562 u107 107)⟩,Z1381,(R u112 Z2358 112),Z3641⟩,⟨(R u80 Z804 80),(R u34 (R u1 Z1669 1) 34),Z2679,Z3864⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3975,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1052,(R u98 Z1950 98),(R u60 Z2977 60)⟩,⟨⟨(R u1 Z426 1),Z4062,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1229 u96 96),(R u98 Z2163 98),Z3464⟩,⟨Z628,(R (R Z1470 u31 31) u61 61),(R u63 Z2396 63),Z3721⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R Z1745 u66 66) 98),Z2736,Z3895⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3997,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1094 18),Z2011,(R (R u123 (R Z3068 u107 107) 123) u124 124)⟩,⟨⟨Z486,Z4102,Z486,Z486⟩,Z1267,Z2223,Z3538⟩,⟨Z656,(R u32 Z1503 32),Z2539,Z3791⟩,⟨Z922,Z1799,Z2781,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3939,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,Z1874,Z2901⟩,⟨⟨Z333,Z4024,Z333,Z333⟩,Z1156,(R u112 Z2054 112),(R Z3228 u125 125)⟩,⟨⟨Z529,Z4145,Z529,Z529⟩,(R u82 Z1329 82),(R (R Z2325 u111 111) u125 125),Z3614⟩,⟨Z722,(R Z1549 u96 96),(R u123 Z2635 123),Z3835⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3960,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,(R u34 Z1911 34),Z2946⟩,⟨⟨Z363,Z4045,Z363,Z363⟩,(R u32 Z1197 32),(R Z2116 u107 107),Z3341⟩,⟨(R (R Z590 u16 16) u28 28),(R Z1388 u95 95),Z2363,Z3682⟩,⟨(R u112 (R u80 Z810 80) 112),(R u98 (R u65 Z1695 65) 98),(R Z2694 u124 124),Z3874⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3980,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1064,(R Z1979 u55 55),Z2997⟩,⟨⟨(R u65 Z443 65),Z4083,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1236,(R u43 Z2174 43),Z3489⟩,⟨Z633,Z1479,(R u63 Z2402 63),Z3735⟩,⟨(R u18 (R Z900 u2 2) 18),(R u43 Z1764 43),(R (R Z2750 u119 119) u125 125),Z3899⟩⟩,⟨⟨⟨Z303,Z4004,Z303,Z303⟩,(R u82 Z1108 82),Z2021,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z501,Z4108,Z501,Z501⟩,Z1274,(R u60 Z2239 60),Z3546⟩,⟨Z660,Z1508,(R u34 (R u18 Z2561 18) 34),Z3803⟩,⟨Z935,(R u34 Z1813 34),Z2788,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3943,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z983 18),Z1886,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z340,Z4029,Z340,Z340⟩,(R Z1176 u95 95),Z2060,Z3319⟩,⟨⟨Z541,Z4151,Z541,Z541⟩,Z1337,Z2335,Z3618⟩,⟨(R (R Z748 u16 16) u31 31),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2647,Z3847⟩⟩,⟨⟨⟨Z139,Z3964,Z139,Z139⟩,Z1032,(R u98 Z1932 98),(R u123 Z2954 123)⟩,⟨⟨Z402,Z4052,Z402,Z402⟩,Z1205,(R u34 Z2131 34),Z3437⟩,⟨Z615,(R (R Z1443 u96 96) u124 124),(R u112 Z2368 112),Z3688⟩,⟨(R u112 (R u80 Z818 80) 112),(R u98 Z1731 98),Z2700,Z3879⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3984,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1071,Z1985,(R Z3012 u124 124)⟩,⟨⟨(R u65 Z450 65),Z4090,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1245,(R u43 Z2181 43),Z3496⟩,⟨Z646,(R (R Z1495 u95 95) u125 125),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3756⟩,⟨(R u82 Z906 82),Z1778,Z2756,Z3904⟩⟩,⟨⟨⟨Z310,Z4008,Z310,Z310⟩,(R u82 Z1120 82),(R Z2037 u48 48),Z3195⟩,⟨⟨Z512,Z4113,Z512,Z512⟩,Z1286,Z2276,Z3564⟩,⟨Z666,(R u32 Z1513 32),(R u98 (R u82 Z2587 82) 98),Z3809⟩,⟨Z940,(R u98 Z1828 98),Z2800,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3930,(R u65 Z24 65),(R u65 Z24 65)⟩,Z953,Z1850,Z2872⟩,⟨⟨Z318,Z4015,Z318,Z318⟩,Z1132,Z2043,Z3220⟩,⟨⟨Z518,Z4129,Z518,Z518⟩,(R Z1311 u28 28),(R Z2302 u61 61),Z3579⟩,⟨Z680,Z1532,(R (R Z2616 u55 55) u59 59),Z3826⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1000 82),Z1900,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z345,Z4036,Z345,Z345⟩,Z1182,(R u43 Z2077 43),Z3327⟩,⟨⟨Z555,Z4157,Z555,Z555⟩,(R (R Z1367 u31 31) u59 59),Z2349,Z3635⟩,⟨(R u80 Z755 80),(R u34 (R u1 Z1663 1) 34),(R u60 Z2664 60),Z3860⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3971,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1044,(R u98 Z1943 98),(R u60 Z2968 60)⟩,⟨⟨(R u1 Z421 1),Z4059,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1218,(R u98 Z2157 98),Z3460⟩,⟨Z624,Z1453,Z2375,Z3716⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨Z249,Z3992,Z249,Z249⟩,(R u18 Z1083 18),(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z469,Z4096,Z469,Z469⟩,Z1256,(R (R u43 Z2194 43) u59 59),Z3524⟩,⟨Z652,Z1500,Z2525,Z3786⟩,⟨(R u82 Z914 82),Z1795,Z2769,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3935,(R u65 Z28 65),(R u65 Z28 65)⟩,Z964,Z1867,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z329,Z4020,Z329,Z329⟩,(R (R Z1153 u31 31) u55 55),Z2047,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z524,Z4142,Z524,Z524⟩,(R u82 Z1323 82),Z2320,Z3596⟩,⟨(R u80 Z701 80),Z1536,(R u123 Z2629 123),Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3956,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1011 82),Z1905,(R u123 Z2940 123)⟩,⟨⟨Z349,Z4042,Z349,Z349⟩,(R u32 Z1191 32),Z2109,Z3335⟩,⟨⟨(R Z563 u107 107),Z4162,(R Z563 u107 107),(R Z563 u107 107)⟩,(R u123 Z1382 123),(R u112 Z2359 112),Z3651⟩,⟨(R u80 Z805 80),(R u98 (R u65 Z1689 65) 98),Z2680,Z3866⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3976,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1053,Z1958,(R u60 Z2978 60)⟩,⟨⟨(R u65 Z437 65),Z4064,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1232 u96 96),Z2166,Z3465⟩,⟨Z630,(R (R Z1471 u31 31) u61 61),(R u63 Z2398 63),Z3722⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,Z2745,Z3896⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3998,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1100,Z2014,(R u60 Z3085 60)⟩,⟨⟨Z488,Z4104,Z488,Z488⟩,Z1268,(R u60 (R u43 Z2226 43) 60),Z3540⟩,⟨Z657,(R u32 Z1504 32),(R u34 (R u18 Z2551 18) 34),Z3792⟩,⟨Z924,(R u34 Z1801 34),Z2782,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3940,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,Z1877,Z2904⟩,⟨⟨Z334,Z4026,Z334,Z334⟩,Z1158,(R u112 Z2055 112),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u43 Z530 43),Z4146,(R u43 Z530 43),(R u43 Z530 43)⟩,(R u82 Z1331 82),(R (R Z2326 u111 111) u125 125),Z3615⟩,⟨Z724,(R Z1550 u96 96),Z2636,Z3837⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3961,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1025,(R u34 Z1916 34),Z2948⟩,⟨⟨(R Z375 u16 16),Z4046,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u32 Z1199 32),Z2117,Z3385⟩,⟨(R u80 Z602 80),Z1423,Z2364,Z3683⟩,⟨(R u112 (R u80 Z812 80) 112),(R u34 Z1719 34),(R Z2695 u124 124),Z3875⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3981,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1065,(R Z1982 u55 55),Z2998⟩,⟨⟨(R u65 Z446 65),Z4084,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1239,(R u43 Z2175 43),Z3491⟩,⟨Z634,Z1481,(R u112 (R u80 Z2474 80) 112),Z3738⟩,⟨(R u82 Z901 82),Z1765,(R (R Z2752 u119 119) u125 125),Z3900⟩⟩,⟨⟨⟨Z305,Z4005,Z305,Z305⟩,(R u82 Z1109 82),Z2027,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z504,Z4109,Z504,Z504⟩,Z1280,(R u112 Z2262 112),Z3553⟩,⟨Z663,Z1509,(R u98 (R u82 Z2577 82) 98),Z3805⟩,⟨Z936,(R u34 Z1815 34),Z2793,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3944,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z995 u28 28),Z1892,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z341,Z4030,Z341,Z341⟩,(R (R Z1177 u95 95) u119 119),Z2064,Z3321⟩,⟨⟨Z543,Z4152,Z543,Z543⟩,Z1341,Z2336,Z3619⟩,⟨(R (R Z749 u16 16) u31 31),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u60 Z2652 60),Z3849⟩⟩,⟨⟨⟨Z146,Z3965,Z146,Z146⟩,Z1037,(R u98 Z1936 98),Z2958⟩,⟨⟨Z406,Z4053,Z406,Z406⟩,Z1211,(R u98 Z2145 98),Z3439⟩,⟨Z618,(R (R Z1445 u96 96) u124 124),(R u112 Z2369 112),Z3690⟩,⟨(R u112 (R u80 Z821 80) 112),(R u98 Z1732 98),Z2719,Z3880⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3985,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1072,Z1988,(R Z3013 u124 124)⟩,⟨⟨(R u65 Z452 65),Z4091,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1247,(R u43 Z2183 43),Z3498⟩,⟨Z647,(R (R Z1496 u95 95) u125 125),Z2488,Z3763⟩,⟨(R u82 Z907 82),Z1779,Z2757,Z3905⟩⟩,⟨⟨⟨Z314,Z4009,Z314,Z314⟩,(R u82 Z1121 82),(R u112 Z2039 112),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z513,Z4125,Z513,Z513⟩,Z1288,Z2294,Z3572⟩,⟨Z669,(R u32 Z1514 32),Z2594,Z3810⟩,⟨Z941,(R u98 Z1836 98),Z2802,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,Z1852,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z319,Z4016,Z319,Z319⟩,Z1135,Z2044,Z3222⟩,⟨⟨(R u43 Z519 43),Z4130,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u82 Z1316 82),Z2307,Z3589⟩,⟨(R Z694 u16 16),Z1533,(R (R Z2619 u55 55) u59 59),Z3827⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3953,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1007 82),Z1901,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z346,Z4037,Z346,Z346⟩,(R u32 Z1184 32),Z2089,Z3328⟩,⟨⟨(R Z560 u107 107),Z4158,(R Z560 u107 107),(R Z560 u107 107)⟩,(R u123 Z1371 123),(R u112 Z2356 112),Z3637⟩,⟨Z761,(R u34 (R u1 Z1666 1) 34),(R u60 Z2665 60),Z3861⟩⟩,⟨⟨⟨Z194,Z3973,Z194,Z194⟩,Z1048,(R u98 Z1944 98),(R u60 Z2969 60)⟩,⟨⟨(R u1 Z423 1),Z4060,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1224,(R u98 Z2160 98),Z3462⟩,⟨Z626,Z1464,Z2380,Z3718⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),Z2732,Z3885⟩⟩,⟨⟨⟨Z261,Z3993,Z261,Z261⟩,(R u18 Z1087 18),(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z471,Z4097,Z471,Z471⟩,Z1260,(R (R u43 Z2195 43) u59 59),Z3528⟩,⟨Z653,(R u32 Z1501 32),Z2537,Z3787⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1796 u107 107),Z2776,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3936,(R u65 Z29 65),(R u65 Z29 65)⟩,Z966,Z1868,Z2897⟩,⟨⟨Z330,Z4021,Z330,Z330⟩,(R (R Z1154 u31 31) u55 55),(R u112 Z2051 112),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u43 Z525 43),Z4143,(R u43 Z525 43),(R u43 Z525 43)⟩,(R u82 Z1325 82),(R (R Z2323 u111 111) u125 125),Z3602⟩,⟨(R u80 Z713 80),Z1545,Z2630,Z3832⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3957,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1012 82),(R u34 Z1906 34),(R u123 Z2941 123)⟩,⟨⟨Z353,Z4043,Z353,Z353⟩,Z1192,(R Z2112 u107 107),Z3337⟩,⟨⟨(R Z564 u107 107),Z4164,(R Z564 u107 107),(R Z564 u107 107)⟩,(R u123 Z1383 123),Z2361,Z3665⟩,⟨(R u112 (R u80 Z807 80) 112),(R u98 (R u65 Z1692 65) 98),Z2683,Z3868⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3977,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1058,Z1962,(R u60 Z2981 60)⟩,⟨⟨(R u65 Z440 65),Z4079,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1234 u96 96),(R u43 Z2171 43),Z3467⟩,⟨Z631,(R (R Z1473 u31 31) u61 61),(R u63 (R u43 Z2399 43) 63),Z3724⟩,⟨(R u82 (R u65 Z864 65) 82),(R u43 Z1751 43),(R (R Z2747 u119 119) u125 125),Z3897⟩⟩,⟨⟨⟨Z300,Z4002,Z300,Z300⟩,(R u82 Z1103 82),Z2015,(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨Z489,Z4106,Z489,Z489⟩,Z1271,(R u60 (R u43 Z2231 43) 60),Z3542⟩,⟨Z658,Z1506,(R u34 (R u18 Z2557 18) 34),Z3800⟩,⟨Z926,(R u34 Z1802 34),Z2783,Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3941,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z971 18),Z1880,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z335,Z4027,Z335,Z335⟩,Z1161,Z2056,Z3317⟩,⟨⟨(R u43 Z531 43),Z4147,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3616⟩,⟨Z735,(R Z1552 u96 96),(R u123 Z2640 123),Z3839⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3962,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1027,(R u34 Z1917 34),(R u123 Z2952 123)⟩,⟨⟨(R u80 Z387 80),Z4047,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u32 Z1200 32),(R u34 Z2122 34),Z3399⟩,⟨(R u80 Z603 80),Z1428,Z2365,Z3684⟩,⟨(R u80 Z814 80),(R u34 (R Z1729 u2 2) 34),(R Z2697 u124 124),Z3876⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3982,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1069,(R Z1983 u55 55),Z3001⟩,⟨⟨(R u65 Z447 65),Z4088,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1241,(R u43 Z2177 43),Z3493⟩,⟨Z643,Z1490,(R u112 (R u80 Z2476 80) 112),Z3739⟩,⟨(R u82 Z902 82),(R u43 Z1766 43),Z2753,Z3901⟩⟩,⟨⟨⟨Z308,Z4006,Z308,Z308⟩,(R u82 Z1113 82),Z2030,Z3177⟩,⟨⟨(R Z509 u66 66),Z4110,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1282,(R u112 Z2267 112),Z3559⟩,⟨Z664,Z1510,(R u98 (R u82 Z2583 82) 98),Z3806⟩,⟨Z937,(R u98 Z1826 98),Z2794,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3945,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z997 82),Z1893,Z2912⟩,⟨⟨Z342,Z4031,Z342,Z342⟩,(R (R Z1179 u95 95) u119 119),(R u43 Z2065 43),Z3323⟩,⟨⟨Z544,Z4153,Z544,Z544⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2337,Z3620⟩,⟨(R Z750 u31 31),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2653,Z3854⟩⟩,⟨⟨⟨Z158,Z3967,Z158,Z158⟩,Z1038,(R u98 Z1937 98),(R Z2963 u125 125)⟩,⟨⟨(R u1 Z411 1),Z4055,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1212,(R u98 Z2148 98),Z3445⟩,⟨Z620,(R (R Z1446 u96 96) u124 124),(R u112 Z2370 112),Z3691⟩,⟨(R (R u80 Z824 80) u96 96),(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3986,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1074,Z1991,(R Z3015 u124 124)⟩,⟨⟨Z455,Z4092,Z455,Z455⟩,Z1248,(R u43 Z2185 43),Z3500⟩,⟨Z648,(R (R Z1497 u95 95) u125 125),Z2499,Z3765⟩,⟨(R u82 Z909 82),Z1782,Z2762,Z3906⟩⟩,⟨⟨⟨Z315,Z4010,Z315,Z315⟩,Z1126,Z2040,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z515,Z4126,Z515,Z515⟩,(R u18 Z1293 18),(R Z2297 u61 61),Z3574⟩,⟨Z670,(R u32 Z1515 32),Z2598,Z3813⟩,⟨Z948,(R u98 Z1837 98),Z2804,Z3926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
